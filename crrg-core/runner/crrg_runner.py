#!/usr/bin/env python3
"""CRRG gate runner (Phase 1a).

Usage:  crrg_runner.py MANIFEST.json [--continue-after-lint]

Takes one submitted Lean file and a state (named in the manifest) and emits ONE machine-readable
verdict (JSON on stdout):

    {"verdict": "accept" | "reject", "reasons": [CODE, ...], "tag": ..., "checks": {...}}

Checks, in order (see RUNNER.md for what each guarantees):
  lint     the submission is meta-free and imports only allowed, meta-free modules (a source filter
           over a Lean-like lexer; LEX_ERROR when the source does not lex. Not a sandbox: RUNNER.md)
  compile  the submission elaborates and is kernel-checked on its own, without CRRGTools in scope
  axioms   every submitted constant uses only propext, Quot.sound, Classical.choice; no new axioms
  lineage  no constant outside CRRGCore mentions a private core name
  d1       the move's fresh claims are not definitionally equal to a learned conflict (reject) or
           to a live registered key (reject: the move must reuse that key with Child.old)
  commit   the kernel commit: State.commit S m is .ok (tag) or .error (Reject)
  r1       every definition the submission declares and a fresh child claim uses (plus any leaves
           named in the manifest) is sealed or has a typed agreement lemma

A submission that fails the lint is never compiled or executed (its later checks are "skipped"),
unless --continue-after-lint is given. That flag exists only for the negative-control suite, to
show that the lineage audit catches a forgery even if the lint were bypassed (defence in depth).

Manifest fields (paths relative to the manifest):
  submission   the submitted .lean file
  imports      extra modules the submission may import besides CRRGCore (e.g. the state's module)
  state        Lean term: the committed state S
  move         Lean term: the proposed move m : Move S (usually a name in the submission)
  r1           optional {"sealed": [namespaces], "agreements": [lemma names], "leaves": [extra]}
  guard_claim  optional: the crux-family edge the contract consumes and how it discharges EVERY guard
               field (runner/guard_fields.py; families/<family>.json). Codes: GUARD_UNKNOWN_EDGE,
               GUARD_FIELD_MISSING, GUARD_FIELD_FAILS, GUARD_JOINT_SPLIT, GUARD_INCONSISTENT. A field
               whose check cannot be evaluated FAILS, with a structured entry in checks.guards.diagnostics
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard_fields import check_guard_claim  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)  # crrg-core/
SUBMISSION_MODULE = "CRRGSubmission"
TIMEOUT = 600

# Commands that run or define metaprograms, or change the trusted code path.
FORBIDDEN_COMMANDS = [
    "elab", "elab_rules", "macro", "macro_rules", "syntax", "declare_syntax_cat",
    "run_cmd", "run_elab", "run_meta", "initialize", "builtin_initialize",
    "#eval", "#eval!", "#exit", "unsafe", "implemented_by", "extern",
]
# Modules whose import gives access to the meta framework or to the runner's own tools.
META_ROOTS = ["Lean", "Lake", "Std", "CRRGTools"]
# Options a submission may set.
ALLOWED_OPTIONS = ["maxHeartbeats", "maxRecDepth", "autoImplicit", "relaxedAutoImplicit",
                   "linter.", "pp."]


# ---------------------------------------------------------------- lexical classification
# A small lexer that mirrors the parts of Lean 4's tokenizer that decide what is code and what is not:
# comments (nested), string literals, raw string literals, character literals, guillemet-quoted names,
# identifiers and numbers. It is a SOURCE FILTER, not a parser and not a sandbox (see RUNNER.md).
# Where Lean would report a lexical error, the lexer reports one too, and the lint then rejects the
# submission (LEX_ERROR): after a lexical error, Lean's recovery and this filter could disagree on
# what is code.


def _is_letter_like(c):
    """Lean's `isLetterLike` (Init/Meta): Greek (except λ, Π, Σ), Coptic, letterlike, script."""
    v = ord(c)
    return ((0x3B1 <= v <= 0x3C9 and v != 0x3BB) or (0x391 <= v <= 0x3A9 and v not in (0x3A0, 0x3A3))
            or 0x3CA <= v <= 0x3FB or 0x1F00 <= v <= 0x1FFE or 0x2100 <= v <= 0x214F
            or 0x1D49C <= v <= 0x1D59F)


def _is_subscript_alnum(c):
    """Lean's `isSubScriptAlnum`."""
    v = ord(c)
    return 0x2080 <= v <= 0x2089 or 0x2090 <= v <= 0x209C or 0x1D62 <= v <= 0x1D6A


def _is_id_first(c):
    """Lean's `isIdFirst`: ASCII letters, `_`, letter-like symbols."""
    return ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_" or _is_letter_like(c)


def _is_id_rest(c):
    """Lean's `isIdRest`: also ASCII digits, `'`, `!`, `?` and subscripts."""
    return _is_id_first(c) or ("0" <= c <= "9") or c in "'!?" or _is_subscript_alnum(c)


def _string_end(src, i):
    """`src[i] == '"'`. Index just past the closing quote, or None if the string is unterminated."""
    n = len(src)
    i += 1
    while i < n:
        if src[i] == "\\":
            i += 2
        elif src[i] == '"':
            return i + 1
        else:
            i += 1
    return None


def _raw_string_end(src, i):
    """`src[i:]` starts with `r`, then k >= 0 `#`, then `"`. Index past the closing `"` + k `#`."""
    j = i + 1
    while j < len(src) and src[j] == "#":
        j += 1
    hashes = j - i - 1
    close = '"' + "#" * hashes
    k = src.find(close, j + 1)
    return None if k < 0 else k + len(close)


def _char_end(src, i):
    """`src[i] == "'"` at a token start. Index past the closing quote, or None if malformed.

    Lean's char literal: one character or one escape (\\\\, \\", \\', \\n, \\t, \\r, \\xHH,
    \\uHHHH), then a closing quote."""
    n = len(src)
    j = i + 1
    if j >= n or src[j] == "\n":
        return None
    if src[j] == "\\":
        j += 1
        if j >= n:
            return None
        if src[j] == "x":
            hexlen = 2
        elif src[j] == "u":
            hexlen = 4
        elif src[j] in "\\\"'ntr":
            hexlen = 0
        else:
            return None
        j += 1
        for _ in range(hexlen):
            if j >= n or src[j] not in "0123456789abcdefABCDEF":
                return None
            j += 1
    else:
        j += 1
    if j < n and src[j] == "'":
        return j + 1
    return None


# Tokens after which Lean's Init parses a string as an interpolated string (`s!"{x}"`): the
# `interpolatedStr(term)` parsers of Init (`s!`, `f!`, `println!`, `Macro.trace[id]`). Other
# interpolating parsers (`m!`, `throwError`, `trace[..]`) need `import Lean`, which the lint refuses,
# and a submission cannot add one, because `syntax`, `macro` and `elab` are refused.
_INTERP_TOKENS = {"s!", "f!", "println!"}


_RAW_START = re.compile(r'r#*"')


class _Lexer:
    def __init__(self, src):
        self.src, self.n, self.out, self.errors, self.toks = src, len(src), [], [], []

    def line_of(self, k):
        return self.src.count("\n", 0, k) + 1

    def err(self, k, what):
        self.errors.append(f"line {self.line_of(k)}: {what}")

    def blank(self, a, b):
        self.out.append("".join("\n" if ch == "\n" else " " for ch in self.src[a:b]))

    def interpolated(self):
        t = self.toks
        if t and t[-1] in _INTERP_TOKENS:
            return True
        # Macro.trace[ id ] "..."
        return len(t) >= 4 and t[-4] == "Macro.trace" and t[-3] == "[" and t[-1] == "]"

    def ident_end(self, i):
        """An identifier: components (`«...»` or idFirst idRest*) joined by `.`; None if a `«` is
        unterminated."""
        src, n = self.src, self.n
        while True:
            if src[i] == "\u00ab":
                j = src.find("\u00bb", i + 1)
                if j < 0:
                    return None
                i = j + 1
            else:
                i += 1
                while i < n and _is_id_rest(src[i]):
                    i += 1
            if i + 1 < n and src[i] == "." and (_is_id_first(src[i + 1]) or src[i + 1] == "\u00ab"):
                i += 1
                continue
            return i

    def string(self, i, interp):
        """`src[i] == '"'`. Lex a (possibly interpolated) string; returns the index past it."""
        src, n = self.src, self.n
        start, i = i, i + 1
        self.out.append('"')
        while i < n:
            c = src[i]
            if c == "\\":
                self.out.append("\n" * src.count("\n", i, i + 2))
                i += 2
            elif c == '"':
                self.out.append('"')
                return i + 1
            elif c == "{" and interp:
                self.out.append(" ")
                i = self.code(i + 1, inside_braces=True)
                if i >= n:
                    break
                self.out.append(" ")
                i += 1  # the closing brace
            else:
                self.out.append("\n" if c == "\n" else "")
                i += 1
        self.err(start, "unterminated string literal")
        self.out.append('"')
        return n

    def code(self, i, inside_braces=False):
        """Lex code from `i`. With `inside_braces`, stop at the `}` that closes an interpolation."""
        src, n = self.src, self.n
        depth = 0
        while i < n:
            c = src[i]
            if src.startswith("/-", i):
                # nested block comment; Lean ignores strings and line comments inside it
                j, d = i + 2, 1
                while j < n and d:
                    if src.startswith("/-", j):
                        d, j = d + 1, j + 2
                    elif src.startswith("-/", j):
                        d, j = d - 1, j + 2
                    else:
                        j += 1
                if d:
                    self.err(i, "unterminated comment")
                self.blank(i, j)
                i = j
            elif src.startswith("--", i):
                j = src.find("\n", i)
                j = n if j < 0 else j
                self.blank(i, j)
                i = j
            elif c == '"':
                interp = self.interpolated()
                i = self.string(i, interp)
                self.toks.append('""')
            elif c == "r" and _RAW_START.match(src, i):
                # raw string r"..." / r#"..."#: no escapes, no interpolation. A token start:
                # identifiers are consumed whole below, so this `r` is not inside one.
                j = _raw_string_end(src, i)
                if j is None:
                    self.err(i, "unterminated raw string literal")
                    j = n
                self.out.append('""' + "\n" * src.count("\n", i, j))
                self.toks.append('""')
                i = j
            elif _is_id_first(c) or c == "\u00ab":
                j = self.ident_end(i)
                if j is None:
                    self.err(i, "unterminated \u00ab...\u00bb name")
                    j = n
                self.out.append(src[i:j])
                self.toks.append(src[i:j])
                i = j
            elif "0" <= c <= "9":
                j = i + 1
                while j < n and src[j].isascii() and (src[j].isalnum() or src[j] == "_"):
                    j += 1
                self.out.append(src[i:j])
                self.toks.append(src[i:j])
                i = j
            elif c == "'" and not src.startswith("''", i):
                j = _char_end(src, i)
                if j is None:
                    self.err(i, "malformed character literal")
                    self.out.append(c)
                    self.toks.append(c)
                    i += 1
                else:
                    self.out.append("' '")
                    self.toks.append("' '")
                    i = j
            else:
                if inside_braces:
                    if c == "{":
                        depth += 1
                    elif c == "}":
                        if depth == 0:
                            return i
                        depth -= 1
                self.out.append(c)
                if not c.isspace():
                    self.toks.append(c)
                i += 1
        if inside_braces:
            self.err(i - 1, "unterminated interpolation in a string literal")
        return i


def lex(src):
    """Classify `src` into code and non-code. Returns (text, errors).

    `text` keeps the code and the line structure. Comments become blanks, the text of string and raw
    string literals is removed (`""` stays), and character literals become `' '`. Identifiers,
    including guillemet-quoted ones, are kept verbatim. The code inside `{...}` of an interpolated
    string (`s!"..."`, `f!"..."`, `println! "..."`) is kept as code. `errors` lists Lean-level
    lexical errors (an unterminated comment, string, raw string, name or interpolation; a malformed
    character literal) as "line N: what"."""
    lx = _Lexer(src)
    lx.code(0)
    return "".join(lx.out), lx.errors


def strip_comments_and_strings(src):
    """Remove nested block comments, line comments, and string, raw string and character literals
    (keeping line structure). Guillemet-quoted names are kept. See `lex`."""
    return lex(src)[0]


# One module name: dotted components, each an identifier or a «guillemet-quoted» component.
_ID = r"(?:\u00ab[^\u00bb]*\u00bb|[^\W\d][\w'!?]*)"
_MODULE = _ID + r"(?:\." + _ID + r")*"
# Every import form of the Lean header: `import M`, `import all M`, `public import M`,
# `meta import M`, `private import M` (the module system, `module` files). The keyword is matched
# anywhere on code text (not only at a line start), so an import cannot hide behind a prefix.
_IMPORT_RE = re.compile(r"(?<![\w.'!?\u00bb])import\s+(?:all\s+)?(" + _MODULE + r")")


def normalize_module(mod):
    """`«Lean».Elab` -> `Lean.Elab`. Guillemets only quote; a component with a dot inside the
    guillemets is split too, so the root check stays conservative."""
    return mod.replace("\u00ab", "").replace("\u00bb", "")


def imports_of(text):
    """The modules imported by code text (comments and strings already removed by `lex`)."""
    return [normalize_module(m) for m in _IMPORT_RE.findall(text)]


def module_file(mod):
    path = os.path.join(PKG, *mod.split(".")) + ".lean"
    return path if os.path.exists(path) else None


def meta_imports_reachable(mod, seen=None):
    """The meta modules reachable from `mod` through package sources (transitive)."""
    seen = set() if seen is None else seen
    if mod in seen:
        return []
    seen.add(mod)
    if mod.split(".")[0] in META_ROOTS:
        return [mod]
    path = module_file(mod)
    if path is None:
        return []  # Init and other toolchain prelude modules
    text = strip_comments_and_strings(open(path, encoding="utf-8").read())
    found = []
    for m in imports_of(text):
        found += meta_imports_reachable(m, seen)
    return found


def lint(src, allowed_imports):
    reasons, details = [], []
    text, lex_errors = lex(src)
    for e in lex_errors:
        reasons.append("LEX_ERROR")
        details.append(e)
    for m in imports_of(text):
        if m.split(".")[0] in META_ROOTS:
            reasons.append("META_IMPORT")
            details.append(f"imports {m}")
        elif m != "CRRGCore" and m not in allowed_imports:
            reasons.append("IMPORT_NOT_ALLOWED")
            details.append(f"imports {m}, not in the allow-list")
        else:
            bad = meta_imports_reachable(m)
            if bad:
                reasons.append("META_IMPORT")
                details.append(f"imports {m}, which reaches {sorted(set(bad))}")
    for cmd in FORBIDDEN_COMMANDS:
        pat = r"(?<![\w.'#])" + re.escape(cmd) + r"(?![\w.'!])"
        for mt in re.finditer(pat, text):
            line = text.count("\n", 0, mt.start()) + 1
            reasons.append("META_COMMAND")
            details.append(f"line {line}: {cmd}")
    for mt in re.finditer(r"\bset_option\s+([\w.]+)", text):
        opt = mt.group(1)
        if not any(opt == a or (a.endswith(".") and opt.startswith(a)) for a in ALLOWED_OPTIONS):
            line = text.count("\n", 0, mt.start()) + 1
            reasons.append("FORBIDDEN_OPTION")
            details.append(f"line {line}: set_option {opt}")
    return sorted(set(reasons)), details


def lean_path():
    out = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=PKG,
                         capture_output=True, text=True, check=True)
    return out.stdout.strip()


def run(cmd, env, cwd):
    try:
        p = subprocess.run(cmd, env=env, cwd=cwd, capture_output=True, text=True, timeout=TIMEOUT)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return None, "", "timeout"


def parse_json_messages(stdout):
    msgs = []
    for line in stdout.splitlines():
        line = line.strip()
        if line.startswith("{"):
            try:
                msgs.append(json.loads(line))
            except json.JSONDecodeError:
                pass
    return msgs


def main(argv):
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    manifest_path = os.path.abspath(argv[1])
    continue_after_lint = "--continue-after-lint" in argv
    base = os.path.dirname(manifest_path)
    man = json.load(open(manifest_path, encoding="utf-8"))
    src = open(os.path.join(base, man["submission"]), encoding="utf-8").read()
    allowed = man.get("imports", [])
    checks, reasons, tag = {}, [], None

    # guard-fields rule (crux families): data only, checked before anything runs
    if "guard_claim" in man:
        diags = []
        gr, gd = check_guard_claim(man["guard_claim"], diags)
        checks["guards"] = {"ok": not gr, "reasons": gr, "details": gd}
        if diags:
            checks["guards"]["diagnostics"] = diags
        reasons += gr

    # (b) lint
    lr, ld = lint(src, allowed)
    checks["lint"] = {"ok": not lr, "reasons": lr, "details": ld}
    reasons += lr
    later = ["compile", "axioms", "lineage", "d1", "commit", "r1"]
    if lr and not continue_after_lint:
        for c in later:
            checks[c] = {"ok": None, "skipped": "lint failed: the submission is not executed"}
        return emit(reasons, tag, checks)

    env = dict(os.environ)
    lp = lean_path()
    work = tempfile.mkdtemp(prefix="crrg-runner-")
    try:
        # compile the submission on its own (CRRGTools is not in scope unless it imports it)
        sub = os.path.join(work, SUBMISSION_MODULE + ".lean")
        shutil.copy(os.path.join(base, man["submission"]), sub)
        env["LEAN_PATH"] = lp
        rc, out, err = run(["lean", "--json", f"--root={work}", "-o",
                            os.path.join(work, SUBMISSION_MODULE + ".olean"), sub], env, work)
        msgs = parse_json_messages(out)
        errs = [m["data"] for m in msgs if m.get("severity") == "error"]
        if rc != 0 or errs:
            code = "TIMEOUT" if rc is None else "COMPILE_ERROR"
            checks["compile"] = {"ok": False, "reasons": [code], "details": errs or [err.strip()]}
            reasons.append(code)
            for c in later[1:]:
                checks[c] = {"ok": None, "skipped": "the submission does not compile"}
            return emit(reasons, tag, checks)
        checks["compile"] = {"ok": True}

        # the runner-owned driver: one check per line
        lines = ["import CRRGTools", f"import {SUBMISSION_MODULE}", "open CRRGCore"]
        where = {}

        def add(check, text):
            lines.append(text)
            where[len(lines)] = check

        add("axioms", f"#crrg_check_axioms {SUBMISSION_MODULE}")
        add("lineage", "#crrg_check_lineage")
        add("d1", f"#crrg_admit ({man['state']}) ({man['move']})")
        add("commit", f"#eval CRRGTools.commitSummary ({man['state']}) ({man['move']})")
        r1 = man.get("r1") or {}
        add("r1", f"#crrg_check_move_defs {SUBMISSION_MODULE} ({man['state']}) ({man['move']}) "
                  f"[{', '.join(r1.get('sealed', []))}] [{', '.join(r1.get('agreements', []))}]")
        if r1:
            for leaf in r1.get("leaves", []):
                add("r1", f"#crrg_check_defs_using {leaf} [{', '.join(r1['sealed'])}] "
                          f"[{', '.join(r1.get('agreements', []))}]")
        driver = os.path.join(work, "Driver.lean")
        open(driver, "w", encoding="utf-8").write("\n".join(lines) + "\n")
        env["LEAN_PATH"] = work + os.pathsep + lp
        rc, out, err = run(["lean", "--json", driver], env, work)
        msgs = parse_json_messages(out)

        per = {c: {"errors": [], "infos": []} for c in ["axioms", "lineage", "d1", "commit", "r1"]}
        other = []
        for m in msgs:
            c = where.get(m.get("pos", {}).get("line"))
            key = "errors" if m.get("severity") == "error" else "infos"
            (per[c][key] if c else other).append(m["data"])
        if rc is None:
            reasons.append("TIMEOUT")
        if other or (rc not in (0, 1) and rc is not None):
            reasons.append("DRIVER_ERROR")
            checks["driver"] = {"ok": False, "details": other or [err.strip()]}

        def verdict(c, code):
            ok = not per[c]["errors"]
            checks[c] = {"ok": ok, "details": per[c]["errors"] or per[c]["infos"]}
            if not ok:
                checks[c]["reasons"] = [code]
                reasons.append(code)

        verdict("axioms", "AXIOM")
        verdict("lineage", "LINEAGE")
        # D1: a conflict is an error; a reuse report is an info that still rejects the move
        d1_err = per["d1"]["errors"]
        d1_reuse = [i for i in per["d1"]["infos"] if "reuse keys" in i]
        if d1_err:
            code = "D1_CONFLICT" if any("learned conflict" in e for e in d1_err) else "D1_ERROR"
            checks["d1"] = {"ok": False, "reasons": [code], "details": d1_err}
            reasons.append(code)
        elif d1_reuse:
            checks["d1"] = {"ok": False, "reasons": ["D1_REUSE"], "details": d1_reuse}
            reasons.append("D1_REUSE")
        else:
            checks["d1"] = {"ok": True, "details": per["d1"]["infos"]}
        # commit
        line = next((i for i in per["commit"]["infos"] if "CRRG-COMMIT" in i), None)
        if not checks["axioms"]["ok"] and (per["commit"]["errors"] or line is None):
            # Lean refuses to evaluate a term that depends on sorry; the move is rejected anyway
            checks["commit"] = {"ok": None, "skipped": "not evaluated: disallowed axioms",
                                "details": per["commit"]["errors"]}
        elif per["commit"]["errors"] or line is None:
            checks["commit"] = {"ok": False, "reasons": ["COMMIT_ERROR"],
                                "details": per["commit"]["errors"]}
            reasons.append("COMMIT_ERROR")
        else:
            words = line.strip('"').split()
            name = words[2].split(".")[-1]
            outcome = " ".join([name] + words[3:])
            if words[1] == "ok":
                tag = name
                checks["commit"] = {"ok": True, "tag": tag}
            else:
                code = "COMMIT_REJECT:" + name
                checks["commit"] = {"ok": False, "reasons": [code], "reject": outcome}
                reasons.append(code)
        verdict("r1", "R1")
        return emit(reasons, tag, checks)
    finally:
        shutil.rmtree(work, ignore_errors=True)


def emit(reasons, tag, checks):
    reasons = sorted(set(reasons))
    v = {"verdict": "reject" if reasons else "accept", "reasons": reasons, "tag": tag,
         "checks": checks}
    print(json.dumps(v, indent=2, ensure_ascii=False))
    return 0 if not reasons else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
