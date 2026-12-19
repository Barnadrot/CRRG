"""Guard-fields rule for crux families.

A consuming contract lists, in its manifest's "guard_claim", the shared edge (arrow) it uses and, for
EVERY guard field of that edge, how it discharges the field. Values common to several fields may be
given once, as "instance". With the synthetic family families/demo.json:

    "guard_claim": {"family": "demo", "arrow": "toy-edge",
                    "instance": {"mode": 1, "m": 11, "k": 4, "lo": 20, "hi": 30},
                    "fields": {"x_window": {"x": 25},
                               "profile": {"witness": "w-1", "minDeg": 2, "mass": 36},
                               "m_certified": {"evidence": "certificate for m"}, ...}}

The check rejects:
  GUARD_UNKNOWN_EDGE     the family or arrow is not registered
  GUARD_FIELD_MISSING    a guard field is not listed, or a data field has no evidence reference
  GUARD_FIELD_FAILS      a decidable field fails on the values the contract supplies
  GUARD_JOINT_SPLIT      a joint field is discharged by more than one witness (a list of entries,
                         or entries naming different witnesses), i.e. typed as separate existentials
"""

import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
FAMILIES = os.path.join(os.path.dirname(HERE), "families")


class GuardEvalError(Exception):
    """A guard check that cannot be evaluated: an undefined name, a value of the wrong type, or an
    expression outside the fixed grammar. It never escapes `check_guard_claim`: the field then
    FAILS (GUARD_FIELD_FAILS) with a structured diagnostic."""

    def __init__(self, kind, message, op=None, expr=None):
        super().__init__(message)
        self.kind, self.message, self.op, self.expr = kind, message, op, expr

    def diagnostic(self):
        return {"kind": self.kind, "op": self.op, "expr": self.expr, "message": self.message}


def _int(env, name, op):
    """The integer value of `name`, or GuardEvalError. Booleans are not integers here."""
    if not isinstance(name, str):
        raise GuardEvalError("INVALID_CHECK", f"variable name {name!r} is not a string", op)
    if name not in env:
        raise GuardEvalError("UNDEFINED_NAME", f"name {name!r} is not defined", op, name)
    v = env[name]
    if isinstance(v, bool) or not isinstance(v, int):
        raise GuardEvalError("NOT_AN_INTEGER", f"{name} = {v!r} is not an integer", op, name)
    return v


_TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z0-9_]*)|([-+*()]))")


def _expr(env, text, op=None):
    """Evaluate a tiny integer expression: names, decimal literals, +, -, *, unary minus and
    parentheses ("3*w-2", "p-1", "4*k"). No `eval`. Raises GuardEvalError."""
    if not isinstance(text, str):
        raise GuardEvalError("INVALID_EXPR", f"expression {text!r} is not a string", op)
    toks, pos = [], 0
    while pos < len(text):
        if text[pos:].strip() == "":
            break
        m = _TOKEN.match(text, pos)
        if not m:
            raise GuardEvalError("INVALID_EXPR", f"bad expression {text!r} at offset {pos}", op, text)
        toks.append(m.group(1) or m.group(2) or m.group(3))
        pos = m.end()
    k = [0]

    def peek():
        return toks[k[0]] if k[0] < len(toks) else None

    def take():
        k[0] += 1
        return toks[k[0] - 1]

    def atom():
        t = peek()
        if t is None:
            raise GuardEvalError("INVALID_EXPR", f"bad expression {text!r}: unexpected end", op, text)
        take()
        if t == "(":
            v = add()
            if peek() != ")":
                raise GuardEvalError("INVALID_EXPR", f"bad expression {text!r}: missing ')'", op, text)
            take()
            return v
        if t == "-":
            return -atom()
        if t.isdigit():
            return int(t)
        if t[0].isalpha() or t[0] == "_":
            return _int(env, t, op)
        raise GuardEvalError("INVALID_EXPR", f"bad expression {text!r}: unexpected {t!r}", op, text)

    def mul():
        v = atom()
        while peek() == "*":
            take()
            v = v * atom()
        return v

    def add():
        v = mul()
        while peek() in ("+", "-"):
            v = v + mul() if take() == "+" else v - mul()
        return v

    v = add()
    if peek() is not None:
        raise GuardEvalError("INVALID_EXPR", f"bad expression {text!r}: trailing {peek()!r}", op, text)
    return v


def _rhs(env, check, op):
    """The right-hand side of a comparison: `var2`, `expr` or `value`."""
    if "var2" in check:
        return _int(env, check["var2"], op)
    if "expr" in check:
        return _expr(env, check["expr"], op)
    if "value" in check:
        v = check["value"]
        if isinstance(v, bool) or not isinstance(v, int):
            raise GuardEvalError("NOT_AN_INTEGER", f"value {v!r} is not an integer", op)
        return v
    raise GuardEvalError("INVALID_CHECK", "comparison without var2, expr or value", op)


_COMPARE = {"==": lambda a, b: a == b, "<=": lambda a, b: a <= b, ">=": lambda a, b: a >= b,
            "<": lambda a, b: a < b, ">": lambda a, b: a > b}


def evaluate_detailed(check, env):
    """Evaluate a guard check against the values a contract supplies.

    Returns (holds, diagnostic). `diagnostic` is None when the check could be evaluated (true or
    false), and a dict {"kind", "op", "expr", "message"} when it could not; `holds` is then False.
    Every branch (`all`, `odd`, `divides`, the comparisons) goes through the same handling, so an
    undefined or invalid expression never raises."""
    try:
        if not isinstance(check, dict):
            raise GuardEvalError("INVALID_CHECK", f"check {check!r} is not an object")
        if "all" in check:
            for c in check["all"]:
                ok, diag = evaluate_detailed(c, env)
                if not ok:
                    return False, diag
            return True, None
        op = check.get("op")
        if op == "odd":
            return _int(env, check.get("var"), op) % 2 == 1, None
        if op == "divides":
            v = _int(env, check.get("var"), op)
            of = _expr(env, check.get("of"), op)
            return v != 0 and of % v == 0, None
        if op in _COMPARE:
            return _COMPARE[op](_int(env, check.get("var"), op), _rhs(env, check, op)), None
        raise GuardEvalError("INVALID_CHECK", f"unknown op {op!r}", op)
    except GuardEvalError as e:
        return False, e.diagnostic()
    except Exception as e:  # defensive: no exception leaves the guard check
        return False, {"kind": "INTERNAL", "op": None, "expr": None, "message": repr(e)}


def evaluate(check, env):
    """Evaluate a guard check. Missing or invalid values fail (False); nothing raises."""
    return evaluate_detailed(check, env)[0]


def load_edge(family, arrow):
    path = os.path.join(FAMILIES, f"{family}.json")
    if not os.path.exists(path):
        return None
    fam = json.load(open(path, encoding="utf-8"))
    return fam.get("shared_edges", {}).get(arrow)


def check_guard_claim(claim, diagnostics=None):
    """Returns (reasons, details) for a manifest's guard_claim.

    If `diagnostics` is a list, a structured entry {"field", "kind", "op", "expr", "message"} is
    appended for every decidable or joint field that could not be evaluated (it also FAILS)."""
    reasons, details = [], []
    edge = load_edge(claim.get("family", ""), claim.get("arrow", ""))
    if edge is None:
        return ["GUARD_UNKNOWN_EDGE"], [f"no edge {claim.get('arrow')} in family {claim.get('family')}"]
    fields = claim.get("fields", {})
    seen = {}   # value name -> (field id, value) across all fields (v0.11.1)
    for g in edge["guard"]:
        fid = g["id"]
        entry = fields.get(fid)
        if entry is None:
            reasons.append("GUARD_FIELD_MISSING")
            details.append(f"{fid}: not listed")
            continue
        if g["kind"] == "data":
            if not (isinstance(entry, dict) and entry.get("evidence")):
                reasons.append("GUARD_FIELD_MISSING")
                details.append(f"{fid}: data obligation without an evidence reference")
            continue
        if g["kind"] == "joint":
            if isinstance(entry, list):
                witnesses = {e.get("witness") for e in entry if isinstance(e, dict)}
                if len(entry) > 1 or len(witnesses) > 1:
                    reasons.append("GUARD_JOINT_SPLIT")
                    details.append(f"{fid}: joint guard discharged by {len(entry)} separate witnesses "
                                   f"{sorted(w for w in witnesses if w)}; one witness must satisfy all parts")
                    continue
                entry = entry[0] if entry else {}
            if not entry.get("witness"):
                reasons.append("GUARD_FIELD_MISSING")
                details.append(f"{fid}: joint guard needs one named witness")
                continue
        if not isinstance(entry, dict):
            reasons.append("GUARD_FIELD_FAILS")
            diag = {"kind": "INVALID_ENTRY", "op": None, "expr": None,
                    "message": f"entry {entry!r} is not an object", "field": fid}
            details.append(f"{fid}: cannot be evaluated (INVALID_ENTRY: {diag['message']})")
            if diagnostics is not None:
                diagnostics.append(diag)
            continue
        # v0.11.1 (independent audit, 2026-09-29, S1-02): every field is discharged on ONE instance. A field may add
        # names, but it may not override a value of the shared instance, and two fields may not give one name two values.
        inst = claim.get("instance", {})
        vals = {k: v for k, v in entry.items() if k not in ("evidence", "witness")}
        clash = sorted(k for k, v in vals.items() if k in inst and inst[k] != v)
        if clash:
            reasons.append("GUARD_INCONSISTENT")
            details.append(f"{fid}: overrides the shared instance on {', '.join(clash)}")
        for k, v in vals.items():
            if k in seen and seen[k][1] != v:
                reasons.append("GUARD_INCONSISTENT")
                details.append(f"{fid}: {k} = {v!r} disagrees with {seen[k][0]} ({k} = {seen[k][1]!r})")
            seen.setdefault(k, (fid, v))
        env = dict(inst)
        env.update({k: v for k, v in entry.items() if k != "evidence"})
        ok, diag = evaluate_detailed(g.get("check"), env)
        if not ok:
            reasons.append("GUARD_FIELD_FAILS")
            if diag is None:
                details.append(f"{fid}: fails on {json.dumps(entry, sort_keys=True)}")
            else:
                details.append(f"{fid}: cannot be evaluated ({diag['kind']}: {diag['message']}) on "
                               f"{json.dumps(entry, sort_keys=True)}")
                if diagnostics is not None:
                    diagnostics.append(dict(diag, field=fid))
    extra = sorted(set(fields) - {g["id"] for g in edge["guard"]})
    if extra:
        details.append(f"unused fields ignored: {extra}")
    return sorted(set(reasons)), details
