#!/usr/bin/env python3
"""The one inventory of the runner suite and the worked examples, and the counts the docs quote.

The source of truth is the file tree: runner/tests/<case>/ (written by runner/make_tests.py) and
examples/*/step*/. Docs quote a count only between markers, for example

    the runner suite passes <!-- crrg:runs -->59<!-- /crrg -->/<!-- crrg:runs -->59<!-- /crrg -->

Usage:
    python3 runner/inventory.py           print the counts
    python3 runner/inventory.py --check   exit 1 if a marked count in a doc is stale, or if a doc
                                          quotes a suite count outside the markers
    python3 runner/inventory.py --write   rewrite every marked count from the tree
"""

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)                  # crrg-core/
ROOT = os.path.dirname(PKG)                  # the repository
TESTS = os.path.join(HERE, "tests")
EXAMPLES = os.path.join(PKG, "examples")
DOCS = [os.path.join(ROOT, "README.md"), os.path.join(ROOT, "Spec.md"),
        os.path.join(PKG, "README.md"), os.path.join(PKG, "RUNNER.md"), os.path.join(PKG, "STATUS.md")]

MARK = re.compile(r"<!-- crrg:([a-z0-9-]+) -->(.*?)<!-- /crrg -->")
# A suite count quoted without markers: "47/47 runs", "47/47 (45 cases", "tests/*`: 40 cases".
UNMARKED = re.compile(r"(?<![\d>])\d+/\d+ (?:runs|\(\d+ cases)|runner/tests/\*`?: \d+ cases")


def counts():
    cases = sorted(d for d in os.listdir(TESTS) if os.path.isdir(os.path.join(TESTS, d)))
    bypass = guard = 0
    for c in cases:
        exp = json.load(open(os.path.join(TESTS, c, "expect.json"), encoding="utf-8"))
        man = json.load(open(os.path.join(TESTS, c, "manifest.json"), encoding="utf-8"))
        bypass += "reasons_if_lint_bypassed" in exp
        guard += "guard_claim" in man
    steps = 0
    for ex in sorted(os.listdir(EXAMPLES)):
        d = os.path.join(EXAMPLES, ex)
        if os.path.isdir(d):
            steps += sum(1 for s in os.listdir(d) if s.startswith("step") and os.path.isdir(os.path.join(d, s)))
    return {
        "cases": len(cases),
        "runs": len(cases) + bypass,
        "bypass-runs": bypass,
        "guard-cases": guard,
        "r1-cases": sum(c.startswith("r1_") for c in cases),
        "lex-cases": sum(c.startswith("lex_") or c in ("import_guillemet", "import_guillemet_dotted",
                                                         "import_module_system") for c in cases),
        "example-steps": steps,
    }


def scan(write):
    want = {k: str(v) for k, v in counts().items()}
    problems = []
    for path in DOCS:
        if not os.path.exists(path):
            continue
        text = open(path, encoding="utf-8").read()
        rel = os.path.relpath(path, ROOT)

        def fix(m):
            key, val = m.group(1), m.group(2)
            if key not in want:
                problems.append(f"{rel}: unknown inventory key {key!r}")
                return m.group(0)
            if val != want[key]:
                problems.append(f"{rel}: {key} is {val}, the tree has {want[key]}")
            return f"<!-- crrg:{key} -->{want[key]}<!-- /crrg -->"

        new = MARK.sub(fix, text)
        for m in UNMARKED.finditer(MARK.sub("", text)):
            problems.append(f"{rel}: suite count {m.group(0)!r} outside inventory markers")
        if write and new != text:
            open(path, "w", encoding="utf-8").write(new)
    return problems


def main(argv):
    c = counts()
    if "--write" in argv:
        scan(True)
        left = [p for p in scan(False)]
        for p in left:
            print(p)
        return 1 if left else 0
    if "--check" in argv:
        problems = scan(False)
        for p in problems:
            print(p)
        print(f"inventory: {c['cases']} cases, {c['runs']} runs, {c['example-steps']} example steps; "
              f"docs {'stale' if problems else 'in agreement'}")
        return 1 if problems else 0
    print(json.dumps(c, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
