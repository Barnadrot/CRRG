#!/usr/bin/env python3
"""Runs the runner on every step of every worked example (examples/*/step*/) and compares the verdict,
the reasons and the tag with expect.json. expected_output.json holds the full verdict of a reference run.
Exits non-zero on any mismatch. Run from anywhere: python3 examples/gauss_induction/check_examples.py"""

import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RUNNER = os.path.join(os.path.dirname(os.path.dirname(HERE)), "runner", "crrg_runner.py")


def main():
    fails = 0
    steps = sorted(d for d in os.listdir(HERE) if d.startswith("step") and os.path.isdir(os.path.join(HERE, d)))
    for step in steps:
        d = os.path.join(HERE, step)
        exp = json.load(open(os.path.join(d, "expect.json"), encoding="utf-8"))
        p = subprocess.run([sys.executable, RUNNER, os.path.join(d, "manifest.json")], capture_output=True, text=True)
        try:
            got = json.loads(p.stdout)
        except json.JSONDecodeError:
            got = {"verdict": "runner-crash", "reasons": [], "tag": None}
        ok = (got["verdict"], got["reasons"], got.get("tag")) == (exp["verdict"], exp["reasons"], exp.get("tag"))
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'}  {step}: expected {exp['verdict']} {exp['reasons']} tag={exp.get('tag')}; "
              f"got {got['verdict']} {got['reasons']} tag={got.get('tag')}")
    print(f"{len(steps) - fails}/{len(steps)} example steps as expected")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
