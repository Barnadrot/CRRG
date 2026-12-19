#!/usr/bin/env python3
"""Regression tests for runner/guard_fields.py: every check branch, on valid, false and undefined or
invalid input. An undefined or invalid expression must FAIL with a structured diagnostic, and never
raise. Run: python3 runner/test_guard_fields.py (build.sh runs it)."""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard_fields import check_guard_claim, evaluate, evaluate_detailed  # noqa: E402

ENV = {"m": 11, "k": 4, "x": 25, "lo": 20, "hi": 30, "f": 4.0, "b": True, "s": "11"}


class Branches(unittest.TestCase):
    def assertHolds(self, check):
        self.assertEqual(evaluate_detailed(check, ENV), (True, None))

    def assertFalseNoDiag(self, check):
        self.assertEqual(evaluate_detailed(check, ENV), (False, None))

    def assertDiag(self, check, kind):
        ok, diag = evaluate_detailed(check, ENV)
        self.assertFalse(ok)
        self.assertIsInstance(diag, dict)
        self.assertEqual(diag["kind"], kind)
        self.assertEqual(set(diag), {"kind", "op", "expr", "message"})
        self.assertFalse(evaluate(check, ENV))

    # odd
    def test_odd(self):
        self.assertHolds({"var": "m", "op": "odd"})
        self.assertFalseNoDiag({"var": "k", "op": "odd"})
        self.assertDiag({"var": "q", "op": "odd"}, "UNDEFINED_NAME")
        self.assertDiag({"var": "s", "op": "odd"}, "NOT_AN_INTEGER")
        self.assertDiag({"var": "b", "op": "odd"}, "NOT_AN_INTEGER")

    # divides
    def test_divides(self):
        self.assertHolds({"op": "divides", "var": "k", "of": "m+1"})
        self.assertFalseNoDiag({"op": "divides", "var": "k", "of": "m"})
        self.assertDiag({"op": "divides", "var": "k", "of": "q+1"}, "UNDEFINED_NAME")
        self.assertDiag({"op": "divides", "var": "q", "of": "m+1"}, "UNDEFINED_NAME")
        self.assertDiag({"op": "divides", "var": "k", "of": "m/2"}, "INVALID_EXPR")
        self.assertDiag({"op": "divides", "var": "k", "of": "m**99"}, "INVALID_EXPR")

    def test_divides_by_zero_is_false(self):
        self.assertEqual(evaluate_detailed({"op": "divides", "var": "z", "of": "m"}, {"z": 0, "m": 4}),
                         (False, None))

    # comparisons: value, var2 and expr right-hand sides, every operator
    def test_compare_ops(self):
        for op, yes, no in [("==", 11, 12), ("<=", 11, 10), (">=", 11, 12), ("<", 12, 11), (">", 10, 11)]:
            self.assertHolds({"var": "m", "op": op, "value": yes})
            self.assertFalseNoDiag({"var": "m", "op": op, "value": no})
            self.assertDiag({"var": "q", "op": op, "value": yes}, "UNDEFINED_NAME")

    def test_compare_var2(self):
        self.assertHolds({"var": "k", "op": "<", "var2": "m"})
        self.assertFalseNoDiag({"var": "m", "op": "<", "var2": "k"})
        self.assertDiag({"var": "k", "op": "<", "var2": "q"}, "UNDEFINED_NAME")
        self.assertDiag({"var": "k", "op": "<", "var2": "s"}, "NOT_AN_INTEGER")

    def test_compare_expr(self):
        self.assertHolds({"var": "m", "op": "<=", "expr": "4*k"})
        self.assertHolds({"var": "m", "op": "==", "expr": "3*(k-1)+2"})
        self.assertHolds({"var": "m", "op": ">", "expr": "-k"})
        self.assertFalseNoDiag({"var": "m", "op": "<=", "expr": "2*k"})
        # the reader's report: an undefined name in the generic branch used to raise NameError
        self.assertDiag({"var": "m", "op": "<=", "expr": "4*q"}, "UNDEFINED_NAME")
        self.assertDiag({"var": "m", "op": "<=", "expr": "4*f"}, "NOT_AN_INTEGER")
        self.assertDiag({"var": "m", "op": "<=", "expr": "4*"}, "INVALID_EXPR")
        self.assertDiag({"var": "m", "op": "<=", "expr": "(4*k"}, "INVALID_EXPR")
        self.assertDiag({"var": "m", "op": "<=", "expr": "__import__"}, "UNDEFINED_NAME")
        self.assertDiag({"var": "m", "op": "<=", "expr": "k.real"}, "INVALID_EXPR")
        self.assertDiag({"var": "m", "op": "<=", "expr": 4}, "INVALID_EXPR")

    def test_compare_value_type(self):
        self.assertDiag({"var": "m", "op": "==", "value": "11"}, "NOT_AN_INTEGER")
        self.assertDiag({"var": "m", "op": "=="}, "INVALID_CHECK")

    # all
    def test_all(self):
        self.assertHolds({"all": [{"var": "x", "op": ">=", "var2": "lo"}, {"var": "x", "op": "<=", "var2": "hi"}]})
        self.assertFalseNoDiag({"all": [{"var": "x", "op": ">=", "var2": "lo"}, {"var": "x", "op": ">", "var2": "hi"}]})
        self.assertDiag({"all": [{"var": "x", "op": ">=", "var2": "lo"}, {"var": "x", "op": "<=", "expr": "hi+q"}]},
                        "UNDEFINED_NAME")

    # malformed checks
    def test_malformed(self):
        self.assertDiag({"var": "m", "op": "!=", "value": 1}, "INVALID_CHECK")
        self.assertDiag("m > 1", "INVALID_CHECK")
        self.assertDiag({"op": "odd"}, "INVALID_CHECK")


DEMO_INST = {"mode": 1, "m": 11, "k": 4, "lo": 20, "hi": 30}
DEMO_OK = {"mode_1": {}, "m_odd": {}, "m_certified": {"evidence": "e"}, "k_divides": {}, "k_range": {},
           "x_window": {"x": 25}, "profile": {"witness": "w-1", "minDeg": 2, "mass": 36}}


def claim(instance=None, **fields):
    f = dict(DEMO_OK, **fields)
    return {"family": "demo", "arrow": "toy-edge", "instance": dict(DEMO_INST, **(instance or {})), "fields": f}


class Claims(unittest.TestCase):
    def test_accept(self):
        diags = []
        self.assertEqual(check_guard_claim(claim(), diags)[0], [])
        self.assertEqual(diags, [])

    def test_false(self):
        diags = []
        self.assertEqual(check_guard_claim(claim(x_window={"x": 12}), diags)[0], ["GUARD_FIELD_FAILS"])
        self.assertEqual(diags, [])

    def test_float_step_reaches_expr(self):
        # k = 4.0 passes `k < m`, so `m <= 4*k` is evaluated with a non-integer k: this used to raise
        diags = []
        reasons, details = check_guard_claim(claim(instance={"k": 4.0}), diags)
        self.assertEqual(reasons, ["GUARD_FIELD_FAILS"])
        self.assertTrue(any(d["field"] == "k_range" and d["kind"] == "NOT_AN_INTEGER" for d in diags))
        self.assertTrue(any("cannot be evaluated" in d for d in details))

    def test_missing_name(self):
        diags = []
        inst = dict(DEMO_INST)
        del inst["hi"]
        c = claim()
        c["instance"] = inst
        reasons, _ = check_guard_claim(c, diags)
        self.assertEqual(reasons, ["GUARD_FIELD_FAILS"])
        self.assertEqual([(d["field"], d["kind"]) for d in diags], [("x_window", "UNDEFINED_NAME")])

    def test_entry_not_object(self):
        diags = []
        reasons, _ = check_guard_claim(claim(x_window=[25]), diags)
        self.assertEqual(reasons, ["GUARD_FIELD_FAILS"])
        self.assertEqual(diags[0]["kind"], "INVALID_ENTRY")

    def test_without_diagnostics_list(self):
        self.assertEqual(check_guard_claim(claim(instance={"k": 4.0}))[0], ["GUARD_FIELD_FAILS"])


if __name__ == "__main__":
    unittest.main(verbosity=1)
