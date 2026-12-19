#!/usr/bin/env python3
"""Regression tests for the runner's lexical classification (`lex`, `imports_of`, `lint`).

Every HIDDEN snippet places `#eval` after one lexical form. Lean v4.30.0 runs that `#eval` (checked
by hand with `lean`, see RUNNER.md); the lint must see it or report a lexical error. Every CLEAN
snippet is ordinary Lean and must pass the lint. Run: python3 runner/test_lexer.py (build.sh runs it).
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from crrg_runner import imports_of, lex, lint  # noqa: E402

EVAL = "\n#eval (2 + 2 : Nat)\n"

HIDDEN = {
    "char dquote": "def c : Char := '\"'",
    "char escaped quote": "def c : Char := '\\''\ndef s := \"a\"",
    "char backslash": "def c : Char := '\\\\'\ndef s := \"a\"",
    "char hex dquote": "def c := '\\x22'",
    "char unicode dquote": "def c := '\\u0022'",
    "nested comment with quote": "/- a /- b -/ \" -/",
    "raw string hash": "def s := r#\"a\"b\"#",
    "raw string backslash": "def s := r\"\\\"",
    "raw string two hashes": "def s := r##\"x\"#y\"##",
    "raw string many hashes": "def s := r" + "#" * 400 + "\"a\"b\"" + "#" * 400,
    "interpolation nested string": "def a := s!\"{\"\\\"\"}\"",
    "interpolation char": "def a := s! \"{'\"'}\"",
    "interpolation close brace in string": "def a := f!\"{ \"}\" }\"",
    "nested interpolation": "def a := s!\"{s!\"{\"}\"}\"}\"",
    "guillemet name with quote": "def \u00abx\"y\u00bb := 1",
    "number then char": "def x := 2'\"'",
    "primed identifier": "def x' := 1\ndef y := x'",
    "dotted ident ending in s!": "def Foo.s! (s : String) := s\ndef a := Foo.s! \"{\"",
    "escaped quote in string": "def a := \"\\\"\"",
    "string gap": "def a := \"a\\\n  b\"",
    "char dash then comment": "def a := '-'--\"",
    "lambda then char": "def a := fun _ => \u03bb'\"'",
}

CLEAN = {
    "strings and comments mention meta": "/-! no `import Lean`, no #eval -/\n-- elab\ndef s := \"elab #eval\"\n",
    "char literals": "def cs : List Char := ['\"', '\\'', '\\\\', '\\x22', '\\u0022', '\\n']\n",
    "raw strings": "def a := r\"C:\\dir\\\"\ndef b := r#\"say \"elab\" here\"#\n",
    "interpolation": "def q : Char := 'x'\ndef a : String := s!\"{\"#eval\"} and {q}\"\n",
    "guillemet name": "def \u00abweird\"name\u00bb : Nat := 1\n",
    "primes": "theorem foo' : True := trivial\ndef h'' := foo'\n",
}


class Lexer(unittest.TestCase):
    def test_hidden_eval_is_seen(self):
        for name, pre in HIDDEN.items():
            for post in (EVAL, EVAL + 'def zz := ""\n', EVAL + 'def zz := """"\n'):
                with self.subTest(name=name, post=post):
                    reasons, _ = lint(pre + post, [])
                    self.assertTrue({"META_COMMAND", "LEX_ERROR"} & set(reasons), reasons)

    def test_clean_passes(self):
        for name, src in CLEAN.items():
            with self.subTest(name=name):
                self.assertEqual(lint(src, []), ([], []))

    def test_lex_errors(self):
        for src in ["def c := 'ab'\n", "def s := \"abc\n", "/- open\n", "def s := r#\"x\"\n",
                    "def \u00abopen := 1\n", "def a := s!\"{1\n"]:
            with self.subTest(src=src):
                self.assertTrue(lex(src)[1])

    def test_line_structure_kept(self):
        src = "/- a\nb -/\ndef s := \"x\\\ny\"\nr#\"p\nq\"#\n#eval 1\n"
        text, errs = lex(src)
        self.assertEqual(errs, [])
        self.assertEqual(text.count("\n"), src.count("\n"))
        self.assertIn("line 7: #eval", lint(src, [])[1])


class Imports(unittest.TestCase):
    def test_forms(self):
        cases = {
            "import Lean\n": ["Lean"],
            "import \u00abLean\u00bb\n": ["Lean"],
            "import \u00abLean\u00bb.Elab\n": ["Lean.Elab"],
            "import Lean.\u00abElab\u00bb\n": ["Lean.Elab"],
            "module\npublic import Lean.Elab\n": ["Lean.Elab"],
            "meta import Std\n": ["Std"],
            "import all Lake\n": ["Lake"],
            "  import   CRRGCore  import Foo.Bar\n": ["CRRGCore", "Foo.Bar"],
            "-- import Lean\n/- import Lean -/\ndef s := \"import Lean\"\n": [],
        }
        for src, want in cases.items():
            with self.subTest(src=src):
                self.assertEqual(imports_of(lex(src)[0]), want)

    def test_lint_meta_import(self):
        for src in ["import \u00abLean\u00bb\n", "import \u00abLean\u00bb.Elab\n", "module\npublic import Lean\n",
                    "import \u00abCRRGTools\u00bb\n"]:
            with self.subTest(src=src):
                self.assertIn("META_IMPORT", lint(src, [])[0])


if __name__ == "__main__":
    unittest.main(verbosity=1)
