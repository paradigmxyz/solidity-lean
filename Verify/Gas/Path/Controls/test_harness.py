"""Tests of the control harness (harness.py), with no Lean: lean's logs are given, or a fake lean
prints them.

  python3 Verify/Gas/Path/Controls/test_harness.py
"""

import json
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import harness as h

TEXT = """theorem a_theorem : 1 + 1 = 2 := by
  decide

theorem claim_nonvacuous : ∃ gas : Nat, 2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 :=
  ⟨22177, by decide, by decide⟩

theorem later : True := trivial
"""
DIAG = r"Tactic .decide. proved that the proposition\s+2 \^ 256 ≤ 22177\s+is false"
FALSE = "Tactic `decide` proved that the proposition\n  2 ^ 256 ≤ 22177\nis false"
SYNTAX = "unexpected token '∧'; expected term"
CONTROL = h.Control("c", "M.lean", "x", "y", "refused", "test", "claim_nonvacuous", DIAG)
META = h.Control("m", "M.lean", "x", "y", "not-credited", "test", "claim_nonvacuous", DIAG,
                 reason=r"unexpected token '∧'; expected term", reason_decl="claim_nonvacuous")
CWD = "/work/root"
MUTANT = "/work/out/M.lean"
SIB = "/work/out/m.sibling.lean"


def log(line, msg, file=MUTANT):
    return f"{file}:{line}:4: error: {msg}\n'later' depends on axioms: []\n"


def judge(control, exit_code, text_log, sibling=None):
    return h.judge(control, TEXT, h.Compile(exit_code, text_log), MUTANT, CWD, sibling, TEXT, SIB)


class Refused(unittest.TestCase):
    def test_the_expected_diagnostic_in_the_declaration_is_credited(self):
        r = judge(CONTROL, 1, log(5, FALSE))
        self.assertEqual((r.outcome, r.passed, r.credited), ("refused", True, True))

    def test_a_syntax_error_is_not_credited(self):
        r = judge(CONTROL, 1, log(4, SYNTAX))
        self.assertEqual((r.outcome, r.passed, r.credited), ("unexplained", False, False))

    def test_an_unknown_identifier_is_not_credited(self):
        r = judge(CONTROL, 1, log(5, "Unknown identifier `noSuchGas`"))
        self.assertEqual((r.outcome, r.passed), ("unexplained", False))

    def test_the_diagnostic_in_another_declaration_is_not_credited(self):
        self.assertEqual(judge(CONTROL, 1, log(7, FALSE)).outcome, "unexplained")
        self.assertEqual(judge(CONTROL, 1, log(2, FALSE)).outcome, "unexplained")

    def test_an_error_in_another_file_is_not_credited(self):
        r = judge(CONTROL, 1, log(5, FALSE, SIB) + log(2, "unknown module prefix"))
        self.assertEqual((r.outcome, r.passed, r.credited), ("unexplained", False, False))
        self.assertFalse(judge(CONTROL, 1, log(5, FALSE, "/elsewhere/M.lean")).credited)
        self.assertFalse(judge(CONTROL, 1, log(5, FALSE, "M.lean")).credited)

    def test_the_mutant_by_a_relative_path_is_credited(self):
        r = judge(CONTROL, 1, log(5, FALSE, "../out/M.lean"))
        self.assertEqual((r.outcome, r.credited, r.matched_file), ("refused", True, "../out/M.lean"))

    def test_the_right_diagnostic_with_another_exit_fails(self):
        # A crash (a signal) or any exit but the expected 1, with the refusal in the log: failed.
        r = judge(CONTROL, -11, log(5, FALSE))
        self.assertEqual((r.outcome, r.passed), ("exit--11", False))
        r = judge(CONTROL, 0, log(5, FALSE))
        self.assertEqual((r.outcome, r.passed), ("exit-0", False))

    def test_a_clean_compile_is_not_refused(self):
        r = judge(CONTROL, 0, "")
        self.assertEqual((r.outcome, r.passed), ("exit-0", False))


class NotCredited(unittest.TestCase):
    def test_the_named_reason_with_the_expected_exit_passes(self):
        r = judge(META, 1, log(5, SYNTAX))
        self.assertEqual((r.outcome, r.passed), ("not-credited", True))
        self.assertIn(SYNTAX, r.reason_error)

    def test_a_nonzero_exit_with_the_wrong_diagnostic_fails(self):
        # An unknown identifier where a syntax error was expected: not the control's reason.
        r = judge(META, 1, log(5, "Unknown identifier `noSuchGas`"))
        self.assertEqual((r.outcome, r.passed), ("unexplained", False))
        # A nonzero exit with no diagnostic at all.
        r = judge(META, 1, "")
        self.assertEqual((r.outcome, r.passed), ("unexplained", False))

    def test_the_reason_outside_its_declaration_or_file_fails(self):
        self.assertEqual(judge(META, 1, log(7, SYNTAX)).outcome, "unexplained")
        self.assertEqual(judge(META, 1, log(5, SYNTAX, SIB)).outcome, "unexplained")

    def test_the_reason_with_another_exit_fails(self):
        r = judge(META, 134, log(5, SYNTAX))
        self.assertEqual((r.outcome, r.passed), ("exit-134", False))

    def test_a_timeout_fails(self):
        r = judge(META, None, log(5, SYNTAX))
        self.assertEqual((r.outcome, r.passed), ("timeout", False))

    def test_the_refusal_credited_fails(self):
        r = judge(META, 1, log(5, SYNTAX) + log(5, FALSE))
        self.assertEqual((r.outcome, r.passed), ("refused", False))


class Sibling(unittest.TestCase):
    SIBM = h.Control("s", "M.lean", "x", "y", "not-credited", "test", "claim_nonvacuous", DIAG,
                     sibling=("x", "z"), reason=r"unknown module prefix")

    def test_the_sibling_failing_with_the_refusal_passes(self):
        sib = h.Compile(1, log(5, FALSE, SIB))
        r = judge(self.SIBM, 1, log(5, FALSE, SIB) + log(2, "unknown module prefix"), sib)
        self.assertEqual((r.outcome, r.passed, r.credited), ("not-credited", True, False))
        self.assertIn("2 ^ 256 ≤ 22177", r.sibling_error)

    def test_the_sibling_failing_for_another_reason_fails(self):
        sib = h.Compile(1, log(5, SYNTAX, SIB))
        r = judge(self.SIBM, 1, log(5, SYNTAX, SIB) + log(2, "unknown module prefix"), sib)
        self.assertEqual((r.outcome, r.passed), ("sibling-did-not-fail", False))

    def test_the_sibling_with_another_exit_fails(self):
        for code in (0, None, -9):
            sib = h.Compile(code, log(5, FALSE, SIB))
            r = judge(self.SIBM, 1, log(5, FALSE, SIB) + log(2, "unknown module prefix"), sib)
            self.assertEqual((r.outcome, r.passed), ("sibling-did-not-fail", False), code)

    def test_the_sibling_absent_fails(self):
        r = judge(self.SIBM, 1, log(2, "unknown module prefix"), None)
        self.assertEqual((r.outcome, r.passed), ("sibling-did-not-fail", False))


FAKE = """import sys, time
f = sys.argv[1]
mode = open(sys.argv[0] + '.mode').read().strip()
if mode == 'sleep':
    time.sleep(30)
if f.endswith('.sibling.lean'):
    print(f + ':5:4: error: Tactic `decide` proved that the proposition\\n  2 ^ 256 ≤ 22177\\nis false')
elif mode == 'wrong':
    print(f + ':5:4: error: Unknown identifier `noSuchGas`')
else:
    print(f + ':5:4: error: ' + %r)
sys.exit(1)
""" % SYNTAX


class Run(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.d = pathlib.Path(self.tmp.name)
        (self.d / "M.lean").write_text(TEXT)
        self.fake = self.d / "fake_lean.py"
        self.fake.write_text(FAKE)
        self.meta = h.Control("m", "M.lean", "⟨22177", "⟨22177 ", "not-credited", "t",
                              "claim_nonvacuous", DIAG, reason=r"unexpected token '∧'; expected term",
                              reason_decl="claim_nonvacuous")

    def tearDown(self):
        self.tmp.cleanup()

    def go(self, mode, controls, timeout=20):
        pathlib.Path(str(self.fake) + ".mode").write_text(mode)
        rc = h.run(controls, self.d, self.d / "out", lean=("python3", str(self.fake)), timeout=timeout)
        return rc, json.loads((self.d / "out" / "summary.json").read_text())["results"]

    def test_a_meta_control_with_its_reason_passes(self):
        rc, rs = self.go("syntax", [self.meta])
        self.assertEqual((rc, rs[0]["outcome"]), (0, "not-credited"))

    def test_a_meta_control_with_the_wrong_diagnostic_fails(self):
        rc, rs = self.go("wrong", [self.meta])
        self.assertEqual((rc, rs[0]["outcome"], rs[0]["passed"]), (1, "unexplained", False))

    def test_a_meta_control_that_times_out_fails(self):
        rc, rs = self.go("sleep", [self.meta], timeout=1)
        self.assertEqual((rc, rs[0]["outcome"], rs[0]["exit"], rs[0]["passed"]), (1, "timeout", None, False))

    def test_a_sibling_run(self):
        sib = h.Control("s", "M.lean", "theorem a_theorem", "theorem a_theorem ", "not-credited", "t",
                        "claim_nonvacuous", DIAG, sibling=("⟨22177", "⟨22177 "),
                        reason=r"unexpected token '∧'; expected term")
        rc, rs = self.go("syntax", [sib])
        self.assertEqual((rc, rs[0]["outcome"], rs[0]["credited"], rs[0]["sibling_exit"]), (0, "not-credited", False, 1))
        self.assertIn("2 ^ 256 ≤ 22177", rs[0]["sibling_error"])

    def test_an_empty_set_fails(self):
        self.assertEqual(h.run([], self.d, self.d / "out0"), 1)
        s = json.loads((self.d / "out0" / "summary.json").read_text())
        self.assertEqual((s["controls"], s["passed"]), (0, 0))

    def test_a_missing_site_fails(self):
        c = h.Control("c", "M.lean", "absent text", "y", "refused", "t", "claim_nonvacuous", DIAG)
        rc, rs = self.go("syntax", [c])
        self.assertEqual((rc, rs[0]["outcome"]), (1, "not-run"))


class WellFormed(unittest.TestCase):
    def test_controls_are_well_formed(self):
        with self.assertRaises(ValueError):
            h.Control("c", "M.lean", None, None, "refused", "t")
        with self.assertRaises(ValueError):
            h.Control("c", "M.lean", "x", "y", "rejected", "t", "d", "p")
        with self.assertRaises(ValueError):  # a meta-control without its reason
            h.Control("m", "M.lean", "x", "y", "not-credited", "t", "d", "p")
        with self.assertRaises(ValueError):  # a reason on a refusal
            h.Control("c", "M.lean", "x", "y", "refused", "t", "d", "p", reason="r")

    def test_decl_span(self):
        self.assertEqual(h.decl_span(TEXT, "claim_nonvacuous"), (4, 6))
        self.assertIsNone(h.decl_span(TEXT, "absent"))


if __name__ == "__main__":
    unittest.main()
