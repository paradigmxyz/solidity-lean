"""Tests of the control harness (harness.py), with no Lean: lean's logs are given.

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
CONTROL = h.Control("c", "M.lean", "x", "y", "refused", "test", "claim_nonvacuous", DIAG)


CWD = "/work/root"
MUTANT = "/work/out/M.lean"


def log(line, msg, file=MUTANT):
    return f"{file}:{line}:4: error: {msg}\n'later' depends on axioms: []\n"


def judge(control, exit_code, text_log):
    return h.judge(control, TEXT, exit_code, text_log, MUTANT, CWD)


class Judge(unittest.TestCase):
    def test_the_expected_diagnostic_in_the_declaration_is_credited(self):
        r = judge(CONTROL, 1, log(5, FALSE))
        self.assertEqual((r.outcome, r.passed, r.credited), ("refused", True, True))

    def test_a_syntax_error_is_not_credited(self):
        r = judge(CONTROL, 1, log(4, "unexpected token '∧'; expected term"))
        self.assertEqual((r.outcome, r.passed, r.credited), ("not-credited", False, False))

    def test_an_unknown_identifier_is_not_credited(self):
        r = judge(CONTROL, 1, log(5, "Unknown identifier `noSuchGas`"))
        self.assertEqual((r.outcome, r.passed), ("not-credited", False))

    def test_the_diagnostic_in_another_declaration_is_not_credited(self):
        self.assertEqual(judge(CONTROL, 1, log(7, FALSE)).outcome, "not-credited")
        self.assertEqual(judge(CONTROL, 1, log(2, FALSE)).outcome, "not-credited")

    def test_a_clean_compile_is_accepted_not_refused(self):
        r = judge(CONTROL, 0, "")
        self.assertEqual((r.outcome, r.passed), ("accepted", False))

    def test_a_not_credited_control_passes_only_on_an_unrelated_error(self):
        meta = h.Control("m", "M.lean", "x", "y", "not-credited", "test", "claim_nonvacuous", DIAG)
        r = judge(meta, 1, log(4, "unexpected token '∧'; expected term"))
        self.assertEqual((r.outcome, r.passed), ("not-credited", True))
        r = judge(meta, 1, log(5, FALSE))
        self.assertEqual((r.outcome, r.passed), ("refused", False))

    def test_an_error_in_another_file_is_not_credited(self):
        # The right line and message, from a module the mutant imports: not the mutant's refusal.
        r = judge(CONTROL, 1, log(5, FALSE, "/work/out/c.sibling.lean") + log(2, "unknown module prefix"))
        self.assertEqual((r.outcome, r.passed, r.credited), ("not-credited", False, False))
        # The same basename in another directory is another file.
        r = judge(CONTROL, 1, log(5, FALSE, "/elsewhere/M.lean"))
        self.assertEqual((r.outcome, r.credited), ("not-credited", False))
        r = judge(CONTROL, 1, log(5, FALSE, "M.lean"))
        self.assertEqual((r.outcome, r.credited), ("not-credited", False))

    def test_the_mutant_by_a_relative_path_is_credited(self):
        r = judge(CONTROL, 1, log(5, FALSE, "../out/M.lean"))
        self.assertEqual((r.outcome, r.credited, r.matched_file), ("refused", True, "../out/M.lean"))

    def test_a_not_credited_sibling_control_passes(self):
        meta = h.Control("m", "M.lean", "x", "y", "not-credited", "test", "claim_nonvacuous", DIAG,
                         sibling=("x", "z"))
        sib = h.ErrorBlock("/work/out/m.sibling.lean", 5, FALSE)
        both = log(5, FALSE, "/work/out/m.sibling.lean") + log(2, "unknown module prefix")
        r = h.judge(meta, TEXT, 1, both, MUTANT, CWD, sib)
        self.assertEqual((r.outcome, r.passed), ("not-credited", True))
        # Without the sibling's own error in the log, the control shows nothing.
        r = h.judge(meta, TEXT, 1, log(2, "unknown module prefix"), MUTANT, CWD, None)
        self.assertEqual((r.outcome, r.passed), ("sibling-did-not-fail", False))

    def test_decl_span(self):
        self.assertEqual(h.decl_span(TEXT, "claim_nonvacuous"), (4, 6))
        self.assertIsNone(h.decl_span(TEXT, "absent"))


class Run(unittest.TestCase):
    def test_an_empty_set_fails(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(h.run([], d, pathlib.Path(d) / "out"), 1)
            s = json.loads((pathlib.Path(d) / "out" / "summary.json").read_text())
            self.assertEqual((s["controls"], s["passed"]), (0, 0))

    def test_a_missing_site_fails(self):
        with tempfile.TemporaryDirectory() as d:
            (pathlib.Path(d) / "M.lean").write_text(TEXT)
            c = h.Control("c", "M.lean", "absent text", "y", "refused", "t", "claim_nonvacuous", DIAG)
            self.assertEqual(h.run([c], d, pathlib.Path(d) / "out", lean=("true",)), 1)

    def test_a_sibling_run(self):
        # A fake lean: the sibling fails with the diagnostic at line 5, the mutant on its import.
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "M.lean").write_text(TEXT.replace("theorem a_theorem", "theorem a_theorem"))
            fake = d / "fake_lean.py"
            fake.write_text(
                "import sys\n"
                "f = sys.argv[1]\n"
                "if f.endswith('.sibling.lean'):\n"
                "    print(f + ':5:4: error: Tactic ' + chr(96) + 'decide' + chr(96) + ' proved that the proposition\\n  2 ^ 256 ≤ 22177\\nis false')\n"
                "else:\n"
                "    print(f + ':1:0: error: unknown module prefix')\n"
                "sys.exit(1)\n")
            meta = h.Control("m", "M.lean", "theorem a_theorem", "theorem a_theorem ", "not-credited", "t",
                             "claim_nonvacuous", DIAG, sibling=("⟨22177", "⟨22177 "))
            self.assertEqual(h.run([meta], d, d / "out", lean=("python3", str(fake))), 0)
            r = json.loads((d / "out" / "summary.json").read_text())["results"][0]
            self.assertEqual((r["outcome"], r["credited"]), ("not-credited", False))
            self.assertIn("2 ^ 256 ≤ 22177", r["sibling_error"])

    def test_controls_are_well_formed(self):
        with self.assertRaises(ValueError):
            h.Control("c", "M.lean", None, None, "refused", "t")
        with self.assertRaises(ValueError):
            h.Control("c", "M.lean", "x", "y", "rejected", "t", "d", "p")


if __name__ == "__main__":
    unittest.main()
