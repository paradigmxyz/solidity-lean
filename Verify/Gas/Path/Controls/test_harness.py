"""Tests of the control harness (harness.py), with no Lean: lean's --json output is given, one
message per line as Lean 4.35 prints it, or a fake lean prints it.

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
EXTRA = "Application type mismatch: The argument\n  h\nhas type\n  True\nbut is expected to have type\n  False"
CONTROL = h.Control("c", "M.lean", "x", "y", "refused", "test", "claim_nonvacuous", DIAG)
META = h.Control("m", "M.lean", "x", "y", "not-credited", "test", "claim_nonvacuous", DIAG,
                 reason=r"unexpected token '∧'; expected term", reason_decl="claim_nonvacuous")
CWD = "/work/root"
MUTANT = "/work/out/M.lean"
SIB = "/work/out/m.sibling.lean"


def log(line, msg, file=MUTANT, kind="error", end=None):
    """One message of lean --json, then the information message #print axioms gives."""
    sev = {"warning": "warning", "info": "information"}.get(kind, "error")
    code = kind[len("error("):-1] + "._namedError" if kind.startswith("error(") else "[anonymous]"
    m = {"caption": "", "data": msg, "endPos": {"column": 6, "line": end or line}, "fileName": file,
         "isSilent": False, "keepFullRange": False, "kind": code, "pos": {"column": 2, "line": line},
         "severity": sev}
    info = dict(m, data="'later' depends on axioms: []", severity="information", kind="[anonymous]",
                pos={"column": 0, "line": 7}, endPos={"column": 6, "line": 7})
    return json.dumps(m) + "\n" + json.dumps(info) + "\n"


def judge(control, exit_code, text_log, sibling=None):
    return h.judge(control, TEXT, h.Compile(exit_code, text_log), MUTANT, CWD, sibling, TEXT, SIB)


class Refused(unittest.TestCase):
    def test_the_expected_diagnostic_in_the_declaration_is_credited(self):
        r = judge(CONTROL, 1, log(5, FALSE))
        self.assertEqual((r.outcome, r.passed, r.credited), ("refused", True, True))

    def test_a_second_unrelated_error_fails(self):
        r = judge(CONTROL, 1, log(5, FALSE) + log(7, EXTRA))
        self.assertEqual((r.outcome, r.passed), ("unexplained", False))
        self.assertEqual(len(r.unexplained), 1)

    def test_the_second_error_allowed_passes(self):
        c = h.Control("c", "M.lean", "x", "y", "refused", "test", "claim_nonvacuous", DIAG,
                      allowed=(h.Diagnostic("mutant", "later", r"Application type mismatch", "downstream"),))
        self.assertEqual(judge(c, 1, log(5, FALSE) + log(7, EXTRA)).outcome, "refused")
        # Allowed in another declaration, or another file, it is still unexplained.
        self.assertEqual(judge(c, 1, log(5, FALSE) + log(2, EXTRA)).outcome, "unexplained")
        self.assertEqual(judge(c, 1, log(5, FALSE) + log(7, EXTRA, SIB)).outcome, "unexplained")

    def test_warnings_and_info_do_not_count(self):
        r = judge(CONTROL, 1, log(5, FALSE) + log(7, "unused variable", kind="warning")
                  + log(7, "depends on axioms", kind="info"))
        self.assertEqual((r.outcome, r.errors), ("refused", 1))

    def test_an_error_with_a_code_counts(self):
        r = judge(CONTROL, 1, log(5, FALSE) + log(7, "Unknown identifier `x`", kind="error(lean.unknownIdentifier)"))
        self.assertEqual(r.outcome, "unexplained")

    def test_a_syntax_error_or_unknown_identifier_is_not_credited(self):
        self.assertEqual(judge(CONTROL, 1, log(4, SYNTAX)).outcome, "unexplained")
        self.assertEqual(judge(CONTROL, 1, log(5, "Unknown identifier `noSuchGas`")).outcome, "unexplained")

    def test_the_diagnostic_in_another_declaration_is_not_credited(self):
        self.assertEqual(judge(CONTROL, 1, log(7, FALSE)).outcome, "unexplained")
        self.assertEqual(judge(CONTROL, 1, log(2, FALSE)).outcome, "unexplained")

    def test_an_error_in_another_file_is_not_credited(self):
        r = judge(CONTROL, 1, log(5, FALSE, SIB))
        self.assertEqual((r.outcome, r.credited), ("unexplained", False))
        self.assertFalse(judge(CONTROL, 1, log(5, FALSE, "/elsewhere/M.lean")).credited)
        self.assertFalse(judge(CONTROL, 1, log(5, FALSE, "M.lean")).credited)

    def test_the_mutant_by_a_relative_path_is_credited(self):
        r = judge(CONTROL, 1, log(5, FALSE, "../out/M.lean"))
        self.assertEqual((r.outcome, r.credited), ("refused", True))

    def test_the_right_diagnostic_with_another_exit_fails(self):
        self.assertEqual(judge(CONTROL, -11, log(5, FALSE)).outcome, "exit--11")
        self.assertEqual(judge(CONTROL, 0, log(5, FALSE)).outcome, "exit-0")


class Accepted(unittest.TestCase):
    POS = h.Control("p", "M.lean", None, None, "accepted", "test")

    def test_a_clean_compile_passes(self):
        self.assertEqual(judge(self.POS, 0, log(7, "unused", kind="warning")).outcome, "accepted")

    def test_an_error_with_exit_0_fails(self):
        self.assertEqual(judge(self.POS, 0, log(7, EXTRA)).outcome, "unexplained")


class NotCredited(unittest.TestCase):
    def test_the_named_reason_with_the_expected_exit_passes(self):
        r = judge(META, 1, log(5, SYNTAX))
        self.assertEqual((r.outcome, r.passed), ("not-credited", True))

    def test_the_reason_with_an_extra_error_fails(self):
        r = judge(META, 1, log(5, SYNTAX) + log(7, EXTRA))
        self.assertEqual((r.outcome, r.passed), ("unexplained", False))

    def test_the_reason_with_the_extra_error_allowed_passes(self):
        m = h.Control("m", "M.lean", "x", "y", "not-credited", "test", "claim_nonvacuous", DIAG,
                      reason=r"unexpected token '∧'; expected term", reason_decl="claim_nonvacuous",
                      allowed=(h.Diagnostic("mutant", "later", r"Application type mismatch", "downstream"),))
        r = judge(m, 1, log(5, SYNTAX) + log(7, EXTRA))
        self.assertEqual((r.outcome, r.passed), ("not-credited", True))

    def test_a_nonzero_exit_with_the_wrong_diagnostic_fails(self):
        self.assertEqual(judge(META, 1, log(5, "Unknown identifier `noSuchGas`")).outcome, "unexplained")
        self.assertEqual(judge(META, 1, "").outcome, "unexplained")

    def test_the_reason_outside_its_declaration_or_file_fails(self):
        self.assertEqual(judge(META, 1, log(7, SYNTAX)).outcome, "unexplained")
        self.assertEqual(judge(META, 1, log(5, SYNTAX, SIB)).outcome, "unexplained")

    def test_another_exit_or_a_timeout_fails(self):
        self.assertEqual(judge(META, 134, log(5, SYNTAX)).outcome, "exit-134")
        self.assertEqual(judge(META, None, log(5, SYNTAX)).outcome, "timeout")

    def test_the_refusal_credited_fails(self):
        self.assertEqual(judge(META, 1, log(5, SYNTAX) + log(5, FALSE)).outcome, "refused")


class Sibling(unittest.TestCase):
    SIBM = h.Control("s", "M.lean", "x", "y", "not-credited", "test", "claim_nonvacuous", DIAG,
                     sibling=("x", "z"), reason=r"unknown module prefix")
    OWN = log(2, "unknown module prefix")

    def test_the_sibling_failing_with_the_refusal_passes(self):
        r = judge(self.SIBM, 1, self.OWN, h.Compile(1, log(5, FALSE, SIB)))
        self.assertEqual((r.outcome, r.passed, r.credited), ("not-credited", True, False))

    def test_the_sibling_log_with_an_extra_error_fails(self):
        r = judge(self.SIBM, 1, self.OWN, h.Compile(1, log(5, FALSE, SIB) + log(7, EXTRA, SIB)))
        self.assertEqual((r.outcome, r.passed), ("sibling-unexplained", False))
        self.assertEqual(len(r.sibling_unexplained), 1)

    def test_the_sibling_extra_error_allowed_passes(self):
        s = h.Control("s", "M.lean", "x", "y", "not-credited", "test", "claim_nonvacuous", DIAG,
                      sibling=("x", "z"), reason=r"unknown module prefix",
                      sibling_allowed=(h.Diagnostic("sibling", "later", r"Application type mismatch", "downstream"),))
        r = judge(s, 1, self.OWN, h.Compile(1, log(5, FALSE, SIB) + log(7, EXTRA, SIB)))
        self.assertEqual(r.outcome, "not-credited")

    def test_the_logs_are_checked_apart(self):
        # The sibling's refusal in the mutant's log is not the mutant's to explain.
        r = judge(self.SIBM, 1, self.OWN + log(5, FALSE, SIB), h.Compile(1, log(5, FALSE, SIB)))
        self.assertEqual((r.outcome, r.passed), ("unexplained", False))

    def test_the_sibling_failing_for_another_reason_fails(self):
        r = judge(self.SIBM, 1, self.OWN, h.Compile(1, log(5, SYNTAX, SIB)))
        self.assertEqual(r.outcome, "sibling-unexplained")

    def test_the_sibling_with_another_exit_fails(self):
        for code in (0, None, -9):
            r = judge(self.SIBM, 1, self.OWN, h.Compile(code, log(5, FALSE, SIB)))
            self.assertEqual(r.outcome, "sibling-unexplained", code)

    def test_the_sibling_absent_fails(self):
        self.assertEqual(judge(self.SIBM, 1, self.OWN, None).outcome, "sibling-unexplained")


FAKE = """import json, sys, time
f = sys.argv[-1]
mode = open(sys.argv[0] + '.mode').read().strip()
def say(line, data, sev='error'):
    print(json.dumps({'caption': '', 'data': data, 'endPos': {'column': 9, 'line': line}, 'fileName': f,
                      'isSilent': False, 'keepFullRange': False, 'kind': '[anonymous]',
                      'pos': {'column': 4, 'line': line}, 'severity': sev}))
if mode == 'sleep':
    time.sleep(30)
say(7, 'unused variable', 'warning')
if f.endswith('.sibling.lean'):
    say(5, 'Tactic `decide` proved that the proposition\\n  2 ^ 256 ≤ 22177\\nis false')
elif mode == 'wrong':
    say(5, 'Unknown identifier `noSuchGas`')
elif mode == 'text':
    print(f + ':5:4: error: ' + REASON)
elif mode == 'garbled':
    say(5, REASON)
    print('{"caption": "", "data": "truncated')
elif mode == 'stderr':
    say(5, REASON)
    print('uncaught exception', file=sys.stderr)
else:
    say(5, REASON)
    if mode == 'extra':
        say(7, 'Application type mismatch')
sys.exit(1)
""".replace("REASON", repr(SYNTAX))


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
        rc = h.run(controls, self.d, self.d / "out", lean=("python3", str(self.fake), "--json"), timeout=timeout)
        return rc, json.loads((self.d / "out" / "summary.json").read_text())["results"]

    def test_a_meta_control_with_its_reason_passes(self):
        self.assertEqual(self.go("syntax", [self.meta])[1][0]["outcome"], "not-credited")

    def test_a_meta_control_with_an_extra_error_fails(self):
        rc, rs = self.go("extra", [self.meta])
        self.assertEqual((rc, rs[0]["outcome"]), (1, "unexplained"))

    def test_a_meta_control_with_the_wrong_diagnostic_fails(self):
        rc, rs = self.go("wrong", [self.meta])
        self.assertEqual((rc, rs[0]["outcome"]), (1, "unexplained"))

    def test_a_meta_control_that_times_out_fails(self):
        rc, rs = self.go("sleep", [self.meta], timeout=1)
        self.assertEqual((rc, rs[0]["outcome"], rs[0]["exit"]), (1, "timeout", None))

    def test_a_malformed_json_line_fails_the_run(self):
        rc, rs = self.go("garbled", [self.meta])
        self.assertEqual((rc, rs[0]["outcome"], rs[0]["passed"]), (1, "malformed-output", False))
        self.assertIn("not JSON", rs[0]["malformed"][0])

    def test_lean_text_output_fails_the_run(self):
        # The text layout is no fallback: a line that is no JSON message fails the control.
        rc, rs = self.go("text", [self.meta])
        self.assertEqual((rc, rs[0]["outcome"]), (1, "malformed-output"))

    def test_output_on_stderr_fails_the_run(self):
        rc, rs = self.go("stderr", [self.meta])
        self.assertEqual((rc, rs[0]["outcome"]), (1, "malformed-output"))

    def test_a_sibling_run(self):
        sib = h.Control("s", "M.lean", "theorem a_theorem", "theorem a_theorem ", "not-credited", "t",
                        "claim_nonvacuous", DIAG, sibling=("⟨22177", "⟨22177 "),
                        reason=r"unexpected token '∧'; expected term")
        rc, rs = self.go("syntax", [sib])
        self.assertEqual((rc, rs[0]["outcome"], rs[0]["sibling_exit"]), (0, "not-credited", 1))

    def test_an_empty_set_fails(self):
        self.assertEqual(h.run([], self.d, self.d / "out0"), 1)

    def test_a_missing_site_fails(self):
        c = h.Control("c", "M.lean", "absent text", "y", "refused", "t", "claim_nonvacuous", DIAG)
        self.assertEqual(self.go("syntax", [c])[1][0]["outcome"], "not-run")


class Messages(unittest.TestCase):
    OK = json.loads(log(5, "m").splitlines()[0])

    def parse(self, v):
        return h.LeanMessage.parse(json.dumps(v))

    def test_a_message_parses(self):
        m = self.parse(self.OK)
        self.assertEqual((m.fileName, m.pos.line, m.endPos.line, m.severity, m.data), (MUTANT, 5, 5, "error", "m"))
        self.assertIsNone(self.parse(dict(self.OK, endPos=None)).endPos)

    def test_unknown_missing_and_mistyped_fields_are_refused(self):
        bad = [dict(self.OK, extra=1), {k: v for k, v in self.OK.items() if k != "kind"},
               {k: v for k, v in self.OK.items() if k != "endPos"},
               dict(self.OK, pos={"line": "5", "column": 4}), dict(self.OK, pos={"line": 5}),
               dict(self.OK, pos={"line": 5, "column": 4, "offset": 0}), dict(self.OK, severity="fatal"),
               dict(self.OK, isSilent=0), dict(self.OK, data=None)]
        for v in bad:
            with self.assertRaises(h.Malformed, msg=v):
                self.parse(v)
        for line in ["not json", "[]", '{"caption": ""']:
            with self.assertRaises(h.Malformed):
                h.LeanMessage.parse(line)

    def test_a_malformed_line_fails_the_control(self):
        r = judge(CONTROL, 1, log(5, FALSE) + "garbage\n")
        self.assertEqual((r.outcome, r.passed), ("malformed-output", False))
        r = judge(META, 1, log(5, SYNTAX) + '{"severity": "error"}\n')
        self.assertEqual((r.outcome, r.passed), ("malformed-output", False))

    def test_a_malformed_sibling_line_fails_the_control(self):
        sib = h.Compile(1, log(5, FALSE, SIB) + "garbage\n")
        self.assertEqual(judge(Sibling.SIBM, 1, Sibling.OWN, sib).outcome, "malformed-output")

    def test_stderr_fails_the_control(self):
        r = h.judge(CONTROL, TEXT, h.Compile(1, log(5, FALSE), "PANIC\n"), MUTANT, CWD)
        self.assertEqual(r.outcome, "malformed-output")

    def test_the_range_must_lie_in_the_declaration(self):
        # A message starting in the declaration but ending past it is not in it.
        self.assertEqual(judge(CONTROL, 1, log(5, FALSE, end=7)).outcome, "unexplained")


class Ranges(unittest.TestCase):
    OK = Messages.OK

    def line(self, **kw):
        return json.dumps(dict(self.OK, **kw)) + "\n"

    def test_a_key_given_twice_is_refused(self):
        line = json.dumps(self.OK)[:-1] + ', "severity": "warning"}'
        with self.assertRaisesRegex(h.Malformed, "key 'severity' given twice"):
            h.LeanMessage.parse(line)
        dup_pos = json.dumps(self.OK).replace('"pos": {"column": 2, "line": 5}', '"pos": {"column": 2, "line": 5, "line": 6}')
        with self.assertRaisesRegex(h.Malformed, "key 'line' given twice"):
            h.LeanMessage.parse(dup_pos)
        r = judge(CONTROL, 1, line + log(5, FALSE))
        self.assertEqual((r.outcome, r.passed), ("malformed-output", False))

    def test_an_end_before_its_start_is_refused(self):
        for end in ({"line": 4, "column": 9}, {"line": 5, "column": 1}):
            with self.assertRaisesRegex(h.Malformed, "comes before pos"):
                h.LeanMessage.parse(self.line(endPos=end))
        self.assertEqual(h.LeanMessage.parse(self.line(endPos={"line": 5, "column": 2})).endPos.column, 2)
        with self.assertRaisesRegex(h.Malformed, "no position"):
            h.LeanMessage.parse(self.line(pos={"line": 0, "column": 0}))
        r = judge(CONTROL, 1, log(5, FALSE) + self.line(endPos={"line": 4, "column": 0}))
        self.assertEqual(r.outcome, "malformed-output")

    def test_a_position_past_the_file_fails(self):
        # TEXT has 7 lines; line 2 is "  decide" (8 characters).
        r = judge(CONTROL, 1, log(5, FALSE) + self.line(pos={"line": 9, "column": 0}, endPos={"line": 9, "column": 1}))
        self.assertEqual(r.outcome, "malformed-output")
        self.assertIn("past the file's 7 lines", r.malformed[0])
        r = judge(CONTROL, 1, log(5, FALSE) + self.line(pos={"line": 2, "column": 2}, endPos={"line": 2, "column": 9}))
        self.assertEqual(r.outcome, "malformed-output")
        self.assertIn("past the line's 8 characters", r.malformed[0])
        # Past the sibling's file too.
        sib = h.Compile(1, log(5, FALSE, SIB) + json.dumps(dict(self.OK, fileName=SIB, pos={"line": 40, "column": 0},
                                                                 endPos=None)) + "\n")
        self.assertEqual(judge(Sibling.SIBM, 1, Sibling.OWN, sib).outcome, "malformed-output")

    def test_an_end_before_line_1_or_at_a_negative_column_is_refused(self):
        for end, shown in (({"line": 0, "column": 0}, "0:0"), ({"line": 0, "column": 3}, "0:3"),
                           ({"line": 6, "column": -1}, "6:-1"), ({"line": 5, "column": -1}, "5:-1")):
            with self.assertRaisesRegex(h.Malformed, f"endPos {shown} is no position"):
                h.LeanMessage.parse(self.line(endPos=end))
        with self.assertRaisesRegex(h.Malformed, "pos 5:-1 is no position"):
            h.LeanMessage.parse(self.line(pos={"line": 5, "column": -1}))
        # In a file the harness does not know, where no line count or length applies.
        far = dict(fileName="/elsewhere/X.lean", severity="warning", pos={"line": 900, "column": 50})
        r = judge(CONTROL, 1, log(5, FALSE) + self.line(endPos={"line": 901, "column": -1}, **far))
        self.assertEqual((r.outcome, r.passed), ("malformed-output", False))
        self.assertIn("endPos 901:-1 is no position", r.malformed[0])

    def test_an_end_past_the_file_fails_with_its_start_inside(self):
        # TEXT has 7 lines; line 2 is "  decide" (8 characters).
        for end, shown in (({"line": 9, "column": 0}, "endPos line 9 is past the file's 7 lines"),
                           ({"line": 8, "column": 1}, "endPos line 8 is past the file's 7 lines"),
                           ({"line": 6, "column": 1}, "endPos 6:1 is past the line's 0 characters")):
            r = judge(CONTROL, 1, log(5, FALSE) + self.line(severity="warning", endPos=end))
            self.assertEqual(r.outcome, "malformed-output", end)
            self.assertIn(shown, r.malformed[0])

    def test_the_end_of_the_file_is_a_position(self):
        eof = self.line(severity="warning", pos={"line": 8, "column": 0}, endPos={"line": 8, "column": 0})
        self.assertEqual(judge(CONTROL, 1, log(5, FALSE) + eof).outcome, "refused")

    def test_an_unknown_file_is_checked_for_order_only(self):
        far = self.line(severity="warning", fileName="/elsewhere/X.lean", pos={"line": 900, "column": 50}, endPos=None)
        self.assertEqual(judge(CONTROL, 1, log(5, FALSE) + far).outcome, "refused")


class WellFormed(unittest.TestCase):
    def test_controls_are_well_formed(self):
        bad = [
            dict(name="c", file="M.lean", old=None, new=None, expect="refused", why="t"),
            dict(name="c", file="M.lean", old="x", new="y", expect="rejected", why="t", decl="d", diagnostic="p"),
            dict(name="m", file="M.lean", old="x", new="y", expect="not-credited", why="t", decl="d", diagnostic="p"),
            dict(name="c", file="M.lean", old="x", new="y", expect="refused", why="t", decl="d", diagnostic="p", reason="r"),
            dict(name="c", file="M.lean", old="x", new="y", expect="refused", why="t", decl="d", diagnostic="p",
                 allowed=(h.Diagnostic("mutant", "d", "m", ""),)),
            dict(name="c", file="M.lean", old="x", new="y", expect="refused", why="t", decl="d", diagnostic="p",
                 allowed=(h.Diagnostic("sibling", "d", "m", "w"),)),
        ]
        for kw in bad:
            with self.assertRaises(ValueError, msg=kw):
                h.Control(**kw)
        with self.assertRaises(ValueError):
            h.Diagnostic("elsewhere", None, "m", "w")

    def test_decl_span(self):
        self.assertEqual(h.decl_span(TEXT, "claim_nonvacuous"), (4, 6))
        self.assertIsNone(h.decl_span(TEXT, "absent"))


if __name__ == "__main__":
    unittest.main()
