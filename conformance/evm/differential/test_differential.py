"""Refusing unit tests of the EVM differential's scripts (standard library only).

    python3 -m unittest conformance/evm/differential/test_differential.py

Each gate that must fail when it tested nothing has a test that it does: empty input, zero rows,
a missing result or verdict, a skipped-only run, a row below its minimum, a control that finds
no disagreement. The codec tests pin Keccak-256, the sender's address and the signatures.
"""

import json
import random
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import (  # noqa: E402
    SchemaError,
    dump_json,
    dump_jsonl,
    load_json,
    load_toml,
    parse,
)

import compare  # noqa: E402
import generate  # noqa: E402
import txcodec  # noqa: E402
from diff_schema import (  # noqa: E402
    Case,
    Config,
    PostAccount,
    Result,
    RuntimeCode,
    RuntimeSet,
    Summary,
    load_cases,
)

CONFIG = load_toml(Config, HERE / "differential.toml")
RUNTIMES = load_json(RuntimeSet, HERE / "runtimes.json")
# A small runtime: CALLVALUE JUMPI guard, one selector (0x26121ff0), STOP on match.
TINY = bytes.fromhex("346011575f3560e01c806326121ff014601357005b5f5ffd5b00")


def tiny_set(*codes: bytes) -> RuntimeSet:
    import hashlib
    return RuntimeSet("test", [RuntimeCode(hashlib.sha256(c).hexdigest(), len(c), c.hex())
                               for c in codes])


def small_config(**run) -> Config:
    return replace(CONFIG, run=replace(CONFIG.run, **run))


def ran(case: Case, side: str, **kw) -> Result:
    base = {"state_root": "0x" + "11" * 32, "logs_hash": "0x" + "22" * 32, "gas_used": 21100,
            "succeeded": True}
    base.update(kw)
    return Result(id=case.id, runtime=case.runtime, fork=case.fork, side=side, status="ran",
                  **base)


class Codec(unittest.TestCase):
    def test_keccak(self):
        self.assertEqual(txcodec.keccak256(b"").hex(),
                         "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
        self.assertEqual(txcodec.keccak256(b"abc").hex(),
                         "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45")
        # The rate boundary (135 and 136 bytes), checked against pycryptodome's Keccak.
        self.assertEqual(txcodec.keccak256(b"a" * 135).hex(),
                         "34367dc248bbd832f4e3e69dfaac2f92638bd0bbd18f2912ba4ef454919cf446")
        self.assertTrue(txcodec.keccak256(b"a" * 136).hex().startswith("a6c4d403279fe3e0"))

    def test_sender(self):
        self.assertEqual(txcodec.address_of(generate.PRIVATE_KEY), generate.SENDER)

    def test_signature_verifies_and_is_low_s(self):
        public = txcodec.point_mul(generate.PRIVATE_KEY)
        for data in (b"", b"\x01", bytes(100)):
            digest = txcodec.signing_hash(1, 0, 10, 50000, generate.CONTRACT, 0, data)
            r, s, _ = txcodec.sign(generate.PRIVATE_KEY, digest)
            self.assertTrue(txcodec.verify(public, digest, r, s))
            self.assertLessEqual(s, txcodec.N // 2)
            self.assertFalse(txcodec.verify(public, digest, r, (s + 1) % txcodec.N))

    def test_rlp(self):
        self.assertEqual(txcodec.rlp(0), b"\x80")
        self.assertEqual(txcodec.rlp(b"\x7f"), b"\x7f")
        self.assertEqual(txcodec.rlp([b"cat", b"dog"]), bytes.fromhex("c88363617483646f67"))
        self.assertEqual(txcodec.rlp(b"a" * 56)[:2], b"\xb8\x38")

    def test_intrinsic_gas(self):
        data = b"\x00\x01"
        self.assertEqual(txcodec.intrinsic_gas("Cancun", data), 21000 + 4 + 16)
        self.assertEqual(txcodec.intrinsic_gas("Osaka", data), 21000 + 10 * (1 + 4))
        self.assertRaises(ValueError, txcodec.intrinsic_gas, "Prague", data)


class Generate(unittest.TestCase):
    def test_selectors_read_code_not_push_data(self):
        # PUSH32 whose data holds 0x63 bytes, then PUSH4 0xaabbccdd, then a truncated PUSH4.
        code = bytes([0x7F]) + bytes([0x63] * 32) + bytes.fromhex("63aabbccdd") + b"\x63\x01"
        self.assertEqual(generate.selectors(code), [bytes.fromhex("aabbccdd")])
        # A selector with a leading zero byte, pushed by PUSH3 between DUP1 and EQ; a PUSH1
        # outside that pattern is not a selector.
        code = bytes.fromhex("80624f480314" + "6001" + "8060aa15")
        self.assertEqual(generate.selectors(code), [bytes.fromhex("004f4803")])

    def test_deterministic_and_covering(self):
        config = small_config()
        runtimes = tiny_set(TINY)
        first = generate.generate(runtimes, config)
        self.assertEqual(dump_jsonl(first), dump_jsonl(generate.generate(runtimes, config)))
        for fork in config.run.forks:
            labels = [c.label for c in first if c.fork == fork]
            self.assertGreaterEqual(len(labels), config.run.min_calls)
            for want in ("sel:26121ff0/w0", "sel:26121ff0/w5", "sel:26121ff0/a5", "sel:26121ff0/b:max",
                         "sel:26121ff0/value", "sel:26121ff0/lowgas+0", "empty",
                         "short3:selector", "empty/lowgas+0"):
                self.assertIn(want, labels)
        self.assertEqual({c.storage for c in first}, {"random", "empty", "high"})
        low = [c for c in first if c.label == "empty/lowgas+0"]
        # Each call runs on each of three storages, at each of two forks.
        self.assertEqual(sorted(c.gas for c in low), [21000] * 6)
        self.assertEqual(len({c.id for c in first}), len(first))

    def test_every_certified_runtime_gets_its_minimum(self):
        for r in RUNTIMES.runtimes:
            code = generate.check_runtime(r)
            calls = generate.calls_of(code, random.Random(0), CONFIG.run.target_calls)
            self.assertGreaterEqual(len(calls), CONFIG.run.min_calls, r.sha256)

    def test_refuses_empty_runtimes(self):
        with self.assertRaisesRegex(SchemaError, "no runtimes"):
            generate.generate(RuntimeSet("x", []), CONFIG)

    def test_refuses_a_digest_mismatch(self):
        bad = RuntimeSet("x", [RuntimeCode("00" * 32, len(TINY), TINY.hex())])
        with self.assertRaisesRegex(SchemaError, "digest"):
            generate.generate(bad, CONFIG)

    def test_refuses_no_fork_and_unknown_fork(self):
        for forks in ([], ["Prague"], ["Osaka", "Osaka"]):
            with self.assertRaisesRegex(SchemaError, "forks"):
                generate.generate(tiny_set(TINY), small_config(forks=forks))

    def test_refuses_a_minimum_of_zero(self):
        with self.assertRaisesRegex(SchemaError, "min_calls"):
            generate.generate(tiny_set(TINY), small_config(min_calls=0))

    def test_runtimes_file_is_typed(self):
        with self.assertRaisesRegex(SchemaError, "unknown keys"):
            parse(RuntimeSet, {"about": "", "runtimes": [], "extra": 1})
        with self.assertRaisesRegex(SchemaError, "missing key"):
            parse(RuntimeSet, {"about": "", "runtimes": [{"sha256": "", "bytes": 1}]})
        with self.assertRaisesRegex(SchemaError, "expected int"):
            parse(RuntimeSet, {"about": "", "runtimes": [{"sha256": "", "bytes": "1", "hex": ""}]})


class Compare(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.config = small_config(min_calls=3, target_calls=3)
        cls.runtimes = tiny_set(TINY)
        cls.cases = generate.generate(cls.runtimes, cls.config)
        cls.expected = compare.expected_rows(cls.runtimes, cls.config)

    def both(self, **model):
        return ([ran(c, "model", **model) for c in self.cases],
                [ran(c, "reference") for c in self.cases])

    def summary(self, model, reference, cases=None, expected=None):
        return compare.compare(self.cases if cases is None else cases, model, reference,
                               self.expected if expected is None else expected, 3)

    def test_agreement_passes(self):
        s = self.summary(*self.both())
        self.assertEqual(compare.check(s, self.expected, 3), [])
        self.assertEqual({r.verdict for r in s.rows}, {"pass"})
        self.assertEqual(len(s.rows), 2)

    def test_each_field_disagrees(self):
        for kw, field in (({"state_root": "0x" + "33" * 32}, "state_root"),
                          ({"logs_hash": "0x00"}, "logs_hash"), ({"gas_used": 1}, "gas_used"),
                          ({"succeeded": False}, "status")):
            s = self.summary(*self.both(**kw))
            self.assertEqual({r.verdict for r in s.rows}, {"fail"})
            self.assertEqual({tuple(d.fields) for d in s.disagreements}, {(field,)})

    def test_accounts_disagree(self):
        model, reference = self.both()
        model[0] = replace(model[0], accounts=[PostAccount("0x01", 0, "0x1", "0x", [])])
        s = self.summary(model, reference)
        self.assertEqual([d.fields for d in s.disagreements], [["accounts"]])

    def test_coverage_counts_instructions_not_push_data(self):
        model, reference = self.both()
        reference[0] = replace(reference[0], pcs=[0, 1, 3])
        s = self.summary(model, reference)
        (cov,) = s.coverage
        ins = compare.instructions(TINY)
        self.assertEqual(cov.instructions, len(ins))
        self.assertEqual(cov.executed, 3)
        self.assertNotIn("2:PUSH1", cov.unexecuted)
        self.assertIn("4:PUSH0", cov.unexecuted)
        self.assertIn("SSTORE", s.opcodes_unexecuted)
        self.assertNotIn("CALLVALUE", s.opcodes_unexecuted)

    def test_refuses_empty_input(self):
        s = self.summary([], [], cases=[])
        problems = compare.check(s, self.expected, 3)
        self.assertTrue(any("no cases" in p for p in problems))
        self.assertTrue(all(r.verdict == "fail" for r in s.rows))

    def test_refuses_zero_rows(self):
        s = self.summary(*self.both(), expected=[])
        problems = compare.check(s, [], 3)
        self.assertTrue(any("no rows" in p for p in problems), problems)
        self.assertTrue(any("the summary has no rows" in p for p in problems), problems)

    def test_refuses_a_missing_result(self):
        model, reference = self.both()
        s = self.summary(model[1:], reference)
        problems = compare.check(s, self.expected, 3)
        self.assertTrue(any("has no model result" in p for p in problems), problems)

    def test_refuses_a_repeated_or_foreign_result(self):
        model, reference = self.both()
        s = self.summary(model + model[:1], reference)
        self.assertTrue(any("given twice" in p for p in s.problems))
        s = self.summary(model, reference + [replace(reference[0], id="nothing")])
        self.assertTrue(any("of no case" in p for p in s.problems))
        s = self.summary(reference, reference)
        self.assertTrue(any("of side 'reference'" in p for p in s.problems))

    def test_refuses_a_skipped_only_run(self):
        model, reference = self.both()
        model = [replace(m, status="skipped", reason="x") for m in model]
        s = self.summary(model, reference)
        problems = compare.check(s, self.expected, 3)
        self.assertTrue(any("every call was skipped" in p for p in problems), problems)

    def test_a_skip_or_rejection_fails_its_row(self):
        model, reference = self.both()
        model[0] = replace(model[0], status="skipped", reason="x")
        s = self.summary(model, reference)
        self.assertIn("fail", {r.verdict for r in s.rows})
        model, reference = self.both()
        model[0] = replace(model[0], status="rejected", reason="x")
        reference[0] = replace(reference[0], status="rejected", reason="y")
        s = self.summary(model, reference)
        self.assertEqual(sum(r.rejected for r in s.rows), 1)
        self.assertIn("fail", {r.verdict for r in s.rows})

    def test_a_row_below_its_minimum_fails(self):
        s = compare.compare(self.cases, *self.both(), self.expected, 10**6)
        self.assertEqual({r.verdict for r in s.rows}, {"fail"})

    def test_check_refuses_a_missing_verdict(self):
        s = self.summary(*self.both())
        blank = replace(s, rows=[replace(s.rows[0], verdict="")] + s.rows[1:])
        self.assertTrue(any("has no verdict" in p for p in compare.check(blank, self.expected, 3)))
        gone = replace(s, rows=s.rows[1:])
        self.assertTrue(any("has 0 verdicts" in p for p in compare.check(gone, self.expected, 3)))
        twice = replace(s, rows=s.rows + s.rows[:1])
        self.assertTrue(any("has 2 verdicts" in p for p in compare.check(twice, self.expected, 3)))

    def test_check_refuses_a_pass_that_did_not_pass(self):
        s = self.summary(*self.both(gas_used=1))
        forged = replace(s, rows=[replace(r, verdict="pass") for r in s.rows])
        self.assertTrue(any("passes with" in p for p in compare.check(forged, self.expected, 3)))
        lowered = replace(s, rows=[replace(r, minimum=1) for r in s.rows])
        self.assertTrue(any("minimum 1" in p for p in compare.check(lowered, self.expected, 3)))

    def test_control_bites_only_on_field_disagreements(self):
        model, reference = self.both()
        model[0] = replace(model[0], gas_used=1)
        s = self.summary(model, reference)
        self.assertEqual(compare.control_problems(s, self.expected, 3), [])
        none = self.summary(*self.both())
        self.assertTrue(any("no disagreement" in p
                            for p in compare.control_problems(none, self.expected, 3)))
        everything = self.summary(*self.both(gas_used=1))
        self.assertTrue(any("agreed on no call" in p
                            for p in compare.control_problems(everything, self.expected, 3)))
        model, reference = self.both()
        model[0] = replace(model[0], status="rejected", reason="x")
        model[1] = replace(model[1], gas_used=1)
        s = self.summary(model, reference)
        self.assertTrue(any("rejected" in p for p in compare.control_problems(s, self.expected, 3)))

    def test_cli_exit_codes(self):
        model, reference = self.both()
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            (t / "cases.jsonl").write_text(dump_jsonl(self.cases))
            (t / "empty.jsonl").write_text("")
            (t / "model.jsonl").write_text(dump_jsonl(model))
            (t / "reference.jsonl").write_text(dump_jsonl(reference))
            (t / "runtimes.json").write_text(json.dumps(
                {"about": "t", "runtimes": [vars(r) for r in self.runtimes.runtimes]}))
            (t / "config.toml").write_text((HERE / "differential.toml").read_text()
                                           .replace("min_calls = 30", "min_calls = 3"))
            flags = ["--runtimes", str(t / "runtimes.json"), "--config", str(t / "config.toml")]

            def cli(*args):
                return subprocess.run([sys.executable, "-I", str(HERE / "compare.py"), *args,
                                       *flags], capture_output=True, text=True, check=False).returncode

            ok = [str(t / n) for n in ("cases.jsonl", "model.jsonl", "reference.jsonl")]
            self.assertEqual(cli(*ok, str(t / "s.json")), 0)
            self.assertEqual(cli("--check", str(t / "s.json")), 0)
            self.assertEqual(cli(*ok, str(t / "s2.json"), "--control"), 1)
            self.assertEqual(cli(str(t / "empty.jsonl"), *ok[1:], str(t / "s3.json")), 1)
            self.assertEqual(cli(ok[0], str(t / "empty.jsonl"), ok[2], str(t / "s4.json")), 1)
            s = load_json(Summary, t / "s.json")
            (t / "blank.json").write_text(dump_json(replace(
                s, rows=[replace(s.rows[0], verdict="")] + s.rows[1:])))
            self.assertEqual(cli("--check", str(t / "blank.json")), 1)
            (t / "norows.json").write_text(dump_json(replace(s, rows=[])))
            self.assertEqual(cli("--check", str(t / "norows.json")), 1)
            (t / "extra.json").write_text(json.dumps({**json.loads(dump_json(s)), "x": 1}))
            self.assertNotEqual(cli("--check", str(t / "extra.json")), 0)

    def test_runners_refuse_an_empty_cases_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            empty = Path(tmp) / "empty.jsonl"
            empty.write_text("\n")
            with self.assertRaisesRegex(SchemaError, "holds no case"):
                load_cases(empty)
            # The model's runner reads its cases before it loads EthLib.
            run = subprocess.run([sys.executable, "-I", str(HERE / "run_model.py"), str(empty),
                                  str(Path(tmp) / "out.jsonl")], capture_output=True, text=True,
                                 check=False)
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("holds no case", run.stderr)
            self.assertFalse((Path(tmp) / "out.jsonl").exists())


if __name__ == "__main__":
    unittest.main()
