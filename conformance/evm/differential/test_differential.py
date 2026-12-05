"""Refusing unit tests of the EVM differential's scripts (standard library only).

    python3 -m unittest conformance/evm/differential/test_differential.py

Each gate that must fail when it tested nothing has a test that it does: empty input, zero rows,
a missing result or verdict, a skipped-only run, a row below its minimum, a control that finds
no disagreement. The codec tests pin Keccak-256, the sender's address and the signatures.
"""

import hashlib
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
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
import inventory  # noqa: E402
import mem_gate  # noqa: E402
import txcodec  # noqa: E402
from diff_schema import (  # noqa: E402
    Case,
    Config,
    Observation,
    PostAccount,
    Result,
    RuntimeCode,
    RuntimeSet,
    StepRecord,
    Summary,
    load_cases,
)

CONFIG = load_toml(Config, HERE / "differential.toml")
RUNTIMES = load_json(RuntimeSet, HERE / "runtimes.json")
# A small runtime: CALLVALUE JUMPI guard, one selector (0x26121ff0), STOP on match.
TINY = bytes.fromhex("346011575f3560e01c806326121ff014601357005b5f5ffd5b00")


def tiny_set(*codes: bytes) -> RuntimeSet:
    import hashlib
    return RuntimeSet("test", [RuntimeCode(hashlib.sha256(c).hexdigest(), len(c), c.hex(),
                                           ["Certified/t/bytecode.hex"]) for c in codes])


def small_config(**run) -> Config:
    return replace(CONFIG, run=replace(CONFIG.run, **run))


ACCOUNTS = [PostAccount("0x" + "aa" * 20, 1, "0x1", "0x", [])]


def seen(**kw) -> Observation:
    base = {"state_root": "0x" + "11" * 32, "logs_hash": "0x" + "22" * 32, "gas_used": 21100,
            "succeeded": True, "accounts": ACCOUNTS}
    base.update(kw)
    return Observation(**base)


def ran(case: Case, side: str, **kw) -> Result:
    return Result(id=case.id, runtime=case.runtime, fork=case.fork, side=side, status="ran",
                  reason="", observation=seen(**kw), pcs=[])


def not_run(r: Result, status: str = "skipped") -> Result:
    return replace(r, status=status, reason="x", observation=None, pcs=[])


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
            for want in ("sel:26121ff0/w0", "sel:26121ff0/w5", "sel:26121ff0/a5", "sel:26121ff0/s3",
                         "sel:26121ff0/dyn5", "sel:26121ff0/b:max",
                         "sel:26121ff0/value", "sel:26121ff0/lowgas+0", "empty",
                         "short3:selector", "empty/lowgas+0"):
                self.assertIn(want, labels)
        self.assertEqual({c.storage for c in first}, {"random", "empty", "high", "owned"})
        low = [c for c in first if c.label == "empty/lowgas+0"]
        # Each call runs on each of four storages, at each of two forks.
        self.assertEqual(sorted(c.gas for c in low), [21000] * 8)
        self.assertEqual(len({c.id for c in first}), len(first))

    def test_every_runtime_gets_its_minimum(self):
        for r in RUNTIMES.runtimes:
            code = generate.check_runtime(r)
            calls = generate.calls_of(code, random.Random(0), CONFIG.run.target_calls)
            self.assertGreaterEqual(len(calls), CONFIG.run.min_calls, r.sha256)

    def test_refuses_empty_runtimes(self):
        with self.assertRaisesRegex(SchemaError, "no runtimes"):
            generate.generate(RuntimeSet("x", []), CONFIG)

    def test_refuses_a_digest_mismatch(self):
        bad = RuntimeSet("x", [RuntimeCode("00" * 32, len(TINY), TINY.hex(), ["Certified/t/bytecode.hex"])])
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
                          ({"logs_hash": "0x" + "00" * 32}, "logs_hash"), ({"gas_used": 1}, "gas_used"),
                          ({"succeeded": False}, "status")):
            s = self.summary(*self.both(**kw))
            self.assertEqual({r.verdict for r in s.rows}, {"fail"})
            self.assertEqual({tuple(d.fields) for d in s.disagreements}, {(field,)})

    def test_accounts_disagree(self):
        model, reference = self.both()
        model[0] = replace(model[0], observation=seen(
            accounts=[PostAccount("0x01", 0, "0x1", "0x", [])]))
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
        model = [not_run(m) for m in model]
        s = self.summary(model, reference)
        problems = compare.check(s, self.expected, 3)
        self.assertTrue(any("every call was skipped" in p for p in problems), problems)

    def test_a_skip_or_rejection_fails_its_row(self):
        model, reference = self.both()
        model[0] = not_run(model[0])
        s = self.summary(model, reference)
        self.assertIn("fail", {r.verdict for r in s.rows})
        model, reference = self.both()
        model[0] = not_run(model[0], "rejected")
        reference[0] = not_run(reference[0], "rejected")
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
        model[0] = replace(model[0], observation=seen(gas_used=1))
        s = self.summary(model, reference)
        self.assertEqual(compare.control_problems(s, self.expected, 3), [])
        none = self.summary(*self.both())
        self.assertTrue(any("no disagreement" in p
                            for p in compare.control_problems(none, self.expected, 3)))
        everything = self.summary(*self.both(gas_used=1))
        self.assertTrue(any("agreed on no call" in p
                            for p in compare.control_problems(everything, self.expected, 3)))
        model, reference = self.both()
        model[0] = not_run(model[0], "rejected")
        model[1] = replace(model[1], observation=seen(gas_used=1))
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



VALID = object()


def result_json(status: str = "ran", reason: str = "", observation=VALID, **fields) -> dict:
    """A result document as a runner writes it: with a valid observation when it ran and none
    when it did not, unless one is given."""
    if observation is VALID:
        observation = json.loads(dump_json(seen())) if status == "ran" else None
    return {"id": "c", "runtime": "r", "fork": "Osaka", "side": "model", "status": status,
            "reason": reason, "observation": observation, "pcs": [], **fields}


class Observations(unittest.TestCase):
    FIELDS = ("state_root", "logs_hash", "gas_used", "succeeded", "accounts")
    WRONG = (("state_root", 1), ("logs_hash", ["0x"]), ("gas_used", "21000"), ("succeeded", 1),
             ("accounts", {}))

    def observation(self) -> dict:
        return json.loads(dump_json(seen()))

    def test_a_valid_result_decodes(self):
        r = parse(Result, result_json())
        self.assertTrue(r.ran)
        self.assertEqual(r.observation, seen())

    def test_each_field_missing_is_refused(self):
        for name in self.FIELDS:
            o = self.observation()
            del o[name]
            with self.assertRaisesRegex(SchemaError, f"missing key '{name}'"):
                parse(Result, result_json(observation=o))

    def test_each_field_null_is_refused(self):
        for name in self.FIELDS:
            o = self.observation()
            o[name] = None
            with self.assertRaisesRegex(SchemaError, "expected"):
                parse(Result, result_json(observation=o))

    def test_each_field_of_the_wrong_type_is_refused(self):
        for name, value in self.WRONG:
            o = self.observation()
            o[name] = value
            with self.assertRaises(SchemaError, msg=name):
                parse(Result, result_json(observation=o))

    def test_blank_observations_are_refused(self):
        for name, value in (("state_root", ""), ("state_root", "0x"), ("logs_hash", ""),
                            ("gas_used", 0), ("accounts", [])):
            o = self.observation()
            o[name] = value
            with self.assertRaises(SchemaError, msg=f"{name}={value!r}"):
                parse(Result, result_json(observation=o))

    def test_a_result_that_ran_needs_its_observation(self):
        with self.assertRaisesRegex(SchemaError, "carries no observation"):
            parse(Result, result_json(observation=None))
        doc = result_json()
        del doc["observation"]
        with self.assertRaisesRegex(SchemaError, "missing key 'observation'"):
            parse(Result, doc)
        with self.assertRaisesRegex(SchemaError, "carries a reason"):
            parse(Result, result_json(reason="why"))

    def test_the_old_flat_fields_are_refused(self):
        doc = result_json()
        doc.update(state_root="0x" + "11" * 32, gas_used=21100)
        with self.assertRaisesRegex(SchemaError, "unknown keys"):
            parse(Result, doc)

    def test_a_result_that_did_not_run_carries_no_observation(self):
        for status in ("skipped", "rejected"):
            with self.assertRaisesRegex(SchemaError, "carries an observation"):
                parse(Result, result_json(status, "why", observation=self.observation()))
            with self.assertRaisesRegex(SchemaError, "carries no reason"):
                parse(Result, result_json(status, " "))
            with self.assertRaisesRegex(SchemaError, "executed instructions"):
                parse(Result, result_json(status, "why", pcs=[0]))
            self.assertFalse(parse(Result, result_json(status, "why")).ran)
        with self.assertRaisesRegex(SchemaError, "status"):
            parse(Result, result_json("agreed", "why"))

    def test_a_pair_that_did_not_run_never_agrees(self):
        cfg = small_config(min_calls=3, target_calls=3)
        runtimes = tiny_set(TINY)
        cases = generate.generate(runtimes, cfg)
        expected = compare.expected_rows(runtimes, cfg)
        for status in ("skipped", "rejected"):
            model = [not_run(ran(c, "model"), status) for c in cases]
            reference = [not_run(ran(c, "reference"), status) for c in cases]
            s = compare.compare(cases, model, reference, expected, 3)
            self.assertEqual(sum(r.agreed for r in s.rows), 0, status)
            self.assertEqual({r.verdict for r in s.rows}, {"fail"}, status)
            with self.assertRaises(ValueError):
                compare.differences(model[0], reference[0])
        # One side ran, the other did not: a disagreement, never an agreement.
        model = [ran(c, "model") for c in cases]
        reference = [not_run(ran(c, "reference"), "rejected") for c in cases]
        s = compare.compare(cases, model, reference, expected, 3)
        self.assertEqual(sum(r.agreed for r in s.rows), 0)
        self.assertEqual({tuple(d.fields) for d in s.disagreements}, {("rejected",)})
        with self.assertRaises(ValueError):
            compare.differences(model[0], reference[0])


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inv = inventory.inventory(REPO)
        cls.manifest = RUNTIMES

    def test_the_manifest_is_bound_to_the_repository(self):
        self.assertGreater(len(self.inv), 0)
        self.assertEqual(inventory.problems(self.inv, self.manifest), [])
        for r in self.manifest.runtimes:
            self.assertTrue(r.sources, r.sha256)

    def test_dropping_any_inventory_runtime_is_refused(self):
        self.assertEqual(inventory.control(self.inv, self.manifest), [])

    def test_the_cli_refuses_a_manifest_without_one_runtime(self):
        digest = next(iter(self.inv))
        dropped = replace(self.manifest,
                          runtimes=[r for r in self.manifest.runtimes if r.sha256 != digest])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "runtimes.json"
            path.write_text(dump_json(dropped))
            run = subprocess.run([sys.executable, "-I", str(HERE / "inventory.py"), str(REPO),
                                  str(path)], capture_output=True, text=True, check=False)
            self.assertEqual(run.returncode, 1)
            self.assertIn("missing from the manifest", run.stderr)
            ok = subprocess.run([sys.executable, "-I", str(HERE / "inventory.py"), str(REPO),
                                 str(HERE / "runtimes.json")], capture_output=True, text=True,
                                check=False)
            self.assertEqual(ok.returncode, 0, ok.stderr)

    def test_entries_without_a_true_source_are_refused(self):
        first = self.manifest.runtimes[0]
        for sources, message in (([], "no source"), (first.sources * 2, "sorted and distinct"),
                                 (["/etc/x"], "not a repository path"), (["Certified/nowhere.lean"],
                                                           "the repository binds it in")):
            bad = replace(self.manifest, runtimes=[replace(first, sources=sources)]
                          + self.manifest.runtimes[1:])
            self.assertTrue(any(message in p for p in inventory.problems(self.inv, bad)), sources)
        twice = replace(self.manifest, runtimes=self.manifest.runtimes + [first])
        self.assertTrue(any("twice" in p for p in inventory.problems(self.inv, twice)))

    def test_a_corpus_source_is_refused(self):
        first = self.manifest.runtimes[0]
        for sources in (sorted(first.sources + [inventory.CORPUS]), [inventory.CORPUS]):
            bad = replace(self.manifest, runtimes=[replace(first, sources=sources)]
                          + self.manifest.runtimes[1:])
            self.assertTrue(any("'corpus' is not a repository file" in p
                                for p in inventory.problems(self.inv, bad)), sources)

    def test_an_entry_no_repository_file_binds_is_refused(self):
        # A runtime known only from outside the repository, whatever its sources say.
        code = bytes.fromhex("5f5f5f5ff3")
        self.assertNotIn(hashlib.sha256(code).hexdigest(), self.inv)
        for sources in (["corpus"], ["README.md"], ["Certified/bank/Final.lean"]):
            entry = RuntimeCode(hashlib.sha256(code).hexdigest(), len(code), code.hex(), sources)
            bad = replace(self.manifest, runtimes=self.manifest.runtimes + [entry])
            self.assertTrue(any("no repository file binds it" in p
                                for p in inventory.problems(self.inv, bad)), sources)
        # The checked-in manifest has no such entry, and no corpus source.
        for r in self.manifest.runtimes:
            self.assertIn(r.sha256, self.inv)
            self.assertNotIn(inventory.CORPUS, r.sources)

    def test_literals_are_read_or_refused(self):
        self.assertEqual(inventory.literals("x", 'def runtimeHex : String :=\n  "34f3"'),
                         [bytes.fromhex("34f3")])
        self.assertEqual(inventory.literals("x", "def runtimeBytes : List Nat := [0x34, 243]"),
                         [bytes([0x34, 0xF3])])
        self.assertEqual(inventory.literals(
            "x", "def runtimeNat : Nat := 0x01\ndef runtimeSize : Nat := 3"), [b"\0\0\1"])
        self.assertEqual(inventory.literals(
            "x", "def runtime : ByteArray := NatCode.ofNat 255 2"), [b"\0\xff"])
        # A reference to another definition binds no literal of its own.
        self.assertEqual(inventory.literals("x", "def runtimeBytes : List Nat := A.bytecode"), [])
        # So does a syntax quotation that splices its items in.
        for quote in ("`(command| def runtimeBytes : List Nat := [$lits,*]))",
                      "def bytecode : List Nat := [$a, $bs,*]"):
            self.assertEqual(inventory.literals("x", quote), [], msg=quote)
        for bad in ("def runtimeBytes : List Nat := [$lits, 0x60]",
                    "def runtimeBytes : List Nat := [$lits,*, x]",
                    "def runtimeBytes : List Nat := [$]",
                    "def runtimeBytes : List Nat := [lits,*]",
                    'def runtimeHex : String := "abc"', 'def runtimeHex : String := "zz"',
                    "def runtimeBytes : List Nat := [0x100]",
                    "def runtimeBytes : List Nat := [0x34, x]"):
            with self.assertRaises(SchemaError, msg=bad):
                inventory.literals("x", bad)

    def test_a_tree_without_git_is_walked_and_tests_are_left_out(self):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            (t / "Certified/a").mkdir(parents=True)
            (t / "tests").mkdir()
            (t / "Certify/Tests").mkdir(parents=True)
            (t / ".hidden").mkdir()
            (t / "Certified/a/bytecode.hex").write_text("34f3\n")
            (t / "Certified/a/Final.lean").write_text('def runtimeHex : String := "34f3"\n')
            (t / "tests/T.lean").write_text('def runtimeHex : String := "5f5f"\n')
            (t / "Certify/Tests/T.lean").write_text("def runtimeBytes : List Nat := [256]\n")
            (t / ".hidden/H.lean").write_text('def runtimeHex : String := "6000"\n')
            inv = inventory.inventory(t)
            self.assertEqual([paths for _, paths in inv.values()],
                             [["Certified/a/Final.lean", "Certified/a/bytecode.hex"]])


class Memory(unittest.TestCase):
    """mem_step.py refuses to start without a finite cap and no swap, and fails on an OOM kill or
    a failed command; mem_gate.py fails on a missing, unbounded or oversized record."""

    MEMINFO = "MemTotal:       16000000 kB\nSwapTotal:             0 kB\n"

    def tree(self, tmp: Path, *, cap="6442450944", swap_max="0", meminfo=None,
             events="oom 0\noom_kill 0\n", peak="1000", drop=(), high="5368709120"):
        cg = tmp / "cg/steps/x.scope"
        cg.mkdir(parents=True)
        (tmp / "proc/self").mkdir(parents=True)
        (tmp / "proc/self/cgroup").write_text("0::/steps/x.scope\n")
        (tmp / "proc/meminfo").write_text(self.MEMINFO if meminfo is None else meminfo)
        for name, value in (("memory.max", cap), ("memory.high", high),
                            ("memory.swap.max", swap_max),
                            ("memory.events", events), ("memory.peak", peak)):
            if name not in drop:
                (cg / name).write_text(value + "\n")
        return {**os.environ, "DIFF_CGROUP_ROOT": str(tmp / "cg"),
                "DIFF_PROC_ROOT": str(tmp / "proc")}

    def step(self, tmp: Path, env, code: str = "open(MARK, 'w').close()"):
        mark = tmp / "ran"
        out = tmp / "rec/s.json"
        run = subprocess.run([sys.executable, "-I", str(HERE / "mem_step.py"), "--step", "s",
                              "--record", str(out), "--", sys.executable, "-c",
                              f"MARK = {str(mark)!r}\n{code}"], env=env, capture_output=True,
                             text=True, check=False)
        return run.returncode, load_json(StepRecord, out), mark.exists()

    def test_a_capped_step_without_swap_runs_and_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            code, rec, ran = self.step(Path(tmp), self.tree(Path(tmp)))
            self.assertEqual((code, rec.problems, ran), (0, [], True))
            self.assertEqual((rec.memory_max, rec.memory_peak, rec.oom_kill), ("6442450944",
                                                                               "1000", "0"))
            self.assertEqual(mem_gate.gate({"s": rec}, ["s"], []), [])

    def refused(self, problem: str, **tree):
        with tempfile.TemporaryDirectory() as tmp:
            code, rec, ran = self.step(Path(tmp), self.tree(Path(tmp), **tree))
            self.assertNotEqual(code, 0)
            self.assertFalse(ran, "the command ran though the step was refused")
            self.assertFalse(rec.started)
            self.assertTrue(any(problem in p for p in rec.problems), rec.problems)
            self.assertTrue(mem_gate.check(rec))

    def test_an_unbounded_cap_is_refused(self):
        self.refused("not a finite cap", cap="max")

    def test_an_unbounded_or_unreadable_high_is_refused(self):
        self.refused("memory.high is 'max'", high="max")
        self.refused("memory.high is 'unreadable'", drop=("memory.high",))

    def test_a_high_not_below_the_cap_is_refused(self):
        self.refused("not a finite value below memory.max", high="6442450944")
        self.refused("not a finite value below memory.max", high="7000000000")
        self.refused("not a finite value below memory.max", high="0")

    def test_an_unreadable_cap_is_refused(self):
        self.refused("not a finite cap", drop=("memory.max",))

    def test_a_nonzero_swap_max_is_refused(self):
        self.refused("memory.swap.max is 'max'", swap_max="max")
        self.refused("memory.swap.max is '1048576'", swap_max="1048576")

    def test_unreadable_swap_max_is_refused(self):
        self.refused("memory.swap.max is 'unreadable'", drop=("memory.swap.max",))

    def test_a_nonzero_swap_total_is_refused(self):
        self.refused("SwapTotal is '8388604'",
                     meminfo="MemTotal: 16000000 kB\nSwapTotal: 8388604 kB\n")
        self.refused("SwapTotal is 'unreadable'", meminfo="MemTotal: 16000000 kB\n")

    def test_an_oom_kill_fails_the_step(self):
        with tempfile.TemporaryDirectory() as tmp:
            code, rec, ran = self.step(Path(tmp), self.tree(Path(tmp),
                                                            events="oom 2\noom_kill 1\n"))
            self.assertTrue(ran)
            self.assertNotEqual(code, 0)
            self.assertTrue(any("oom_kill is 1" in p for p in rec.problems))
            self.assertTrue(any("oom_kill '1'" in p for p in mem_gate.check(rec)))

    def test_an_oom_without_a_kill_fails_the_step_and_the_gate(self):
        # The record the gate missed: the cap was hit (oom 1) but nothing was killed (oom_kill 0).
        with tempfile.TemporaryDirectory() as tmp:
            code, rec, ran = self.step(Path(tmp), self.tree(Path(tmp),
                                                            events="oom 1\noom_kill 0\n"))
            self.assertTrue(ran)
            self.assertNotEqual(code, 0)
            self.assertTrue(any("oom is 1" in p for p in rec.problems))
        self.assertTrue(any("oom '1'" in p for p in mem_gate.check(self.good(oom="1"))))
        self.assertTrue(mem_gate.gate({"s": self.good(oom="1")}, ["s"], []))
        self.assertTrue(any("oom 'unreadable'" in p
                            for p in mem_gate.check(self.good(oom="unreadable"))))

    def test_unreadable_events_fail_the_step(self):
        with tempfile.TemporaryDirectory() as tmp:
            code, rec, _ = self.step(Path(tmp), self.tree(Path(tmp), drop=("memory.events",)))
            self.assertNotEqual(code, 0)
            self.assertTrue(any("oom_kill is 'unreadable'" in p for p in rec.problems))

    def test_a_failed_command_fails_the_step(self):
        with tempfile.TemporaryDirectory() as tmp:
            code, rec, _ = self.step(Path(tmp), self.tree(Path(tmp)), "raise SystemExit(3)")
            self.assertEqual(code, 3)
            self.assertEqual(rec.exit_code, 3)
            self.assertTrue(any("exited 3" in p for p in mem_gate.check(rec)))

    def good(self, **kw) -> StepRecord:
        base = {"step": "s", "command": ["true"], "cgroup": "/x", "memory_max": "6442450944",
                "memory_high": "5368709120",
                "memory_swap_max": "0", "swap_total_kb": "0", "mem_total_kb": "8000000",
                "started": True, "exit_code": 0, "memory_peak": "1000", "oom": "0",
                "oom_kill": "0", "problems": [], "began": "t", "ended": "t"}
        base.update(kw)
        return StepRecord(**base)

    def test_the_gate_refuses_a_missing_expected_record(self):
        problems = mem_gate.gate({"s": self.good()}, ["s", "differential"], [])
        self.assertEqual(problems, ["differential: no record"])

    def test_the_gate_refuses_an_empty_set(self):
        self.assertIn("no records: the gate checked nothing", mem_gate.gate({}, ["s"], []))
        with tempfile.TemporaryDirectory() as tmp:
            run = subprocess.run([sys.executable, "-I", str(HERE / "mem_gate.py"), tmp,
                                  "--expect", "s"], capture_output=True, text=True, check=False)
            self.assertEqual(run.returncode, 1)
            self.assertEqual(mem_gate.gate({"s": self.good()}, [], []), ["no expected steps"])

    def test_the_workflow_caps_fit_the_runner(self):
        # Every cap the workflow gives a step is finite and under the hosted runner's MemTotal
        # (8122092 kB, recorded by runner_memory.py), and the EthLib build has its own cap.
        text = (HERE.parent.parent.parent / ".github/workflows/evm-differential.yml").read_text()
        caps = dict(re.findall(r"^ +([A-Z_]*MEMORY_CAP): (\d+)G$", text, re.MULTILINE))
        self.assertEqual(sorted(caps), ["BUILD_MEMORY_CAP", "MEMORY_CAP"])
        for name, gib in caps.items():
            self.assertLess(int(gib) * 2**30, 8122092 * 1024, name)
        self.assertIn('scoped.sh build-ethlib "$BUILD_MEMORY_CAP" "$BUILD_MEMORY_HIGH"', text)
        used = set(re.findall(r'scoped\.sh \S+ "\$([A-Z_]+)"', text))
        self.assertTrue(used and used <= set(caps), used)
        # Each step's MemoryHigh is set 1G under its cap, so its peak keeps headroom.
        highs = dict(re.findall(r"^ +([A-Z_]*MEMORY_HIGH): (\d+)G$", text, re.MULTILINE))
        self.assertEqual(highs, {"MEMORY_HIGH": str(int(caps["MEMORY_CAP"]) - 1),
                                 "BUILD_MEMORY_HIGH": str(int(caps["BUILD_MEMORY_CAP"]) - 1)})
        pairs = re.findall(r'scoped\.sh \S+ "\$([A-Z_]+)" "\$([A-Z_]+)"', text)
        self.assertEqual(len(pairs), 5)
        for cap, high in pairs:
            self.assertEqual(high, cap.replace("CAP", "HIGH"))

    def test_the_gate_refuses_a_peak_above_the_cap(self):
        self.assertTrue(any("above its cap" in p
                            for p in mem_gate.check(self.good(memory_peak="6442450945"))))

    def test_the_gate_refuses_unbounded_or_oversized_caps_and_swap(self):
        for kw, message in (({"memory_max": "max"}, "not finite"),
                            ({"memory_max": "9000000000"}, "above MemTotal"),
                            ({"memory_high": "max"}, "memory.high"),
                            ({"memory_high": "6442450944"}, "memory.high"),
                            ({"memory_swap_max": "max"}, "memory.swap.max"),
                            ({"swap_total_kb": "4"}, "SwapTotal"),
                            ({"oom_kill": "unreadable"}, "oom_kill"),
                            ({"started": False}, "never started")):
            self.assertTrue(any(message in p for p in mem_gate.check(self.good(**kw))), kw)

    def test_the_gate_refuses_a_record_that_does_not_decode(self):
        with tempfile.TemporaryDirectory() as tmp:
            good = json.loads(dump_json(self.good()))
            (Path(tmp) / "s.json").write_text(json.dumps(good))
            del good["oom_kill"]
            (Path(tmp) / "t.json").write_text(json.dumps({**good, "step": "t"}))
            records, bad = mem_gate.load(Path(tmp))
            self.assertEqual(list(records), ["s"])
            self.assertTrue(mem_gate.gate(records, ["s"], bad))


if __name__ == "__main__":
    unittest.main()
