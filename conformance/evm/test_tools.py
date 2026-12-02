"""Refusing controls for the conformance scripts: each refusal they make is shown to bite.

    python3 -m unittest conformance/evm/test_tools.py

Needs only Python 3.11 and git; the refusals that need EthLib's bindings are in
check_refusals.sh, which CI runs after the build.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
REV = "2cd5d14a6a2f6fd22ef6b68423e45cfa3a21001a"
sys.path.insert(0, str(HERE))
from conformance_schema import (  # noqa: E402
    CaseRow,
    Count,
    Failure,
    LakeManifest,
    OpcodeTable,
    Pins,
    SchemaError,
    Summary,
    dump_json,
    load_json,
    load_jsonl,
    load_toml,
    parse,
)


def run(script, *args, cwd=None):
    return subprocess.run([sys.executable, "-I", str(HERE / script), *map(str, args)],
                          capture_output=True, text=True, cwd=cwd, check=False)


def git(cwd, *args):
    env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t",
           "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t"}
    return subprocess.run(["git", "-C", str(cwd), *args], capture_output=True, text=True,
                          check=True, env=env).stdout.strip()


class Tmp(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)


class CheckPins(Tmp):
    """check_pins.py refuses every pin that differs."""

    def repo(self, rev=REV, lake_rev=REV, toolchain=None, ethlib=True):
        r = self.tmp / "repo"
        (r / "conformance/evm").mkdir(parents=True)
        shutil.copy(HERE / "pins.toml", r / "conformance/evm/pins.toml")
        pkgs = [{"name": "EthLib", "rev": rev}] if ethlib else []
        (r / "lake-manifest.json").write_text(json.dumps({"packages": pkgs}))
        (r / "lakefile.lean").write_text(
            f'require EthLib from git\n  "https://github.com/ethereum/EthLib.git" @ "{lake_rev}"\n')
        (r / "lean-toolchain").write_text(toolchain or (REPO / "lean-toolchain").read_text())
        return r

    def ethlib(self, toolchain=None, archive=None):
        e = self.tmp / "ethlib"
        (e / "tests").mkdir(parents=True)
        git(e, "init", "-q")
        (e / "lean-toolchain").write_text(toolchain or (REPO / "lean-toolchain").read_text())
        pins = load_toml(Pins, HERE / "pins.toml").fixtures
        a = {"url": pins.url, "size": pins.size, "sha256": pins.sha256, **(archive or {})}
        name = pins.archive
        (e / "tests/sources.toml").write_text(
            f'[archives."{name}"]\nurl = "{a["url"]}"\nsize = {a["size"]}\nsha256 = "{a["sha256"]}"\n')
        git(e, "add", "-A")
        git(e, "commit", "-q", "-m", "x")
        return e, git(e, "rev-parse", "HEAD")

    def test_accepts_matching_pins(self):
        e, head = self.ethlib()
        r = run("check_pins.py", self.repo(rev=head, lake_rev=head), e)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout.strip(), head)

    def test_this_repository(self):
        r = run("check_pins.py", REPO)
        self.assertEqual(r.returncode, 0, r.stderr)

    def refuses(self, needle, *args):
        r = run("check_pins.py", *args)
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn(needle, r.stderr)

    def test_refuses_no_ethlib(self):
        self.refuses("has no package EthLib", self.repo(ethlib=False))

    def test_refuses_a_branch(self):
        self.refuses("is not a commit", self.repo(rev="main", lake_rev="main"))

    def test_refuses_lakefile_and_manifest_apart(self):
        self.refuses("lakefile.lean pins EthLib at", self.repo(lake_rev="1" * 40))

    def test_refuses_another_toolchain(self):
        self.refuses("lean-toolchain is", self.repo(toolchain="leanprover/lean4:v4.0.0\n"))

    def test_refuses_checkout_elsewhere(self):
        e, _ = self.ethlib()
        self.refuses("the EthLib checkout is at", self.repo(), e)

    def test_refuses_patched_checkout(self):
        e, head = self.ethlib()
        (e / "lean-toolchain").write_text("changed\n")
        self.refuses("has changes", self.repo(rev=head, lake_rev=head), e)

    def test_refuses_ethlib_toolchain(self):
        e, head = self.ethlib(toolchain="leanprover/lean4:v4.0.0\n")
        self.refuses("EthLib builds with", self.repo(rev=head, lake_rev=head), e)

    def test_refuses_other_fixtures(self):
        e, head = self.ethlib(archive={"sha256": "0" * 64})
        self.refuses("fixtures sha256", self.repo(rev=head, lake_rev=head), e)


class ShellScripts(unittest.TestCase):
    """Every shell script of the job parses (a quote in a message once broke one)."""

    def test_every_script_parses(self):
        scripts = sorted(HERE.glob("*.sh"))
        self.assertGreaterEqual(len(scripts), 3)
        for script in scripts:
            r = subprocess.run(["bash", "-n", str(script)], capture_output=True, text=True,
                               check=False)
            self.assertEqual(r.returncode, 0, f"{script.name}: {r.stderr}")


class WorkflowCaps(unittest.TestCase):
    """Every memory cap the workflow sets is finite and under the hosted runner's MemTotal."""

    def test_caps_fit_the_runner(self):
        text = (REPO / ".github/workflows/evm-conformance.yml").read_text()
        caps = [int(g) for g in re.findall(r"^ +CONFORMANCE_MEMORY_MAX: (\d+)G$", text, re.MULTILINE)]
        self.assertEqual(sorted(caps), [6, 7])
        highs = [int(g) for g in re.findall(r"^ +CONFORMANCE_MEMORY_HIGH: (\d+)G$", text,
                                           re.MULTILINE)]
        # Each scope reclaims page cache 1G under its cap, so its peak keeps headroom.
        self.assertEqual(sorted(highs), [5, 6])
        for gib in caps:
            # 8122092 kB is the GitHub-hosted runner's MemTotal, recorded by admission.py.
            self.assertLess(gib * 2**30, 8122092 * 1024)
        # The 7G cap belongs to the EthLib build's step and to no other.
        step = text[text.index("- name: Build EthLib and its Python bindings"):]
        step = step[:step.index("\n      - ")]
        self.assertIn("CONFORMANCE_MEMORY_MAX: 7G", step)
        self.assertIn("CONFORMANCE_MEMORY_HIGH: 6G", step)
        self.assertIn("capped.sh\" ethlib-build", step)
        self.assertEqual(text.count("CONFORMANCE_MEMORY_MAX: 7G"), 1)


class Admission(Tmp):
    """admission.py runs a step only under a finite cap with no swap, and its gate refuses the rest."""

    def fixture(self, cap="6442450944", swap_max="0", swap_kb=0, peak="1000", oom=0, oom_kill=0,
                high="5368709120"):
        cg = self.tmp / "cg" / "scope"
        cg.mkdir(parents=True, exist_ok=True)
        for name, value in (("memory.max", cap), ("memory.high", high),
                            ("memory.swap.max", swap_max),
                            ("memory.peak", peak),
                            ("memory.events", f"low 0\nhigh 0\nmax 0\noom {oom}\noom_kill {oom_kill}")):
            if value is None:
                (cg / name).unlink(missing_ok=True)
            else:
                (cg / name).write_text(value + "\n")
        (self.tmp / "self").write_text("0::/scope\n")
        (self.tmp / "meminfo").write_text(f"MemTotal: 8122092 kB\nSwapTotal: {swap_kb} kB\n")
        return {**os.environ, "ADMISSION_CGROUP_ROOT": str(self.tmp / "cg"),
                "ADMISSION_MEMINFO": str(self.tmp / "meminfo"),
                "ADMISSION_SELF_CGROUP": str(self.tmp / "self")}

    def run_step(self, env, command=("true",), name="build"):
        return subprocess.run([sys.executable, str(HERE / "admission.py"), "run", name,
                               str(self.tmp / "out"), "--", *command],
                              capture_output=True, text=True, env=env, check=False)

    def gate(self, expect="build"):
        return subprocess.run([sys.executable, str(HERE / "admission.py"), "check",
                               str(self.tmp / "out"), "--expect", expect],
                              capture_output=True, text=True, check=False)

    def test_records_a_bounded_step(self):
        r = self.run_step(self.fixture())
        self.assertEqual(r.returncode, 0, r.stderr)
        from admission import Record
        rec = load_json(Record, self.tmp / "out" / "build.json")
        self.assertEqual((rec.memory_max, rec.memory_high, rec.memory_swap_max, rec.memory_peak,
                          rec.oom_kill, rec.swap_total, rec.exit),
                         (6442450944, 5368709120, 0, 1000, 0, 0, 0))
        self.assertEqual(self.gate().returncode, 0)

    def refused(self, env, needle):
        r = self.run_step(env)
        self.assertEqual(r.returncode, 97, r.stderr)
        self.assertIn(needle, r.stderr)
        self.assertFalse((self.tmp / "out" / "build.json").exists())

    def test_refuses_an_unbounded_cap(self):
        self.refused(self.fixture(cap="max"), "not a finite byte count")

    def test_refuses_a_missing_or_unbounded_high(self):
        self.refused(self.fixture(high="max"), "not a finite byte count")
        self.refused(self.fixture(high=None), "cannot read")

    def test_refuses_a_high_not_below_the_cap(self):
        self.refused(self.fixture(high="6442450944"), "is not below memory.max")
        self.refused(self.fixture(high="7000000000"), "is not below memory.max")

    def test_refuses_an_unreadable_cap(self):
        self.refused(self.fixture(cap=None), "cannot read")

    def test_refuses_a_cap_above_memtotal(self):
        self.refused(self.fixture(cap=str(10**12)), "above MemTotal")

    def test_refuses_swap_allowed(self):
        self.refused(self.fixture(swap_max="max"), "not a finite byte count")
        self.refused(self.fixture(swap_max="1024"), "not 0")

    def test_refuses_swap_on(self):
        self.refused(self.fixture(swap_kb=1024), "swap is on")

    def test_fails_on_an_oom_kill(self):
        r = self.run_step(self.fixture(oom=1, oom_kill=1))
        self.assertEqual(r.returncode, 1)
        self.assertIn("OOM events", r.stderr)
        self.assertEqual(self.gate().returncode, 1)

    def test_fails_on_an_oom_without_a_kill(self):
        # The cap was hit (oom 1) but nothing was killed (oom_kill 0): still a failure.
        r = self.run_step(self.fixture(oom=1, oom_kill=0))
        self.assertEqual(r.returncode, 1)
        self.assertIn("OOM events: oom 1, oom_kill 0", r.stderr)
        g = self.gate()
        self.assertEqual(g.returncode, 1)
        self.assertIn("OOM events", g.stderr)

    def test_fails_on_a_failed_command(self):
        r = self.run_step(self.fixture(), command=("false",))
        self.assertEqual(r.returncode, 1)
        g = self.gate()
        self.assertEqual(g.returncode, 1)
        self.assertIn("the step exited 1", g.stderr)

    def test_fails_without_oom_counters(self):
        env = self.fixture()
        (self.tmp / "cg" / "scope" / "memory.events").write_text("low 0\n")
        r = self.run_step(env)
        self.assertEqual(r.returncode, 97)
        self.assertIn("lacks oom or oom_kill", r.stderr)

    def test_capped_passes_the_whole_environment(self):
        # The runner's sudo drops the environment; capped.sh must carry it to the step itself.
        # A stub sudo drops every variable and the systemd-run options, as a strict sudo would.
        stub = self.tmp / "sudo"
        stub.write_text('#!/usr/bin/env bash\nwhile [ "$1" != "--" ]; do shift; done; shift\n'
                        'exec env -i "$@"\n')
        stub.chmod(0o755)
        env = {**self.fixture(), "CONFORMANCE_MEMORY_MAX": "6G", "CONFORMANCE_MEMORY_HIGH": "5G",
               "CAPPED_SUDO": str(stub),
               "STEP_ONLY_VARIABLE": "kept"}
        r = subprocess.run(["bash", str(HERE / "capped.sh"), "build", str(self.tmp / "out"),
                            "bash", "-c", 'test "$STEP_ONLY_VARIABLE" = kept'],
                           capture_output=True, text=True, env=env, check=False)
        self.assertEqual(r.returncode, 0, r.stderr)
        r = subprocess.run(["bash", str(HERE / "capped.sh"), "build", str(self.tmp / "out"),
                            "bash", "-c", 'test "$STEP_ONLY_VARIABLE" = other'],
                           capture_output=True, text=True, env=env, check=False)
        self.assertEqual(r.returncode, 1)

    def test_gate_refuses_an_empty_set(self):
        g = self.gate()
        self.assertEqual(g.returncode, 1)
        self.assertIn("holds no admission record", g.stderr)

    def test_gate_refuses_a_missing_or_unexpected_step(self):
        self.assertEqual(self.run_step(self.fixture()).returncode, 0)
        g = self.gate("build,certified")
        self.assertEqual(g.returncode, 1)
        self.assertIn("steps without a record: ['certified']", g.stderr)
        g = self.gate("certified")
        self.assertIn("records of no expected step: ['build']", g.stderr)

    def test_gate_refuses_a_forged_record(self):
        from admission import Record
        out = self.tmp / "out"
        out.mkdir()
        base = {"name": "build", "cgroup": "/s", "mem_total": 8 * 2**30, "swap_total": 0,
                "memory_max": 6 * 2**30, "memory_high": 5 * 2**30, "memory_swap_max": 0, "memory_peak": 1, "oom": 0,
                "oom_kill": 0, "exit": 0, "started": "t", "ended": "t"}
        for change, needle in (({"memory_peak": 7 * 2**30}, "above cap"),
                               ({"memory_max": 9 * 2**30}, "not a cap within MemTotal"),
                               ({"swap_total": 1}, "swap allowed"),
                               ({"oom_kill": 1}, "OOM events"),
                               ({"memory_high": 6 * 2**30}, "is not below memory.max")):
            (out / "build.json").write_text(dump_json(Record(**{**base, **change})))
            g = self.gate()
            self.assertEqual(g.returncode, 1, change)
            self.assertIn(needle, g.stderr, change)
        (out / "build.json").write_text(json.dumps({**base, "memory_max": "max"}))
        self.assertIn("expected int", self.gate().stderr)


def push(n):
    return f"{0x5F + n:02x}" + "00" * n


class Schema(unittest.TestCase):
    """parse refuses what a schema does not allow, and an open schema ignores unknown keys."""

    def test_closed_refuses_unknown_key(self):
        with self.assertRaisesRegex(SchemaError, r"unknown keys \['extra'\]"):
            parse(CaseRow, {"id": "a", "fork": "f", "format": "s", "path": "p", "ops": [],
                            "extra": 1})

    def test_refuses_missing_key(self):
        with self.assertRaisesRegex(SchemaError, "missing key 'ops'"):
            parse(CaseRow, {"id": "a", "fork": "f", "format": "s", "path": "p"})

    def test_refuses_wrong_types(self):
        with self.assertRaisesRegex(SchemaError, r"\$.ops\[0\]: expected str"):
            parse(CaseRow, {"id": "a", "fork": "f", "format": "s", "path": "p", "ops": [1]})
        with self.assertRaisesRegex(SchemaError, "expected int, got bool"):
            parse(Count, {"fork": "f", "format": "s", "cases": True, "passed": 0, "failed": 0,
                          "out_of_scope": 0, "skipped": 0})
        with self.assertRaisesRegex(SchemaError, "expected a list"):
            parse(LakeManifest, {"packages": {}})

    def test_open_ignores_unknown_and_takes_none(self):
        m = parse(LakeManifest, {"version": "1", "packages": [{"name": "x", "rev": None, "dir": "d"}]})
        self.assertEqual((m.packages[0].name, m.packages[0].rev), ("x", None))

    def test_minimums_refuse_a_duplicate_or_zero(self):
        from conformance_schema import Minimums
        dup = parse(Minimums, {"minimum": [{"tier": "t", "fork": "f", "format": "s", "cases": 1}] * 2})
        with self.assertRaisesRegex(SchemaError, "twice"):
            dup.of("t")
        zero = parse(Minimums, {"minimum": [{"tier": "t", "fork": "f", "format": "s", "cases": 0}]})
        with self.assertRaisesRegex(SchemaError, "at least 1"):
            zero.of("t")

    def test_committed_minimums_cover_every_ci_tier(self):
        from conformance_schema import Minimums
        m = load_toml(Minimums, HERE / "minimums.toml")
        self.assertEqual(set(m.of("certified")), {("Osaka", "state_test"), ("Cancun", "state_test")})
        self.assertEqual(len([p for p in m.of("all") if p[1] == "state_test"]), 15)

    def test_stale_out_of_scope_only_where_state_tests_ran(self):
        from conformance_schema import stale_out_of_scope
        keys = {("s1", "Osaka", "all")}
        # The reviewer's case: the all-tier blockchain run at Osaka must not call it stale.
        self.assertEqual(stale_out_of_scope(keys, [("b1", "Osaka", "blockchain_test")], "all"), [])
        # A state run at Osaka that did not run s1 must.
        self.assertEqual(stale_out_of_scope(keys, [("s2", "Osaka", "state_test")], "all"),
                         [("s1", "Osaka", "all")])
        # One that ran s1 must not; nor another tier, nor a state run at another fork only.
        self.assertEqual(stale_out_of_scope(keys, [("s1", "Osaka", "state_test")], "all"), [])
        self.assertEqual(stale_out_of_scope(keys, [("s2", "Osaka", "state_test")], "certified"),
                         [])
        self.assertEqual(stale_out_of_scope(keys, [("s2", "Cancun", "state_test")], "all"), [])
        # s1 run as a blockchain test at Osaka is not s1 the state test.
        self.assertEqual(stale_out_of_scope(keys, [("s1", "Osaka", "blockchain_test"),
                                                   ("s2", "Osaka", "state_test")], "all"),
                         [("s1", "Osaka", "all")])

    def test_out_of_scope_entry_needs_its_tier(self):
        from conformance_schema import OutOfScopeList
        with self.assertRaisesRegex(SchemaError, "missing key 'tier'"):
            parse(OutOfScopeList, {"case": [{"id": "a", "fork": "Osaka", "reason": "r",
                                             "source": "s"}]})

    def test_committed_documents_parse(self):
        load_toml(Pins, HERE / "pins.toml")
        from conformance_schema import OutOfScopeList, load_json
        load_toml(OutOfScopeList, HERE / "out-of-scope.toml")
        self.assertEqual(len(load_json(OpcodeTable, HERE / "opcodes.json").opcodes), 50)


class FixtureCheck(unittest.TestCase):
    """fixture_check.mismatches names exactly the fields of the expected result the run misses."""

    def setUp(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location("fixture_check", HERE / "fixture_check.py")
        self.fc = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.fc)

    def post(self, **over):
        raw = {"hash": "0x" + "11" * 32, "logs": "0x" + "22" * 32, "txbytes": "0x",
               "receipt": {"cumulativeGasUsed": "0x5208", "status": True}, **over}
        return parse(self.fc.Post, raw)

    def outcome(self, **over):
        base = {"rejected": False, "state_root": bytes([0x11] * 32),
                "logs_hash": bytes([0x22] * 32), "gas_used": 21000, "succeeded": True}
        return self.fc.Outcome(**{**base, **over})

    @staticmethod
    def names(exception, reason):
        return exception == "TransactionException.NONCE_MISMATCH_TOO_LOW" and reason == "nonceTooLow"

    def check(self, post, outcome):
        return self.fc.mismatches(post, outcome, self.names)

    def test_match(self):
        self.assertEqual(self.check(self.post(), self.outcome()), [])

    def test_each_field(self):
        cases = {"state_root": {"state_root": b"x"}, "logs_hash": {"logs_hash": b"x"},
                 "gas_used": {"gas_used": 21001}, "status": {"succeeded": False}}
        for name, over in cases.items():
            self.assertEqual(self.check(self.post(), self.outcome(**over)), [name])

    def test_rejection(self):
        expect = self.post(expectException="TransactionException.NONCE_MISMATCH_TOO_LOW")
        rejected = self.fc.Outcome(rejected=True, reason="nonceTooLow")
        self.assertEqual(self.check(expect, rejected), [])
        self.assertEqual(self.check(expect, self.outcome()), ["exception"])
        self.assertEqual(self.check(self.post(), rejected), ["exception"])

    def test_rejection_for_another_reason(self):
        expect = self.post(expectException="TransactionException.NONCE_MISMATCH_TOO_LOW")
        other = self.fc.Outcome(rejected=True, reason="insufficientBalance")
        self.assertEqual(self.check(expect, other), ["rejection_reason"])

    def test_any_of_several_expected_reasons(self):
        expect = self.post(expectException="TransactionException.INSUFFICIENT_ACCOUNT_FUNDS|"
                                           "TransactionException.NONCE_MISMATCH_TOO_LOW")
        rejected = self.fc.Outcome(rejected=True, reason="nonceTooLow")
        self.assertEqual(self.check(expect, rejected), [])

    def test_receipt_fields_are_optional(self):
        post = self.post(receipt={})
        self.assertEqual(self.check(post, self.outcome(gas_used=1, succeeded=False)), [])

    def test_unreadable_input_is_not_a_rejection(self):
        # run_ethlib turns EthLib's code-0 TransactionError into OperationalError and lets other
        # errors through; stub EthLib so the test needs no bindings.
        import types
        errors = types.ModuleType("ethlib.errors")

        class TransactionError(ValueError):
            def __init__(self, code, message):
                super().__init__(message)
                self.code, self.message = code, message

        errors.TransactionError = TransactionError
        txs = types.ModuleType("ethlib.execution.transactions")
        outcomes = {}

        def run(fork, chain_id, tx, state, env):
            raise outcomes["raise"]

        txs.run = run
        execution = types.ModuleType("ethlib.execution")
        execution.transactions = txs
        stubs = {"ethlib.errors": errors, "ethlib.execution": execution,
                 "ethlib.execution.transactions": txs}
        saved = {k: sys.modules.get(k) for k in stubs}
        sys.modules.update(stubs)
        self.fc.encode = lambda test, network: (1, b"", b"", b"")
        try:
            outcomes["raise"] = TransactionError(0, "cannot read the state")
            with self.assertRaises(self.fc.OperationalError):
                self.fc.run_ethlib(None, "Osaka", "fusaka")
            outcomes["raise"] = ValueError("wrong length")
            with self.assertRaisesRegex(ValueError, "wrong length"):
                self.fc.run_ethlib(None, "Osaka", "fusaka")
            outcomes["raise"] = TransactionError(305, "nonceTooLow")
            self.assertEqual(self.fc.run_ethlib(None, "Osaka", "fusaka"),
                             self.fc.Outcome(rejected=True, reason="nonceTooLow"))
        finally:
            for k, v in saved.items():
                if v is None:
                    sys.modules.pop(k, None)
                else:
                    sys.modules[k] = v

    def test_refuses_a_malformed_post(self):
        with self.assertRaises(SchemaError):
            parse(self.fc.Post, {"hash": "0x", "logs": "0x", "txbytes": "0x",
                                 "receipt": {"status": "0x1"}})


def opcode_table(names):
    return {"about": "t", "runtimes": [],
            "opcodes": {n: {"byte": b, "runtimes": 1} for n, b in names.items()}}


class Select(Tmp):
    """select_cases.py keeps a case only when all its opcodes are certified, and refuses empty runs."""

    def fixtures(self, codes):
        """codes: a list of code hex strings (Osaka), or of (fork, code) pairs."""
        root = self.tmp / "fx"
        (root / "fixtures/.meta").mkdir(parents=True)
        (root / "fixtures/state_tests").mkdir(parents=True)
        index, data = [], {}
        for i, item in enumerate(codes):
            fork, code = item if isinstance(item, tuple) else ("Osaka", item)
            cid = f"t[fork_{fork}-state_test-{i}]"
            index.append({"id": cid, "fork": fork, "format": "state_test",
                          "json_path": "state_tests/a.json"})
            data[cid] = {"pre": {"0xaa": {"code": "0x" + code}},
                         "transaction": {"to": "0xaa", "data": ["0x"]},
                         "post": {fork: [{"indexes": {"data": 0}}]}}
        (root / "fixtures/.meta/index.json").write_text(json.dumps({"test_cases": index}))
        (root / "fixtures/state_tests/a.json").write_text(json.dumps(data))
        return root

    def opcodes(self, names):
        p = self.tmp / "ops.json"
        p.write_text(json.dumps(opcode_table(names)))
        return p

    def select(self, root, ops, tier="certified", forks="Osaka", minimum=None):
        out = self.tmp / "out.jsonl"
        mins = minimum if minimum is not None else dict.fromkeys(forks.split(","), 1)
        (self.tmp / "min.toml").write_text(minimums_toml(mins, tier=tier))
        r = run("select_cases.py", root, ops, out, "--forks", forks, "--tier", tier,
                "--minimums", self.tmp / "min.toml")
        rows = load_jsonl(CaseRow, out) if out.exists() else []
        return r, rows

    def test_keeps_only_certified_opcodes(self):
        # ADD; SELFBALANCE; PUSH1 whose argument is 0x47 (SELFBALANCE), which is not an opcode.
        root = self.fixtures(["6001600101", "47", "6047"])
        r, rows = self.select(root, self.opcodes({"ADD": "0x01", "PUSH1": "0x60"}))
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual([x.id for x in rows],
                         ["t[fork_Osaka-state_test-0]", "t[fork_Osaka-state_test-2]"])

    def test_all_keeps_everything(self):
        root = self.fixtures(["47", ""])
        r, rows = self.select(root, self.opcodes({"ADD": "0x01"}), tier="all")
        self.assertEqual((r.returncode, len(rows)), (0, 2))

    def test_refuses_case_without_code_in_certified(self):
        root = self.fixtures([""])
        r, rows = self.select(root, self.opcodes({"ADD": "0x01"}))
        self.assertEqual((r.returncode, rows), (1, []))

    def test_refuses_fewer_cases_than_the_minimum(self):
        root = self.fixtures(["01", "47"])
        r, _ = self.select(root, self.opcodes({"ADD": "0x01"}), minimum={"Osaka": 2})
        self.assertEqual(r.returncode, 1)
        self.assertIn("fewer cases than the minimum: ['Osaka state_test: 1 < 2']", r.stderr)

    def test_refuses_a_fork_without_a_minimum(self):
        r, _ = self.select(self.fixtures(["01"]), self.opcodes({"ADD": "0x01"}), minimum={"Cancun": 1})
        self.assertEqual(r.returncode, 1)
        self.assertIn("has no certified minimum for ['Osaka state_test']", r.stderr)

    def test_refuses_without_minimums(self):
        out = self.tmp / "out.jsonl"
        r = run("select_cases.py", self.fixtures(["01"]), self.opcodes({"ADD": "0x01"}), out,
                "--forks", "Osaka", "--tier", "certified")
        self.assertEqual(r.returncode, 1)
        self.assertIn("--minimums is required", r.stderr)

    def test_refuses_no_opcodes(self):
        r, _ = self.select(self.fixtures(["01"]), self.opcodes({}))
        self.assertEqual(r.returncode, 1)
        self.assertIn("lists no opcode", r.stderr)

    def test_refuses_a_malformed_opcode_table(self):
        p = self.tmp / "ops.json"
        p.write_text(json.dumps({"opcodes": {"ADD": {"byte": "0x01"}}}))
        r, _ = self.select(self.fixtures(["01"]), p)
        self.assertEqual(r.returncode, 1)
        self.assertIn("SchemaError", r.stderr)

    def test_refuses_a_malformed_fixture(self):
        root = self.fixtures(["01"])
        (root / "fixtures/state_tests/a.json").write_text(json.dumps(
            {"t[fork_Osaka-state_test-0]": {"pre": {"0xaa": {"code": 1}}}}))
        r, _ = self.select(root, self.opcodes({"ADD": "0x01"}))
        self.assertEqual(r.returncode, 1)
        self.assertIn("SchemaError", r.stderr)

    def test_refuses_a_fork_left_empty_by_the_tier(self):
        # Cancun's only case uses SELFBALANCE, which the certified table lacks.
        root = self.fixtures([("Osaka", "01"), ("Cancun", "47")])
        r, _ = self.select(root, self.opcodes({"ADD": "0x01"}), forks="Osaka,Cancun")
        self.assertEqual(r.returncode, 1)
        self.assertIn("the tier selects no case of ['Cancun state_test']", r.stderr)

    def test_refuses_missing_fork(self):
        r, _ = self.select(self.fixtures(["01"]), self.opcodes({"ADD": "0x01"}), forks="Osaka,Cancun")
        self.assertEqual(r.returncode, 1)
        self.assertIn("has no case of ['Cancun']", r.stderr)

    def test_refuses_certified_blockchain_tests(self):
        out = self.tmp / "out.jsonl"
        r = run("select_cases.py", self.fixtures(["01"]), self.opcodes({"ADD": "0x01"}), out,
                "--forks", "Osaka", "--formats", "blockchain_test", "--tier", "certified")
        self.assertEqual(r.returncode, 1)
        self.assertIn("state tests only", r.stderr)

    def test_lists_dirs_from_the_index(self):
        root = self.fixtures(["01"])
        r = run("select_cases.py", root, self.opcodes({"ADD": "0x01"}), "/dev/null",
                "--forks", "Osaka", "--tier", "all", "--list-dirs")
        self.assertEqual((r.returncode, r.stdout.split()), (0, ["fixtures/state_tests/a.json"]))

    def test_counts_truncated_push_data(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location("select_cases", HERE / "select_cases.py")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        self.assertEqual(mod.opcodes_of(bytes.fromhex("7f01")), {0x7F})
        self.assertEqual(mod.opcodes_of(bytes.fromhex(push(32) + "01")), {0x7F, 0x01})


def junit(path, cases):
    """cases: (case id or module test name, fork or None, result[, verdict[, message[, raised]]]).

    A case's verdict defaults to what fixture_check would find: a mismatch of the state root for
    a failure or expected failure, a match otherwise. raised, what ended EthLib's runner,
    defaults to AssertionError for a failure or expected failure and RuntimeError for an error.
    Give None to leave either out."""
    body = []
    failing = ("failed", "error", "xfail", "xfail_unmarked")
    for case in cases:
        cid, fork, result = case[:3]
        default = "mismatch:state_root" if result in failing else "match"
        verdict = case[3] if len(case) > 3 else default
        message = case[4] if len(case) > 4 else "AssertionError: x"
        raised = case[5] if len(case) > 5 else {
            "failed": "AssertionError", "xfail": "AssertionError",
            "xfail_unmarked": "AssertionError", "error": "RuntimeError"}.get(result)
        reason = '<property name="out_of_scope" value="r"/>' if result == "xfail" else ""
        if verdict is None:
            check = ""
        else:
            name, _, fields = verdict.partition(":")
            check = (f'<property name="verdict" value="{name}"/>'
                     f'<property name="mismatch" value="{fields}"/>')
        if raised is not None:
            check += f'<property name="raised" value="{raised}"/>'
        props = (f'<properties><property name="case_id" value="{cid}"/>'
                 f'<property name="fork" value="{fork}"/>'
                 f'<property name="format" value="state_test"/><property name="tier" value="t"/>'
                 f'{reason}{check}</properties>'
                 ) if fork else ""
        result = "xfail" if result == "xfail_unmarked" else result
        name = f"test_case[{cid}]" if fork else cid
        inner = {"passed": "", "failed": f'<failure message="{message}"/>',
                 "error": f'<error message="{message}"/>',
                 "skipped": "<skipped type='pytest.skip' message='x'/>",
                 "xfail": "<skipped type='pytest.xfail' message='x'/>"}[result]
        body.append(f'<testcase classname="m" name="{name}">{props}{inner}</testcase>')
    path.write_text(f'<testsuites><testsuite>{"".join(body)}</testsuite></testsuites>')
    return path


def minimums_toml(per_fork, tier="t", fmt="state_test"):
    return "".join(f'[[minimum]]\ntier = "{tier}"\nfork = "{f}"\nformat = "{fmt}"\ncases = {n}\n'
                   for f, n in per_fork.items())


def case_rows(ids, fork="Osaka"):
    return "".join(json.dumps({"id": i, "fork": fork, "format": "state_test", "path": "p",
                               "ops": []}) + "\n" for i in ids)


class Summarize(Tmp):
    """summarize.py fails a run with any failure or skip, or whose accounting is off."""

    def summarize(self, cases, rows=None, selected=None, declared=("b",), minimum=None,
                  scope=("Osaka", "t")):
        """rows: the ids of the cases file (default: the reported ids); selected: per fork;
        declared: the ids out-of-scope.toml lists."""
        (self.tmp / "oos.toml").write_text("".join(
            f'[[case]]\nid = "{i}"\nfork = "{scope[0]}"\ntier = "{scope[1]}"\nreason = "r"\n'
            f'source = "s"\n' for i in declared))
        ids = [c[0] for c in cases if c[1]] if rows is None else rows
        (self.tmp / "c.jsonl").write_text(case_rows(ids))
        sel = selected if selected is not None else {"Osaka": len(ids)}
        (self.tmp / "c.stats.json").write_text(json.dumps({"tier": "t", "rows": [
            {"fork": f, "format": "state_test", "cases": n, "selected": n, "without_code": 0}
            for f, n in sel.items()]}))
        mins = minimum if minimum is not None else {f: max(n, 1) for f, n in sel.items()}
        (self.tmp / "min.toml").write_text(minimums_toml(mins))
        return run("summarize.py", self.tmp / "s.json", junit(self.tmp / "j.xml", cases),
                   "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                   "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")

    def test_passes_a_clean_run(self):
        r = self.summarize([("a", "Osaka", "passed"), ("b", "Osaka", "xfail")])
        self.assertEqual(r.returncode, 0, r.stdout)
        self.assertIn("| Osaka | state_test | 2 | 1 | 0 | 1 | 0 | 0 | 2 / 2 | pass |", r.stdout)

    def test_refuses_a_failure(self):
        self.assertEqual(self.summarize([("a", "Osaka", "failed")]).returncode, 1)

    def test_refuses_an_undeclared_xfail(self):
        r = self.summarize([("a", "Osaka", "passed"), ("b", "Osaka", "xfail")], declared=())
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test b: undeclared_xfail", r.stdout)

    def test_out_of_scope_never_excuses_an_operational_error(self):
        # The reviewer's case: a declared out-of-scope case whose runner raised something other
        # than the fixture comparison (or whose comparison never named a mismatch).
        bad = {"raised RuntimeError": ("b", "Osaka", "xfail", "mismatch:state_root", "x",
                                       "RuntimeError"),
               "no raised": ("b", "Osaka", "xfail", "mismatch:state_root", "x", None),
               "verdict error": ("b", "Osaka", "xfail", "error:KeyError", "x", "AssertionError"),
               "verdict match": ("b", "Osaka", "xfail", "match", "x", "AssertionError")}
        for name, case in bad.items():
            r = self.summarize([("a", "Osaka", "passed"), case])
            self.assertEqual(r.returncode, 1, name)
            self.assertIn("Osaka state_test b: excused_error", r.stdout, name)

    def test_out_of_scope_holds_only_at_its_fork_and_tier(self):
        # The reviewer's case: an entry for the same id at another fork or tier excuses nothing.
        for scope in (("Cancun", "t"), ("Osaka", "certified")):
            r = self.summarize([("a", "Osaka", "passed"), ("b", "Osaka", "xfail")], scope=scope)
            self.assertEqual(r.returncode, 1, scope)
            self.assertIn("Osaka state_test b: undeclared_xfail", r.stdout, scope)

    def test_out_of_scope_never_excuses_a_blockchain_test(self):
        # A blockchain runner's assertion is no evidence of a fixture comparison.
        (self.tmp / "j2.xml").write_text(
            '<testsuites><testsuite><testcase classname="m" name="test_case[b]"><properties>'
            '<property name="case_id" value="b"/><property name="fork" value="Osaka"/>'
            '<property name="format" value="blockchain_test"/><property name="tier" value="t"/>'
            '<property name="out_of_scope" value="r"/><property name="raised" value="AssertionError"/>'
            "</properties><skipped type='pytest.xfail' message='x'/></testcase></testsuite></testsuites>")
        (self.tmp / "c.jsonl").write_text(json.dumps({"id": "b", "fork": "Osaka",
                                                      "format": "blockchain_test", "path": "p",
                                                      "ops": []}) + "\n")
        (self.tmp / "c.stats.json").write_text(json.dumps({"tier": "t", "rows": [
            {"fork": "Osaka", "format": "blockchain_test", "cases": 1, "selected": 1,
             "without_code": 0}]}))
        (self.tmp / "oos.toml").write_text(
            '[[case]]\nid = "b"\nfork = "Osaka"\ntier = "t"\nreason = "r"\nsource = "s"\n')
        (self.tmp / "min.toml").write_text(minimums_toml({"Osaka": 1}, fmt="blockchain_test"))
        r = run("summarize.py", self.tmp / "s.json", self.tmp / "j2.xml",
                "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka blockchain_test b: excused_error", r.stdout)

    def test_out_of_scope_takes_a_failed_comparison(self):
        for raised in ("AssertionError", "Failed"):
            r = self.summarize([("a", "Osaka", "passed"),
                                ("b", "Osaka", "xfail", "mismatch:exception", "x", raised)])
            self.assertEqual(r.returncode, 0, raised)

    def test_a_mismatch_with_an_operational_error_is_not_credited(self):
        self.summarize([("a", "Osaka", "failed", "mismatch:state_root", "KeyError: x", "KeyError")])
        s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
        self.assertEqual((s.failures[0].kind, s.failures[0].mismatch), ("exception", ["state_root"]))

    def test_refuses_conflicting_outcomes(self):
        # The reviewer's case: a failure in the call and an error in teardown in one test case.
        (self.tmp / "j2.xml").write_text(
            '<testsuites><testsuite><testcase classname="m" name="test_case[a]"><properties>'
            '<property name="case_id" value="a"/><property name="fork" value="Osaka"/>'
            '<property name="format" value="state_test"/><property name="tier" value="t"/>'
            '<property name="verdict" value="match"/>'
            '<property name="mismatch" value=""/></properties>'
            "<failure message='x'/><error message='y'/></testcase></testsuite></testsuites>")
        self.summarize([("a", "Osaka", "passed")])
        r = run("summarize.py", self.tmp / "s.json", self.tmp / "j2.xml",
                "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")
        self.assertEqual(r.returncode, 1)
        self.assertIn("2 outcomes ['failure', 'error']", r.stderr)

    def test_refuses_a_pass_that_raised(self):
        r = self.summarize([("a", "Osaka", "passed", "match", "x", "AssertionError")])
        self.assertEqual(r.returncode, 1)
        self.assertIn("passed yet raised", r.stderr)

    def test_refuses_a_result_of_another_tier(self):
        # The reviewer's case: the runner records each result's tier; a report from another tier
        # must not score as this run's.
        r = self.summarize([("a", "Osaka", "passed")])
        self.assertEqual(r.returncode, 0, r.stdout)
        xml = (self.tmp / "j.xml").read_text().replace('name="tier" value="t"',
                                                       'name="tier" value="certified"')
        (self.tmp / "j.xml").write_text(xml)
        r = run("summarize.py", self.tmp / "s.json", self.tmp / "j.xml",
                "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")
        self.assertEqual(r.returncode, 1)
        self.assertIn("results not of the 't' tier: [\"a ran under 'certified'\"]", r.stdout)
        # The reviewer's case: it covers nothing, and its row fails.
        s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
        (row,) = s.counts
        self.assertEqual((row.cases, row.passed, row.ran, row.wrong_tier, row.verdict),
                         (0, 0, 0, 1, "fail"))
        self.assertIn("missing ['a']", r.stdout)
        self.assertIn(("a", "wrong_tier"), [(f.id, f.kind) for f in s.failures])

    def test_a_wrong_tier_result_never_fills_a_row(self):
        # Two selected at Osaka, minimum 1: one of this tier passes, one of another tier. Even
        # with ran at its minimum, the row fails.
        r = self.summarize([("a", "Osaka", "passed"), ("b2", "Osaka", "passed")],
                           minimum={"Osaka": 1})
        self.assertEqual(r.returncode, 0, r.stdout)
        xml = (self.tmp / "j.xml").read_text()
        i = xml.index("test_case[b2]")
        xml = xml[:i] + xml[i:].replace('name="tier" value="t"', 'name="tier" value="other"', 1)
        (self.tmp / "j.xml").write_text(xml)
        r = run("summarize.py", self.tmp / "s.json", self.tmp / "j.xml",
                "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")
        s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
        (row,) = s.counts
        self.assertEqual(r.returncode, 1)
        self.assertEqual((row.passed, row.ran, row.minimum, row.wrong_tier, row.verdict),
                         (1, 1, 1, 1, "fail"))

    def test_refuses_a_result_without_its_tier(self):
        self.summarize([("a", "Osaka", "passed")])
        xml = (self.tmp / "j.xml").read_text().replace('<property name="tier" value="t"/>', "")
        (self.tmp / "j.xml").write_text(xml)
        r = run("summarize.py", self.tmp / "s.json", self.tmp / "j.xml",
                "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")
        self.assertEqual(r.returncode, 1)
        self.assertIn("lacks its fork, format or tier", r.stderr)

    def test_refuses_an_xfail_without_its_reason(self):
        r = self.summarize([("a", "Osaka", "passed"), ("b", "Osaka", "xfail_unmarked")])
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test b: undeclared_xfail", r.stdout)

    def test_refuses_a_skip(self):
        self.assertEqual(self.summarize([("a", "Osaka", "skipped")]).returncode, 1)

    def test_refuses_a_failed_module_check(self):
        r = self.summarize([("a", "Osaka", "passed"), ("test_stale", None, "failed")])
        self.assertEqual(r.returncode, 1)

    def test_refuses_a_missing_case(self):
        r = self.summarize([("a", "Osaka", "passed")], rows=["a", "b"], selected={"Osaka": 2})
        self.assertEqual(r.returncode, 1)
        self.assertIn("missing ['b']", r.stdout)

    def test_refuses_a_duplicate_case(self):
        r = self.summarize([("a", "Osaka", "passed"), ("a", "Osaka", "passed")], rows=["a"],
                           selected={"Osaka": 1})
        self.assertEqual(r.returncode, 1)
        self.assertIn("reports hold cases twice", r.stdout)

    def test_refuses_no_case(self):
        self.assertEqual(self.summarize([], selected={}).returncode, 1)

    def test_classes_a_failure_by_its_verdict_not_its_message(self):
        r = self.summarize([("a", "Osaka", "failed", "mismatch:gas_used,status", "boom")])
        s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
        self.assertEqual((r.returncode, s.failures[0].kind, s.failures[0].mismatch),
                         (1, "mismatch", ["gas_used", "status"]))

    def test_an_assertion_without_a_mismatch_is_unexplained(self):
        # The reviewer's case: AssertionError text, but the fixture comparison found no difference.
        self.summarize([("a", "Osaka", "failed", "match", "AssertionError: planted")])
        s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
        self.assertEqual(s.failures[0].kind, "unexplained")

    def test_a_skip_or_error_is_never_a_mismatch(self):
        # The reviewer's case: the comparator recorded a mismatch, but the test itself was
        # skipped or errored before its comparison.
        for outcome in ("skipped", "error"):
            r = self.summarize([("a", "Osaka", outcome, "mismatch:state_root")])
            s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
            self.assertEqual((r.returncode, s.failures[0].kind, s.failures[0].outcome),
                             (1, outcome, outcome), outcome)

    def test_refuses_a_pass_the_comparison_disputes(self):
        r = self.summarize([("a", "Osaka", "passed", "mismatch:logs_hash")])
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test a: disagreement", r.stdout)

    def test_refuses_a_state_test_without_a_verdict(self):
        r = self.summarize([("a", "Osaka", "passed", None)])
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test a: missing_verdict", r.stdout)

    def test_refuses_a_malformed_verdict(self):
        for verdict in ("mismatch:", "mismatch:color", "match:state_root", "maybe:"):
            r = self.summarize([("a", "Osaka", "failed", verdict)])
            self.assertEqual(r.returncode, 1, verdict)
            self.assertIn("SchemaError", r.stderr, verdict)

    def test_refuses_a_run_where_every_case_was_skipped(self):
        r = self.summarize([("a", "Osaka", "skipped"), ("b", "Osaka", "skipped")])
        s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test: every case was skipped (2)", r.stdout)
        self.assertEqual((s.counts[0].passed, s.counts[0].skipped, s.counts[0].ran,
                          s.counts[0].verdict), (0, 2, 0, "fail"))

    def test_counts_a_case_skipped_before_its_body(self):
        # A marker skip records no properties: only its name says which case it was.
        (self.tmp / "j2.xml").write_text(
            '<testsuites><testsuite><testcase classname="m" name="test_case[a]">'
            "<skipped type='pytest.skip' message='x'/></testcase></testsuite></testsuites>")
        self.summarize([("a", "Osaka", "skipped")])
        r = run("summarize.py", self.tmp / "s.json", self.tmp / "j2.xml",
                "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")
        s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test: every case was skipped (1)", r.stdout)
        self.assertEqual((s.counts[0].skipped, s.counts[0].ran, s.failures[0].kind),
                         (1, 0, "skipped"))

    def test_a_nameless_skip_keeps_its_recorded_tier(self):
        # The reviewer's case: a skip with no case_id but a recorded tier of another run.
        self.summarize([("a", "Osaka", "skipped")])
        (self.tmp / "j2.xml").write_text(
            '<testsuites><testsuite><testcase classname="m" name="test_case[a]"><properties>'
            '<property name="tier" value="other"/></properties>'
            "<skipped type='pytest.skip' message='x'/></testcase></testsuite></testsuites>")
        r = run("summarize.py", self.tmp / "s.json", self.tmp / "j2.xml",
                "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")
        s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
        (row,) = s.counts
        self.assertEqual(r.returncode, 1)
        self.assertEqual((row.wrong_tier, row.skipped, row.ran, row.verdict), (1, 0, 0, "fail"))
        self.assertIn("missing ['a']", r.stdout)
        self.assertIn(("a", "wrong_tier"), [(f.id, f.kind) for f in s.failures])

    def test_refuses_a_blank_property(self):
        # The reviewer's case: an explicitly blank tier (or fork, or format) is not absent.
        self.summarize([("a", "Osaka", "skipped")])
        for name in ("tier", "fork", "format", "case_id", "verdict", "raised", "out_of_scope"):
            (self.tmp / "j2.xml").write_text(
                '<testsuites><testsuite><testcase classname="m" name="test_case[a]"><properties>'
                f'<property name="{name}" value=" "/></properties>'
                "<skipped type='pytest.skip' message='x'/></testcase></testsuite></testsuites>")
            r = run("summarize.py", self.tmp / "s.json", self.tmp / "j2.xml",
                    "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                    "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")
            self.assertEqual(r.returncode, 1, name)
            self.assertIn(f"blank property {name!r}", r.stderr, name)

    def test_skips_never_count_as_run(self):
        # Three selected, minimum 3, one skipped: two ran, below the minimum.
        r = self.summarize([("a", "Osaka", "passed"), ("b2", "Osaka", "passed"),
                            ("c", "Osaka", "skipped")], minimum={"Osaka": 3})
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test: ran 2 cases, below the minimum 3 (1 skipped)", r.stdout)

    def test_refuses_a_run_below_its_minimum(self):
        r = self.summarize([("a", "Osaka", "passed")], minimum={"Osaka": 2})
        self.assertEqual(r.returncode, 1)
        self.assertIn("ran 1 cases, below the minimum 2", r.stdout)

    def test_refuses_a_fork_without_a_minimum(self):
        r = self.summarize([("a", "Osaka", "passed")], minimum={"Cancun": 1})
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test: minimums.toml has no t minimum", r.stdout)

    def test_refuses_an_empty_minimums_file(self):
        (self.tmp / "dummy").write_text("")
        r = self.summarize([("a", "Osaka", "passed")], minimum={})
        self.assertEqual(r.returncode, 1)

    def test_every_row_has_a_verdict(self):
        # Cancun was selected but nothing was reported for it: its row is there, and fails.
        self.summarize([("a", "Osaka", "passed")], selected={"Osaka": 1, "Cancun": 1})
        s = parse(Summary, json.loads((self.tmp / "s.json").read_text()))
        self.assertEqual({(c.fork, c.verdict) for c in s.counts},
                         {("Osaka", "pass"), ("Cancun", "fail")})

    def test_refuses_results_swapped_between_forks(self):
        # a is selected at Osaka and b at Cancun; the report swaps them. Every id is there
        # once and each fork's total is right, but neither result is its case's.
        (self.tmp / "c.jsonl").write_text(case_rows(["a"]) + case_rows(["b"], fork="Cancun"))
        (self.tmp / "c.stats.json").write_text(json.dumps({"tier": "t", "rows": [
            {"fork": f, "format": "state_test", "cases": 1, "selected": 1, "without_code": 0}
            for f in ("Osaka", "Cancun")]}))
        (self.tmp / "oos.toml").write_text("")
        (self.tmp / "min.toml").write_text(minimums_toml({"Osaka": 1, "Cancun": 1}))
        r = run("summarize.py", self.tmp / "s.json",
                junit(self.tmp / "j.xml", [("a", "Cancun", "passed"), ("b", "Osaka", "passed")]),
                "--cases", self.tmp / "c.jsonl", "--stats", self.tmp / "c.stats.json",
                "--out-of-scope", self.tmp / "oos.toml", "--minimums", self.tmp / "min.toml")
        self.assertEqual(r.returncode, 1)
        self.assertIn("a reported as Cancun state_test, selected as Osaka state_test", r.stdout)

    def test_refuses_a_fork_that_kept_no_case(self):
        r = self.summarize([("a", "Osaka", "passed")], selected={"Osaka": 1, "Cancun": 0})
        self.assertEqual(r.returncode, 1)
        self.assertIn("Cancun state_test: the selection kept no case", r.stdout)

    def test_refuses_a_fork_short_of_its_selection(self):
        r = self.summarize([("a", "Osaka", "passed")], selected={"Osaka": 2})
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test: the selection kept 2 cases, the reports hold 1", r.stdout)

    def test_refuses_a_fork_outside_the_selection(self):
        r = self.summarize([("a", "Osaka", "passed"), ("b", "Prague", "passed")],
                           selected={"Osaka": 1})
        self.assertEqual(r.returncode, 1)
        self.assertIn("Prague state_test: reported but not in the selection", r.stdout)


def summary(counts, failures, accounting=()):
    """failures: (id, kind) or (id, kind, outcome); the outcome defaults to a failure."""
    return Summary([Count("Osaka", "state_test", f + p, p, f, 0, 0, f + p, 1,
                          "fail" if f else "pass") for f, p in counts],
                   [Failure(x[0], "Osaka", "state_test", x[1], "",
                            x[2] if len(x) > 2 else "failure",
                            ["state_root"] if x[1] == "mismatch" else [])
                    for x in failures],
                   list(accounting))


class CheckControl(Tmp):
    """check_control.py accepts a control only when it fails the expected cases and passes others."""

    def check(self, s, expect):
        p = self.tmp / "s.json"
        p.write_text(dump_json(s))
        e = self.tmp / "e"
        e.write_text("\n".join(expect) + "\n")
        return run("check_control.py", p, e)

    def test_accepts(self):
        self.assertEqual(self.check(summary([(1, 5)], [("x", "mismatch")]), ["x"]).returncode, 0)

    def test_refuses_no_failure(self):
        self.assertEqual(self.check(summary([(0, 5)], []), ["x"]).returncode, 1)

    def test_refuses_all_broken(self):
        self.assertEqual(self.check(summary([(5, 0)], [("x", "mismatch")]), ["x"]).returncode, 1)

    def test_refuses_other_failures(self):
        self.assertEqual(self.check(summary([(1, 5)], [("y", "mismatch")]), ["x"]).returncode, 1)

    def test_refuses_a_prefix_of_the_id(self):
        self.assertEqual(self.check(summary([(1, 5)], [("xy", "mismatch")]), ["x"]).returncode, 1)

    def test_refuses_an_incomplete_run(self):
        gap = "Cancun state_test: the selection kept 9 cases, the reports hold 0"
        s = summary([(1, 5)], [("x", "mismatch")], [gap])
        r = self.check(s, ["x"])
        self.assertEqual(r.returncode, 1)
        self.assertIn("the control run is incomplete", r.stderr)

    def test_refuses_a_failure_without_a_mismatch(self):
        for kind in ("unexplained", "check_error", "disagreement", "missing_verdict", "exception",
                     "error", "skipped", "undeclared_xfail", "module"):
            r = self.check(summary([(2, 5)], [("x", "mismatch"), ("y", kind)]), ["x"])
            self.assertEqual(r.returncode, 1, kind)
            self.assertIn(f"y: {kind}", r.stderr)

    def test_refuses_an_expected_case_failed_by_exception(self):
        r = self.check(summary([(1, 5)], [("x", "exception")]), ["x"])
        self.assertEqual(r.returncode, 1)
        self.assertIn("expected fixture mismatches that did not happen: ['x']", r.stderr)

    def test_refuses_a_mismatch_whose_test_was_skipped_or_errored(self):
        for outcome in ("skipped", "error", "xfail", "passed"):
            r = self.check(summary([(1, 5)], [("x", "mismatch", outcome)]), ["x"])
            self.assertEqual(r.returncode, 1, outcome)
            self.assertIn(f"x: mismatch ({outcome})", r.stderr)

    def test_refuses_an_expected_case_failed_without_mismatch(self):
        # An expected id whose failure is an AssertionError the fixture comparison does not back.
        r = self.check(summary([(1, 5)], [("x", "unexplained")]), ["x"])
        self.assertEqual(r.returncode, 1)
        self.assertIn("cases failed without a fixture mismatch: ['x: unexplained (failure)']",
                      r.stderr)

    def test_refuses_a_control_row_with_another_tier(self):
        rows = [Count("Osaka", "state_test", 6, 5, 1, 0, 0, 6, 6, "fail", wrong_tier=1)]
        r = self.check(Summary(rows, [Failure("x", "Osaka", "state_test", "mismatch", "",
                                              "failure", ["state_root"])], []), ["x"])
        self.assertEqual(r.returncode, 1)
        self.assertIn("control rows with results of another tier: ['Osaka state_test 1']",
                      r.stderr)

    def test_refuses_a_control_with_no_rows(self):
        r = self.check(Summary([], [Failure("x", "Osaka", "state_test", "mismatch", "", "failure",
                                            ["state_root"])], []), ["x"])
        self.assertEqual(r.returncode, 1)
        self.assertIn("the control run has no rows", r.stderr)

    def test_refuses_a_control_row_below_its_minimum_or_with_skips(self):
        rows = [Count("Osaka", "state_test", 6, 5, 1, 0, 0, 6, 10, "fail"),
                Count("Cancun", "state_test", 6, 4, 1, 0, 1, 5, 5, "fail")]
        r = self.check(Summary(rows, [Failure("x", "Osaka", "state_test", "mismatch", "",
                                              "failure", ["state_root"])], []), ["x"])
        self.assertEqual(r.returncode, 1)
        self.assertIn("Osaka state_test ran 6 < 10", r.stderr)
        self.assertIn("Cancun state_test skipped 1", r.stderr)

    def test_refuses_empty_expect(self):
        self.assertEqual(self.check(summary([(1, 5)], [("y", "mismatch")]), ["# nothing"]).returncode, 1)

    def test_refuses_a_malformed_summary(self):
        p = self.tmp / "s.json"
        p.write_text(json.dumps({"counts": {}, "failures": ["x"]}))
        e = self.tmp / "e"
        e.write_text("x\n")
        r = run("check_control.py", p, e)
        self.assertEqual(r.returncode, 1)
        self.assertIn("SchemaError", r.stderr)


if __name__ == "__main__":
    unittest.main()

