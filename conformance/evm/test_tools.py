"""Refusing controls for the conformance scripts: each refusal they make is shown to bite.

    python3 -m unittest conformance/evm/test_tools.py

Needs only Python 3.11 and git; the refusals that need EthLib's bindings are in
check_refusals.sh, which CI runs after the build.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
REV = "2cd5d14a6a2f6fd22ef6b68423e45cfa3a21001a"


def run(script, *args, cwd=None):
    return subprocess.run([sys.executable, "-I", str(HERE / script), *map(str, args)],
                          capture_output=True, text=True, cwd=cwd)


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
        (r / "lean-toolchain").write_text((toolchain or (REPO / "lean-toolchain").read_text()))
        return r

    def ethlib(self, toolchain=None, archive=None):
        e = self.tmp / "ethlib"
        (e / "tests").mkdir(parents=True)
        git(e, "init", "-q")
        (e / "lean-toolchain").write_text(toolchain or (REPO / "lean-toolchain").read_text())
        import tomllib
        pins = tomllib.loads((HERE / "pins.toml").read_text())["fixtures"]
        a = {"url": pins["url"], "size": pins["size"], "sha256": pins["sha256"], **(archive or {})}
        name = pins["archive"]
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


def push(n):
    return f"{0x5F + n:02x}" + "00" * n


class Select(Tmp):
    """select_cases.py keeps a case only when all its opcodes are certified, and refuses empty runs."""

    def fixtures(self, codes):
        root = self.tmp / "fx"
        (root / "fixtures/.meta").mkdir(parents=True)
        (root / "fixtures/state_tests").mkdir(parents=True)
        index, data = [], {}
        for i, code in enumerate(codes):
            cid = f"t[fork_Osaka-state_test-{i}]"
            index.append({"id": cid, "fork": "Osaka", "format": "state_test",
                          "json_path": "state_tests/a.json"})
            data[cid] = {"pre": {"0xaa": {"code": "0x" + code}},
                         "transaction": {"to": "0xaa", "data": ["0x"]},
                         "post": {"Osaka": [{"indexes": {"data": 0}}]}}
        (root / "fixtures/.meta/index.json").write_text(json.dumps({"test_cases": index}))
        (root / "fixtures/state_tests/a.json").write_text(json.dumps(data))
        return root

    def opcodes(self, names):
        p = self.tmp / "ops.json"
        p.write_text(json.dumps({"opcodes": {n: {"byte": b} for n, b in names.items()}}))
        return p

    def select(self, root, ops, tier="certified", forks="Osaka"):
        out = self.tmp / "out.jsonl"
        r = run("select_cases.py", root, ops, out, "--forks", forks, "--tier", tier)
        rows = [json.loads(line) for line in out.read_text().splitlines()] if out.exists() else []
        return r, rows

    def test_keeps_only_certified_opcodes(self):
        # ADD; SELFBALANCE; PUSH1 whose argument is 0x47 (SELFBALANCE), which is not an opcode.
        root = self.fixtures(["6001600101", "47", "6047"])
        r, rows = self.select(root, self.opcodes({"ADD": "0x01", "PUSH1": "0x60"}))
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual([x["id"] for x in rows],
                         ["t[fork_Osaka-state_test-0]", "t[fork_Osaka-state_test-2]"])

    def test_all_keeps_everything(self):
        root = self.fixtures(["47", ""])
        r, rows = self.select(root, self.opcodes({"ADD": "0x01"}), tier="all")
        self.assertEqual(len(rows), 2)

    def test_refuses_case_without_code_in_certified(self):
        root = self.fixtures([""])
        r, rows = self.select(root, self.opcodes({"ADD": "0x01"}))
        self.assertEqual((r.returncode, rows), (1, []))

    def test_refuses_no_opcodes(self):
        r, _ = self.select(self.fixtures(["01"]), self.opcodes({}))
        self.assertEqual(r.returncode, 1)
        self.assertIn("lists no opcode", r.stderr)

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
    body = []
    for name, fork, result in cases:
        props = (f'<properties><property name="fork" value="{fork}"/>'
                 f'<property name="format" value="state_test"/></properties>') if fork else ""
        inner = {"passed": "", "failed": "<failure message='x'/>",
                 "skipped": "<skipped type='pytest.skip' message='x'/>",
                 "xfail": "<skipped type='pytest.xfail' message='x'/>"}[result]
        body.append(f'<testcase classname="m" name="{name}">{props}{inner}</testcase>')
    path.write_text(f'<testsuites><testsuite>{"".join(body)}</testsuite></testsuites>')
    return path


class Summarize(Tmp):
    """summarize.py fails a run with any failure, skip, or case it was not asked for."""

    def summarize(self, cases, expect=None):
        args = [self.tmp / "s.json", junit(self.tmp / "j.xml", cases)]
        if expect is not None:
            e = self.tmp / "e.jsonl"
            e.write_text("".join(json.dumps({"id": i}) + "\n" for i in expect))
            args += ["--expect", e]
        return run("summarize.py", *args)

    def test_passes_a_clean_run(self):
        r = self.summarize([("test_case[a]", "Osaka", "passed"), ("test_case[b]", "Osaka", "xfail")],
                           expect=["a", "b"])
        self.assertEqual(r.returncode, 0, r.stdout)
        self.assertIn("| Osaka | state_test | 2 | 1 | 0 | 1 | 0 |", r.stdout)

    def test_refuses_a_failure(self):
        self.assertEqual(self.summarize([("test_case[a]", "Osaka", "failed")]).returncode, 1)

    def test_refuses_a_skip(self):
        self.assertEqual(self.summarize([("test_case[a]", "Osaka", "skipped")]).returncode, 1)

    def test_refuses_a_failed_module_check(self):
        r = self.summarize([("test_case[a]", "Osaka", "passed"), ("test_stale", None, "failed")])
        self.assertEqual(r.returncode, 1)

    def test_refuses_a_missing_case(self):
        r = self.summarize([("test_case[a]", "Osaka", "passed")], expect=["a", "b"])
        self.assertEqual(r.returncode, 1)
        self.assertIn("missing ['b']", r.stdout)

    def test_refuses_no_case(self):
        self.assertEqual(self.summarize([]).returncode, 1)


class CheckControl(Tmp):
    """check_control.py accepts a control only when it fails the expected cases and passes others."""

    def check(self, failed, passed, failures, expect):
        s = self.tmp / "s.json"
        s.write_text(json.dumps({"counts": {"Osaka state_test": {"failed": failed, "passed": passed}},
                                 "failures": failures}))
        e = self.tmp / "e"
        e.write_text("\n".join(expect) + "\n")
        return run("check_control.py", s, e)

    def test_accepts(self):
        self.assertEqual(self.check(1, 5, ["Osaka state_test test_case[x]: failed"], ["x"]).returncode, 0)

    def test_refuses_no_failure(self):
        self.assertEqual(self.check(0, 5, [], ["x"]).returncode, 1)

    def test_refuses_all_broken(self):
        self.assertEqual(self.check(5, 0, ["x"], ["x"]).returncode, 1)

    def test_refuses_other_failures(self):
        self.assertEqual(self.check(1, 5, ["y"], ["x"]).returncode, 1)

    def test_refuses_empty_expect(self):
        self.assertEqual(self.check(1, 5, ["y"], ["# nothing"]).returncode, 1)


if __name__ == "__main__":
    unittest.main()
