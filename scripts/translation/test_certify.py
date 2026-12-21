"""Protocol and failure tests only. No Lean, compiler or shell process is launched."""

from contextlib import redirect_stderr
import io
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import certify as cli


class Runner(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.out = root / "result"
        self.source = root / "x; echo $(not-a-command).sol"
        self.source.write_bytes(b"source")
        self.args = [str(self.source), "--out", str(self.out), "--contract", "X"]
        env = patch.dict(os.environ, SOLAR_CERTIFY="/bin/true", SOLAR="/bin/true",
                         SOLC="/bin/true", LEAN="/bin/true", LEAN_PATH=str(root / "lib"), clear=True)
        env.start()
        self.addCleanup(env.stop)
        mock = patch.object(subprocess, "run")
        self.child = mock.start()
        self.addCleanup(mock.stop)

    def report(self, verify=False, mode="compile", refuted=False):
        sha = "a" * 64
        subject = dict(contract="X", request=sha, source=cli.digest(b"source"), source_closure=sha,
                       compiler_binary=cli.digest(Path("/bin/true").read_bytes()), tree_clean=True,
                       compiler_commit="b" * 40, runtime=cli.digest(b"\x00\xff"), bytes=2, rows=1,
                       gas_bound=100, selectors=1, optimization="gas", evm_version="osaka",
                       statement=sha, creation=None)
        ref = dict(file=f"objects/{sha}/certify_request.json", sha256=sha)
        if mode == "creation":
            subject.update(creation={"arguments": ["3", "8"]}, source_reader="G1",
                           policy={"source_sha256": subject["source"]})
            ref.update(sourceText=True)
        if refuted:
            ref["violation"] = subject["counterexample"] = {
                "index": 0,
                "input": {"args": ["1"], "storage": [], "sender": "8192", "value": "0", "selector": 42},
                "result": {"blocks": 2, "reserve": "100", "success": True, "output": [],
                           "logs": [], "slots": [["0", "2"]]},
            }
        leaf = dict(subject=subject, arguments=["-Ogas"], final=f"Translation.r{sha}.final", stages=[{}])
        body = dict(axioms=cli.AXIOMS, constants=6, proofs=2, trusted_theorem_skips=0, leaves=[leaf])
        pin = cli.digest(cli.compact([ref]) + b"\n")
        store = dict(proof_sha256=sha, verified_store=verify, inputs_sha256=pin, manifest_sha256=sha, final_olean_sha256=sha)
        request = subject.copy()
        if mode == "compile" and not verify and not refuted:
            request["runtime_hex"] = "00ff"
        replay = (f"STATEMENT_SHA256 {sha}\n"
                  "COMPANION Translation.Batch.satisfiable : Translation.Batch.Satisfiable\n"
                  "CLOSURE 6 constants, 6 groups\n"
                  "AXIOMS [Classical.choice, Quot.sound, propext]\n"
                  "SHARD 0 1 2 theorem proofs to check\n"
                  "REPLAYED 6 constants, 2 theorem proofs, of the closure of Translation.Batch.final "
                  "(shard 0 of 1)\n")
        return dict(ok=not refuted, result="policy_refuted" if refuted else "translation_replayed",
                    requests=[request], store=store, replay=replay, constants=6, proofs=2, scope="test",
                    binding=dict(body=body, sha256=cli.digest(cli.compact(body))), lean="4.35.0")

    @staticmethod
    def response(report, code=0):
        return subprocess.CompletedProcess([], code, cli.compact(report))

    def test_compile_then_fresh_verify(self):
        r, v = self.report(), self.report(True)
        self.child.side_effect = [self.response(r), self.response(v)]
        options = ["--", "-Ogas", "--evm-version", "osaka"]
        answer = cli.main(self.args + options)
        record, verify = self.child.call_args_list
        self.assertEqual(record.args[0][-7:], [str(self.source), "--contract", "X", *options])
        self.assertFalse(record.kwargs.get("shell"))
        self.assertTrue(answer["ok"])
        self.assertEqual(verify.args[0][-3:], ["verify", str(self.out / "store"), r["store"]["inputs_sha256"]])
        self.assertEqual((self.out / "runtime.bin").read_bytes(), b"\x00\xff")
        with self.assertRaises(FileExistsError):
            cli.main(self.args)
        self.assertEqual(self.child.call_count, 2)

    def test_refutation_requires_replay(self):
        self.child.side_effect = [self.response(self.report(v, "creation", True), 3) for v in (False, True)]
        result = cli.main(self.args + ["--creation", "3,8", "--from-source"])
        self.assertEqual(result["result"], "policy_refuted")
        self.assertFalse(result["ok"])
        self.assertIn("counterexample", result)
        self.assertEqual(self.child.call_count, 2)
        self.assertFalse((self.out / "runtime.bin").exists())

    def test_proof_only(self):
        self.child.side_effect = [self.response(self.report(v, "translate")) for v in (False, True)]
        self.assertTrue(cli.main(self.args + ["--translate"])["ok"])
        self.assertFalse((self.out / "runtime.bin").exists())

    def test_wrong_replay_does_not_release_runtime(self):
        v = self.report(True)
        v["store"]["manifest_sha256"] = "b" * 64
        self.child.side_effect = [self.response(self.report()), self.response(v)]
        with self.assertRaisesRegex(ValueError, "differs from record"):
            cli.main(self.args)
        self.assertFalse((self.out / "record.json").exists())
        self.assertFalse((self.out / "runtime.bin").exists())

    def test_no_fallback(self):
        self.child.return_value = self.response(dict(ok=False, error="unsupported"), 1)
        with self.assertRaisesRegex(ValueError, "unsupported"):
            cli.main(self.args + ["--from-source"])
        self.assertEqual(self.child.call_count, 1)
        self.assertFalse((self.out / "runtime.bin").exists())

    def test_refuse_malformed_reports(self):
        for field, bad in [("replay", "REPLAYED"), ("ok", False), ("ok", 1),
                           ("result", "PREPARED"), ("proofs", 0)]:
            with self.subTest(field=field, bad=bad), self.assertRaises(ValueError):
                cli.check_report(dict(self.report(True), **{field: bad}), 0, verifying=True)
        for field, bad in [("trusted_theorem_skips", 1), ("axioms", ["sorryAx"])]:
            v = self.report(True)
            v["binding"]["body"][field] = bad
            v["binding"]["sha256"] = cli.digest(cli.compact(v["binding"]["body"]))
            with self.assertRaisesRegex(ValueError, "axioms or trusted skips"):
                cli.check_report(v, 0, verifying=True)
        r = self.report()
        r["requests"][0]["runtime_hex"] = "00fe"
        with self.assertRaisesRegex(ValueError, "incorrect runtime"):
            cli.check_report(r, 0, verifying=False, compile_bytes=True)
        with self.assertRaises(ValueError):
            cli.check_report(self.report(True), 3, verifying=True)
        with self.assertRaises(ValueError):
            cli.check_report(self.report(True, "creation", True), 0, verifying=True)

    def test_pin_required_and_checked(self):
        args = ["verify", str(self.source.parent / "store")]
        Path(args[1]).mkdir()
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            cli.main(args)
        with self.assertRaisesRegex(ValueError, "external"):
            cli.main(args + ["invalid"])
        self.child.assert_not_called()
        self.child.return_value = self.response(self.report(True))
        with self.assertRaisesRegex(ValueError, "different inputs"):
            cli.main(args + ["0" * 64])

    def test_no_store_imports_or_search_path_fallback(self):
        for path in [".", str(self.out), str(self.out / "store" / "lib"), "/opt/lib:"]:
            with patch.dict(os.environ, LEAN_PATH=path), self.assertRaisesRegex(ValueError, "LEAN_PATH"):
                cli.main(self.args)
        del os.environ["LEAN"]
        with self.assertRaisesRegex(ValueError, "LEAN_PATH"):
            cli.main(self.args)
        del os.environ["LEAN_PATH"]
        self.assertEqual(cli.checker(self.out / "store")[:3], ["lake", "env", "lean"])
        self.child.assert_not_called()

    def test_pinned_launcher_has_no_fallback(self):
        path = self.out.parent / "capsule"
        path.mkdir()
        with patch.dict(os.environ, TRANSLATION_CHECKER=str(path)):
            with self.assertRaisesRegex(ValueError, "external checker pin"):
                cli.main(self.args)
            os.environ["TRANSLATION_CHECKER_SHA256"] = "b" * 64
            cmd = cli.checker(self.out / "store")
            self.assertEqual(cmd[-3:], ["run", str(path), "b" * 64])
            with self.assertRaisesRegex(ValueError, "overlapping"):
                cli.checker(path / "bad-store")
        self.child.assert_not_called()

    def test_explicit_checker_does_not_follow_ambient_sysroot(self):
        self.child.return_value = self.response(self.report(True))
        with patch.dict(os.environ, LEAN_SYSROOT="/evil"):
            cli.run(["/bin/true"], "verify", "/store", "0" * 64)
        self.assertEqual(self.child.call_args.kwargs["env"]["LEAN_SYSROOT"],
                         str(Path("/bin/true").resolve().parent.parent))

    def test_policy_cannot_disappear(self):
        self.child.return_value = self.response(self.report())
        with self.assertRaisesRegex(ValueError, "missing or wrong policy"):
            cli.main(self.args + ["--policy", str(self.source)])
        self.assertEqual(self.child.call_count, 1)
        self.assertFalse((self.out / "runtime.bin").exists())

    def test_negative_shape(self):
        with self.assertRaisesRegex(ValueError, "invalid call witness"):
            cli.validate_witness({"index": 0, "input": {}, "result": {}}, None)
        w = self.report(True, "creation", True)["requests"][0]["counterexample"]
        for slots in ([[str(2**256), "0"]], [["0", "1"], ["0", "2"]], [["01", "0"]]):
            w["input"]["storage"] = slots
            with self.assertRaisesRegex(ValueError, "slot"):
                cli.validate_witness(w, None)
        cli.validate_witness({"creation": {"clause": "invariant", "storage": [["1", "3"]]}}, True)
        with self.assertRaisesRegex(ValueError, "constructor"):
            cli.validate_witness({"creation": {"clause": "invariant", "storage": []}}, None)

    def test_reject_ambiguous_requests(self):
        for extra in [["--from-source", "--policy", "p"], ["--creation", "-", "--translate"],
                      ["--contract", "Y"], ["--from-source", "--from-source"], ["--from"]]:
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                cli.main(self.args + extra)
        self.child.assert_not_called()


if __name__ == "__main__":
    unittest.main()
