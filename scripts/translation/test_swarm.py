"""Fail-closed tests of the trusted coordinator. No checker subprocess is started."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import swarm


class Coordinator(unittest.TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name).resolve()
        self.plan = self.root / "plan.json"
        self.inbox = self.root / "inbox"
        self.out = self.root / "checked"
        self.docs = []
        for i in range(2):
            req = str(i) * 64
            draft = self.inbox / str(i)
            (draft / "objects").mkdir(parents=True)
            ref = dict(file=f"objects/{req}/certify_request.json", sha256=req, sourceText=True)
            (draft / "inputs.json").write_bytes(swarm.c.compact([ref]) + b"\n")
            (draft / "Proof.json").write_bytes(bytes([i]))
            self.docs.append(dict(request=req, sourceText=True, proof_sha256=swarm.c.digest(bytes([i]))))
        self.bundle = dict(format="translation-pool/1", checker_sha256="c" * 64, jobs=self.docs)
        env = patch.dict(os.environ, TRANSLATION_CHECKER=str(self.root / "checker"),
                         TRANSLATION_CHECKER_SHA256="c" * 64, clear=True)
        env.start()
        self.addCleanup(env.stop)

    def parse(self):
        self.plan.write_text(json.dumps(self.bundle))
        return swarm.load_plan(self.plan, swarm.c.file_digest(self.plan))

    def test_exact_order(self):
        jobs = self.parse()
        todo, verify = swarm.collect(self.inbox, self.out, jobs)
        self.assertEqual(todo[0], "resume")
        self.assertEqual(verify[0], "verify")
        self.assertEqual(len(todo), 9)
        self.assertEqual(len(verify), 5)
        for i in range(2):
            self.assertEqual(todo[1 + 4*i:5 + 4*i],
                             [str(self.inbox / str(i)), jobs[i]["inputs_sha256"],
                              jobs[i]["proof_sha256"], str(self.out / str(i))])
            self.assertEqual(verify[1 + 2*i:3 + 2*i], [str(self.out / str(i)), jobs[i]["inputs_sha256"]])

    def test_immutable_plan_and_checker(self):
        self.parse()
        with self.assertRaisesRegex(ValueError, "separately pinned"):
            swarm.load_plan(self.plan, "e" * 64)
        with patch.dict(os.environ, TRANSLATION_CHECKER_SHA256="d" * 64):
            with self.assertRaisesRegex(ValueError, "approved checker"):
                self.parse()
        self.docs.append(self.docs[0])
        with self.assertRaisesRegex(ValueError, "duplicate job"):
            self.parse()

    def test_wrong_mode_or_tape(self):
        self.docs[1]["sourceText"] = False
        with self.assertRaisesRegex(ValueError, "different inputs"):
            swarm.collect(self.inbox, self.out, self.parse())
        self.docs[1]["sourceText"] = True
        (self.inbox / "1/Proof.json").write_bytes(b"x")
        with self.assertRaisesRegex(ValueError, "different Proof"):
            swarm.collect(self.inbox, self.out, self.parse())

    def test_wrong_set_or_order(self):
        with self.assertRaisesRegex(ValueError, "wrong proposal set"):
            swarm.collect(self.inbox, self.out, self.parse()[:1])
        with self.assertRaisesRegex(ValueError, "different inputs"):
            swarm.collect(self.inbox, self.out, self.parse()[::-1])

    def test_overlap_links_and_unexpected_modules(self):
        jobs = self.parse()
        with self.assertRaisesRegex(ValueError, "overlapping"):
            swarm.collect(self.inbox, self.inbox / "0/new", jobs)
        bad = self.inbox / "0/objects/alias"
        bad.symlink_to(self.root)
        with self.assertRaisesRegex(ValueError, "linked proposal"):
            swarm.collect(self.inbox, self.out, jobs)
        bad.unlink()
        os.link(self.inbox / "0/Proof.json", bad)
        with self.assertRaisesRegex(ValueError, "isolated regular file"):
            swarm.collect(self.inbox, self.out, jobs)
        bad.unlink()
        (self.inbox / "1/Final.olean").touch()
        with self.assertRaisesRegex(ValueError, "not a receipt"):
            swarm.collect(self.inbox, self.out, jobs)

    def test_budget(self):
        for name in ("MAX_BYTES", "MAX_FILES"):
            with patch.object(swarm, name, 1), self.assertRaises(ValueError):
                swarm.collect(self.inbox, self.out, self.parse())

    def test_incomplete_group_and_accounting(self):
        jobs = self.parse()
        good = dict(ok=True, result="translations_replayed", proofs_checked=15, shared_proofs=5,
                    stores=[dict(proofs=10)] * 2)
        with self.assertRaisesRegex(ValueError, "accounting"):
            swarm.inspect(dict(good, proofs_checked=14), 0, jobs, True)
        with self.assertRaisesRegex(ValueError, "verdict"):
            swarm.inspect(dict(good, result="proposal_only"), 0, jobs, True)
        with self.assertRaisesRegex(ValueError, "cohort exit"):
            swarm.inspect(good, 3, jobs, True)


if __name__ == "__main__":
    unittest.main()
