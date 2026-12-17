#!/usr/bin/env python3
"""Tests of elab-scan.py: python3 -I scripts/refinement/test_elab_scan.py.

Each case builds a workspace, a verbose build log naming its compiled sources and an ALLOW list,
and runs the script. They show what the inventory catches that the cap check cannot (a new
elaboration hook, a changed count, a stale entry) and what it must ignore (comments, strings, the
toolchain and Mathlib's ecosystem).
"""
import os, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SCAN = os.path.join(HERE, "elab-scan.py")
ROOT = "/build/ws"


class Scan(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.ws = os.path.join(self.tmp.name, "ws")
        os.makedirs(self.ws)
        self.compiled = []

    def tearDown(self):
        self.tmp.cleanup()

    def source(self, rel, text, compiled=True):
        path = os.path.join(self.ws, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            f.write(text)
        if compiled:
            self.compiled.append(rel)

    def run_scan(self, allow, *extra, closures=()):
        log = os.path.join(self.tmp.name, "build.log")
        with open(log, "w") as f:
            for rel in self.compiled:
                f.write(f"trace: .> LEAN_PATH=x /tc/bin/lean -M 6000 {ROOT}/{rel} -o {ROOT}/.lake/build/lib/lean/X.olean -i y\n")
        allow_path = os.path.join(self.tmp.name, "allow.tsv")
        with open(allow_path, "w") as f:
            f.write("# path\tkind\tcount\treason\n" + "".join("\t".join(map(str, row)) + "\n" for row in allow))
        return subprocess.run([sys.executable, "-I", SCAN, "--root", ROOT, "--log", log, *extra, allow_path, self.ws, *closures],
                              capture_output=True, text=True)

    def test_reviewed_tree_passes(self):
        self.source("A.lean", "#eval IO.println 1\nelab \"t\" : tactic => pure ()\n")
        self.source("B.lean", "theorem t : True := trivial\n")
        r = self.run_scan([("A.lean", "eval", 1, "prints"), ("A.lean", "elab", 1, "no-op tactic")])
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_new_hook_fails(self):
        # The attack the cap check cannot see: a compile that writes its own olean from #eval.
        self.source("A.lean", "#eval IO.println 1\n")
        self.source("B.lean", "#eval IO.FS.writeFile \".lake/build/lib/lean/B.olean\" \"\"\n")
        r = self.run_scan([("A.lean", "eval", 1, "prints")])
        self.assertEqual(r.returncode, 1)
        self.assertIn("B.lean: 1 eval not in", r.stderr)
        self.assertIn("B.lean: 1 io not in", r.stderr)

    def test_changed_count_fails(self):
        self.source("A.lean", "#eval IO.println 1\n#eval IO.println 2\n")
        r = self.run_scan([("A.lean", "eval", 1, "prints")])
        self.assertEqual(r.returncode, 1)
        self.assertIn("A.lean: 2 eval, but", r.stderr)

    def test_stale_entry_fails(self):
        self.source("A.lean", "theorem t : True := trivial\n")
        r = self.run_scan([("A.lean", "eval", 1, "prints")])
        self.assertEqual(r.returncode, 1)
        self.assertIn("not in the tree any more", r.stderr)

    def test_unreviewed_and_malformed_entries_fail(self):
        self.source("A.lean", "#eval IO.println 1\n")
        r = self.run_scan([("A.lean", "eval", 1, "UNREVIEWED")])
        self.assertEqual(r.returncode, 1)
        self.assertIn("is not reviewed", r.stderr)
        r = self.run_scan([("A.lean", "evil", 1, "prints")])
        self.assertEqual(r.returncode, 1)
        self.assertIn("not path, kind, count and reason", r.stderr)

    def test_comments_strings_and_uncompiled_files_are_ignored(self):
        self.source("A.lean", "-- #eval x\n/- run_cmd /- nested -/ IO.FS.writeFile -/\ndef s := \"#eval unsafe\"\n")
        self.source("Unbuilt.lean", "#eval IO.println 1\n", compiled=False)
        r = self.run_scan([])
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_trusted_packages_are_skipped_and_outside_sources_fail(self):
        self.source(".lake/packages/mathlib/M.lean", "#eval IO.println 1\n")
        self.source(".lake/packages/EthLib/E.lean", "initialize r : IO.Ref Nat ← IO.mkRef 0\n")
        r = self.run_scan([])
        self.assertEqual(r.returncode, 1)
        self.assertNotIn("mathlib", r.stderr)
        self.assertIn(".lake/packages/EthLib/E.lean: 1 initialize not in", r.stderr)
        closure = os.path.join(self.tmp.name, "closure.txt")
        with open(closure, "w") as f:
            f.write("Init.Prelude /tc/src/lean/Init/Prelude.lean\nEvil.M /elsewhere/Evil.lean\n")
        r = self.run_scan([(".lake/packages/EthLib/E.lean", "initialize", 1, "a ref")], "--toolchain", "/tc", closures=[closure])
        self.assertEqual(r.returncode, 1)
        self.assertNotIn("Prelude", r.stderr)
        self.assertIn("/elsewhere/Evil.lean is not a file under", r.stderr)

    def test_write_keeps_matching_reasons(self):
        self.source("A.lean", "#eval IO.println 1\nunsafe def f : Nat := 0\n")
        r = self.run_scan([("A.lean", "eval", 1, "prints"), ("A.lean", "unsafe", 2, "old")], "--write")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout, "A.lean\teval\t1\tprints\nA.lean\tunsafe\t1\tUNREVIEWED\n")


if __name__ == "__main__":
    unittest.main()
