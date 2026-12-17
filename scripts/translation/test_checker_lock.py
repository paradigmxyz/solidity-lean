"""Negative tests of the external inventory pin. Never run a fake checker."""
import hashlib
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import checker_lock as lock


class CheckerLock(unittest.TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name).resolve()
        for name in ["bin/lean", "Main.lean", *["lib/lean/" + n for n in lock.LIBRARIES],
                     "lib/lean/Init.olean", "packages/Mathlib/Basic.olean",
                     "packages/Certify/Translation/Entry.olean", "packages/Certify/Translation/Cli.olean"]:
            f = self.root / name
            f.parent.mkdir(exist_ok=True, parents=True)
            f.write_bytes(name.encode())
        self.index = self.root / "index.json"
        self.index.write_bytes(lock.canonical(lock.inventory(self.root)))
        self.pin = lock.digest(self.index)
        self.assertEqual(lock.check(self.root, self.pin), self.root)

    def test_mutations_fail_before_exec(self):
        for name in ("bin/lean", "Main.lean", "lib/lean/Init.olean", "packages/Mathlib/Basic.olean"):
            path = self.root / name
            original = path.read_bytes()
            path.write_bytes(original[::-1])
            with patch("subprocess.run") as run, self.assertRaisesRegex(ValueError, "inventory differs"):
                lock.launch(self.root, self.pin, ["verify", "/tmp/example", "a" * 64])
            run.assert_not_called()
            path.write_bytes(original)

    def test_missing_extra_and_shadow(self):
        m = self.root / "packages/Mathlib/Basic.olean"
        m.rename(m.with_suffix(".x"))
        with self.assertRaisesRegex(ValueError, "inventory differs"):
            lock.check(self.root, self.pin)
        m.with_suffix(".x").rename(m)
        (self.root / "packages/Empty").mkdir()
        with self.assertRaisesRegex(ValueError, "inventory differs"):
            lock.check(self.root, self.pin)
        (self.root / "packages/Init.olean").write_bytes(b"shadow")
        with self.assertRaisesRegex(ValueError, "duplicate module"):
            lock.check(self.root, self.pin)

    def test_rehash_same_substitution_in_both_environments(self):
        (self.root / "lib/lean/Init.olean").write_bytes(b"other")
        self.index.write_bytes(lock.canonical(lock.inventory(self.root)))
        changed = hashlib.sha256(self.index.read_bytes()).hexdigest()
        self.assertNotEqual(changed, self.pin)
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, "wrong checker pin"):
                lock.check(self.root, self.pin)

    def test_links_are_not_accepted(self):
        link = self.root / "packages/alias"
        link.symlink_to(self.root / "lib", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "linked directory"):
            lock.check(self.root, self.pin)
        link.unlink()
        os.link(self.root / "bin/lean", link)
        with self.assertRaisesRegex(ValueError, "isolated regular"):
            lock.check(self.root, self.pin)

    def test_search_path_alias_is_not_a_single_root(self):
        with TemporaryDirectory() as outer:
            target = Path(outer).resolve() / "unlisted:checker"
            target.mkdir()
            alias = target.parent / "alias"
            alias.symlink_to(target, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "multiple search paths"):
                lock.absolute(alias)

    def test_no_inherited_search_paths_or_loader(self):
        with patch.dict(os.environ, LEAN_PATH=".", LEAN_SYSROOT="/evil", LD_PRELOAD="/evil"):
            env = lock.lean_env(self.root, [self.root / "packages"])
        self.assertEqual(str(self.root), env["LEAN_SYSROOT"])
        self.assertEqual(str(self.root / "packages"), env["LEAN_PATH"])
        self.assertNotIn("LD_PRELOAD", env)


if __name__ == "__main__":
    unittest.main()
