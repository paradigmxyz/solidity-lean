#!/usr/bin/env python3
"""Tests of olean-pins.py: python3 -I scripts/refinement/test_olean_pins.py.

Each case builds a workspace with a lake-manifest.json naming a git package and a path package
(as vendor/evmyul is) and module files in each library, and runs the script. They show that the
pins cover the path packages' libraries, that a pin list without one of their modules, a build at
another path or other bytes are refused, and that a library the manifest does not name is never
left out silently, and that a required module (--require) missing from the build or the pins is
refused.
"""
import json, os, re, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
PINS = os.path.join(HERE, "olean-pins.py")
# plan.py read_pins's pin line: every line emit prints must be one.
PLAN_LINE = re.compile(r"([0-9a-f]{64})  ([A-Za-z0-9_./«»'!?-]+)")


class Pins(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.ws = os.path.realpath(os.path.join(self.tmp.name, "ws"))
        os.makedirs(self.ws)
        self.manifest([("git", "pkg", None), ("path", "evmyul", "vendor/evmyul")])
        self.file(".lake/build/lib/lean/Root.olean")
        self.file(".lake/build/lib/lean/Root.ir")
        self.file(".lake/build/lib/lean/Root/Sub.olean.private")
        self.file(".lake/packages/pkg/.lake/build/lib/lean/Pkg.olean")
        self.file("vendor/evmyul/.lake/build/lib/lean/EvmYul.olean")
        self.file("vendor/evmyul/.lake/build/lib/lean/EvmYul/Wheels.olean.server")
        # Not a module file: never pinned.
        self.file(".lake/build/lib/lean/Root.ilean")

    def tearDown(self):
        self.tmp.cleanup()

    def manifest(self, pkgs):
        packages = [{"type": t, "name": n, **({"dir": d} if d else {})} for t, n, d in pkgs]
        with open(os.path.join(self.ws, "lake-manifest.json"), "w") as f:
            json.dump({"packagesDir": ".lake/packages", "packages": packages}, f)

    def file(self, rel, body=None):
        path = os.path.join(self.ws, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            f.write(body if body is not None else rel)

    def run_pins(self, *args):
        return subprocess.run([sys.executable, "-I", PINS, *args], capture_output=True, text=True)

    def emit(self):
        r = self.run_pins("emit", self.ws)
        self.assertEqual(r.returncode, 0, r.stderr)
        path = os.path.join(self.tmp.name, "pins.txt")
        with open(path, "w") as f:
            f.write(r.stdout)
        return path, r.stdout.splitlines()

    def check(self, pins, ws=None, workspace=None, *rest):
        return self.run_pins("check", pins, ws or self.ws, "--workspace", workspace or self.ws, *rest)

    def test_emit_covers_path_packages(self):
        _, lines = self.emit()
        names = [PLAN_LINE.fullmatch(ln)[2] for ln in lines]
        self.assertEqual(names, sorted(names, key=os.fsencode))
        self.assertEqual(set(names), {"EvmYul.olean", "EvmYul/Wheels.olean.server", "Pkg.olean",
                                      "Root.ir", "Root.olean", "Root/Sub.olean.private"})

    def test_check_accepts_own_pins(self):
        pins, _ = self.emit()
        r = self.check(pins)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("the 6 module files", r.stdout)

    def test_check_refuses_pins_without_path_packages(self):
        # The r27 pins: plan.py pins over the root's library and those under .lake/packages only.
        pins, lines = self.emit()
        with open(pins, "w") as f:
            f.write("".join(ln + "\n" for ln in lines if "EvmYul" not in ln))
        r = self.check(pins)
        self.assertEqual(r.returncode, 1)
        self.assertIn("2 module files of the build the pins lack:", r.stderr)
        self.assertIn("EvmYul/Wheels.olean.server", r.stderr)

    def test_check_refuses_another_path(self):
        pins, _ = self.emit()
        r = self.check(pins, workspace="/tmp/solidity-lean-ws")
        self.assertEqual(r.returncode, 1)
        self.assertIn("not /tmp/solidity-lean-ws, the path the pinned build ran at", r.stderr)

    def test_check_refuses_other_bytes(self):
        pins, _ = self.emit()
        # The same module built at another path: the embedded path differs.
        self.file("vendor/evmyul/.lake/build/lib/lean/EvmYul.olean", "built at /home/other/ws")
        r = self.check(pins)
        self.assertEqual(r.returncode, 1)
        self.assertIn("1 module files with other bytes than the pins':\n  EvmYul.olean", r.stderr)

    def test_check_refuses_missing_file(self):
        pins, _ = self.emit()
        os.remove(os.path.join(self.ws, ".lake/packages/pkg/.lake/build/lib/lean/Pkg.olean"))
        r = self.check(pins)
        self.assertEqual(r.returncode, 1)
        self.assertIn("1 pinned module files the build lacks:\n  Pkg.olean", r.stderr)

    def test_emit_refuses_unnamed_library(self):
        self.file("vendor/other/.lake/build/lib/lean/Other.olean")
        r = self.run_pins("emit", self.ws)
        self.assertEqual(r.returncode, 1)
        self.assertEqual(r.stdout, "")
        self.assertIn("vendor/other/.lake/build/lib/lean: a library neither the root's nor a package", r.stderr)

    def test_emit_refuses_module_in_two_libraries(self):
        self.file("vendor/evmyul/.lake/build/lib/lean/Pkg.olean")
        r = self.run_pins("emit", self.ws)
        self.assertEqual(r.returncode, 1)
        self.assertEqual(r.stdout, "")
        self.assertIn("Pkg.olean: in two libraries", r.stderr)

    def test_check_refuses_bad_pin_line(self):
        pins, lines = self.emit()
        with open(pins, "w") as f:
            f.write("# workspace /tmp/solidity-lean-ws\n" + "".join(ln + "\n" for ln in lines))
        r = self.check(pins)
        self.assertEqual(r.returncode, 1)
        self.assertIn("bad pin line", r.stderr)


    def test_required_module_present(self):
        self.file(".lake/build/lib/lean/Root/Post.olean")
        r = self.run_pins("emit", self.ws, "--require", "Root.Post")
        self.assertEqual(r.returncode, 0, r.stderr)
        pins, _ = self.emit()
        r = self.check(pins, None, None, "--require", "Root.Post", "--require", "Root")
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_emit_refuses_build_without_required_module(self):
        r = self.run_pins("emit", self.ws, "--require", "Root.Post")
        self.assertEqual(r.returncode, 1)
        self.assertEqual(r.stdout, "")
        self.assertIn("Root.Post: a required module the build lacks", r.stderr)

    def test_check_refuses_pins_without_required_module(self):
        # The build skipped the module too, so the files match the pins: the requirement refuses.
        pins, _ = self.emit()
        self.assertEqual(self.check(pins).returncode, 0)
        r = self.check(pins, None, None, "--require", "Root.Post")
        self.assertEqual(r.returncode, 1)
        self.assertIn("Root.Post: a required module the pins lack", r.stderr)

    def test_bad_require_arguments(self):
        pins, _ = self.emit()
        for rest in (["--require"], ["--require", "Root/Post"], ["--other", "Root"]):
            self.assertEqual(self.check(pins, None, None, *rest).returncode, 2, rest)
            self.assertEqual(self.run_pins("emit", self.ws, *rest).returncode, 2, rest)


if __name__ == "__main__":
    unittest.main()
