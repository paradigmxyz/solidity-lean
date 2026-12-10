#!/usr/bin/env python3
"""The reviewer's case for scripts/refinement/lean-cap-check.py, with the real Lake 4.35 of this
checkout: a root module built under -KleanMemory=7000 (as CI's SolidCore step builds), then the
Certify step's verbose build under 6000 after removing the top module's outputs (as the step removes
Certify.Main's), so that one module compiles and the other is up to date under the old trace.

Certify.Schema.Sha256 and Certify.Audit.Canon (which imports it) import only Lean, so this needs no
Mathlib build, only the workspace's packages. The 6000 build runs under strace with the check's
whole trace set (TRACE_SET) and its reads raw (RAW_SET), as receipt.sh runs it, and the check
reads that capture (--execve) with the toolchain's lean (lean --print-prefix). Two properties:

- the check never passes while Sha256 was reused from the 7000 build: it was rebuilt under -M 6000,
  or the check refuses it (the replayed compile and its recorded trace show -M 7000);
- Sha256 is rebuilt: the cap is part of its build trace (lakefile.lean: moreLeanArgs), so 6000's
  build does not reuse 7000's.

Each build runs as receipt.sh runs its root builds: under env -i with ROOT_ENV's names only (PATH,
HOME, ELAN_HOME and LEAN_NUM_THREADS when set, UV_USE_IO_URING=0, LANG=C.UTF-8), whatever the
caller's environment holds (a CI runner's GITHUB_* and RUNNER_TEMP among it), and in a fresh
workspace of its own: a temporary directory with this checkout's lakefile.lean, lake-manifest.json,
lean-toolchain and the two modules' sources, and links to its vendor and .lake/packages, so no
output of an earlier build of the checkout (its .lake/build) is there to be read.

Run from the repository, with strace on PATH: python3 -I scripts/refinement/test_lean_cap_rebuild.py
It leaves the checkout as it was."""

import importlib.util
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
CHECKOUT = HERE.parents[1]
WS = pathlib.Path(tempfile.mkdtemp(prefix="lean-cap-rebuild."))
REPO = WS
spec = importlib.util.spec_from_file_location("lean_cap_check", HERE / "lean-cap-check.py")
lcc = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = lcc
spec.loader.exec_module(lcc)

IMPORTED = "Certify.Schema.Sha256"
TOP = "Certify.Audit.Canon"
OLD, CAP = "7000", "6000"


def workspace() -> None:
    """The fresh workspace WS: the checkout's Lake configuration and the two modules' sources,
    with its vendored and fetched packages linked, and no build outputs."""
    for name in ("lakefile.lean", "lake-manifest.json", "lean-toolchain"):
        shutil.copy2(CHECKOUT / name, WS / name)
    for module in (IMPORTED, TOP):
        rel = pathlib.Path(*module.split(".")).with_suffix(".lean")
        (WS / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(CHECKOUT / rel, WS / rel)
    (WS / "vendor").mkdir()
    (WS / ".lake" / "packages").mkdir(parents=True)
    for name in ("vendor", ".lake/packages"):
        for pkg in sorted((CHECKOUT / name).iterdir()):
            unbuilt(pkg, WS / name / pkg.name)


def unbuilt(src: pathlib.Path, dst: pathlib.Path) -> None:
    """DST: the package directory SRC with each entry linked but its .lake/build, so the check, as
    receipt.sh runs it on a workspace whose package outputs it removed, finds no package output an
    earlier build of the checkout made (lake exe cache get's Cache modules among them)."""
    if not src.is_dir() or src.is_symlink():
        dst.symlink_to(src)
        return
    dst.mkdir(parents=True)
    for entry in sorted(src.iterdir()):
        if entry.name != ".lake" or not entry.is_dir() or entry.is_symlink():
            (dst / entry.name).symlink_to(entry)
            continue
        (dst / ".lake").mkdir()
        for sub in sorted(entry.iterdir()):
            if sub.name != "build":
                (dst / ".lake" / sub.name).symlink_to(sub)


def root_env() -> dict[str, str]:
    """ROOT_ENV's names only, as receipt.sh's bounded builds have (env -i)."""
    env = {"PATH": os.environ["PATH"], "HOME": os.environ["HOME"], "UV_USE_IO_URING": "0", "LANG": "C.UTF-8"}
    for name in ("ELAN_HOME", "LEAN_NUM_THREADS"):
        if name in os.environ:
            env[name] = os.environ[name]
    assert set(env) <= lcc.ROOT_ENV, set(env) - lcc.ROOT_ENV
    return env


def source(module: str) -> str:
    return str(REPO.joinpath(*module.split(".")).with_suffix(".lean"))


def lake(*args: str, capture: str | None = None) -> str:
    """Runs lake in the repository, under strace into CAPTURE when given (receipt.sh's flags); its
    output (stdout and stderr), or a failure with it."""
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        raise AssertionError("no lake on PATH: nothing would be tested")
    prefix = []
    if capture is not None:
        strace = shutil.which("strace")
        if strace is None:
            raise AssertionError("no strace on PATH: nothing would be tested")
        prefix = [strace, "-f", "-q", "-e", "signal=none", "-xx", "-y", "-v", "-s", "268435456"]
        prefix += ["-e", "trace=" + ",".join(lcc.TRACE_SET), "-e", "raw=" + ",".join(lcc.RAW_SET), "-o", capture]
    env = root_env()
    p = subprocess.run([*prefix, lake_bin, *args], cwd=REPO, capture_output=True, text=True, env=env)
    out = p.stdout + p.stderr
    if p.returncode != 0:
        raise AssertionError(f"lake {' '.join(args)} failed ({p.returncode}):\n{out[-4000:]}")
    return out


class ReuseUnderAnotherCap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        workspace()
        lake("-R", "build", f"-KleanMemory={OLD}", TOP)
        top = REPO / ".lake" / "build" / "lib" / "lean" / pathlib.Path(*TOP.split("."))
        for f in top.parent.glob(top.name + ".*"):
            f.unlink()
        cls.tmp = tempfile.mkdtemp()
        cls.capture = os.path.join(cls.tmp, "build.strace")
        cls.log = lake("-R", "-v", "build", f"-KleanMemory={CAP}", TOP, capture=cls.capture)
        cls.log_path = os.path.join(cls.tmp, "build.log")
        pathlib.Path(cls.log_path).write_text(cls.log)
        cls.roots, cls.traces, cls.problems = lcc.check(cls.log.splitlines(), CAP, str(REPO))
        ctx = lcc.Context(CAP, str(REPO), lcc.LeanIdentity(lcc.default_lean(str(REPO))))
        cls.captured, ps = lcc.check_captured(cls.roots, cls.traces, [lcc.read_capture(cls.capture, ctx)], CAP, str(REPO))
        cls.problems += ps
        cls.imported = [c for c in cls.roots if os.path.normpath(c.source) == source(IMPORTED)]

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)
        shutil.rmtree(WS)

    def test_log_decoded(self):
        # Both modules are in the log, the top one compiled in this build under the cap.
        self.assertEqual(len(self.imported), 1, self.log)
        top = [c for c in self.roots if os.path.normpath(c.source) == source(TOP)]
        self.assertEqual([(c.ran, c.caps) for c in top], [(True, (CAP,))])

    def test_never_passes_reused(self):
        (c,) = self.imported
        rebuilt = c.ran and c.caps == (CAP,)
        if not rebuilt:
            # Reused from the 7000 build: the check must refuse it, by its replayed compile and trace.
            self.assertFalse(c.ran)
            self.assertIn(f"{c.source}: replayed: compiled in an earlier build with -M {OLD}, not -M {CAP}", self.problems)
            trace = lcc.trace_of_module(IMPORTED, str(REPO))
            self.assertTrue(any(p.startswith(f"{trace}: ") for p in self.problems), self.problems)
        # The script itself, as receipt.sh runs it (every entry of the build directory bound), agrees.
        p = subprocess.run(
            [sys.executable, "-I", str(HERE / "lean-cap-check.py"), "--snapshot", os.path.join(self.tmp, "snap.json"),
             "--execve", self.capture, self.log_path, CAP],
            cwd=REPO,
            capture_output=True,
        )
        self.assertEqual(p.returncode == 0, rebuilt, p.stdout + p.stderr)
        self.assertEqual(self.problems == [], rebuilt, self.problems)

    def test_rebuilt_under_the_cap(self):
        (c,) = self.imported
        self.assertEqual((c.ran, c.caps), (True, (CAP,)), f"{IMPORTED} was reused from the -M {OLD} build")
        self.assertEqual(self.problems, [])
        # Its recorded trace holds the cap it was built under.
        t = lcc.decode_trace(lcc.trace_of_module(IMPORTED, str(REPO)), str(REPO))
        self.assertEqual(t.lean_args, ("-M", CAP))

    def test_captured(self):
        # Both compiles are in the capture with -M CAP, each writing its module's olean.
        olean = lambda m: str(REPO / ".lake" / "build" / "lib" / "lean" / pathlib.Path(*m.split("."))) + ".olean"
        self.assertEqual(
            sorted(os.path.normpath(c.output) for c in self.captured if c.output and os.path.normpath(c.output) in (olean(IMPORTED), olean(TOP))),
            sorted([olean(IMPORTED), olean(TOP)]),
            self.captured,
        )
        self.assertTrue(all(c.caps == (CAP,) for c in self.captured), self.captured)

    def test_package_output_refused(self):
        # The unbuilt packages hide nothing from the check: a package's Lean artifact no compile in
        # the capture wrote, as lake exe cache get leaves its Cache modules, fails the script.
        build = WS / ".lake" / "packages" / "mathlib" / ".lake" / "build"
        self.assertIn(str(build), lcc.dep_builds(str(REPO)))
        planted = build / "lib" / "lean" / "Cache" / "Planted.olean"
        planted.parent.mkdir(parents=True)
        planted.write_bytes(b"planted")
        try:
            p = subprocess.run(
                [sys.executable, "-I", str(HERE / "lean-cap-check.py"), "--snapshot", os.path.join(self.tmp, "planted.json"),
                 "--execve", self.capture, self.log_path, CAP],
                cwd=REPO,
                capture_output=True,
                text=True,
            )
        finally:
            shutil.rmtree(build)
        self.assertNotEqual(p.returncode, 0, p.stdout + p.stderr)
        want = f"{os.path.realpath(planted)}: no toolchain lean the root lake ran to compile that package's module wrote it in place"
        self.assertIn(want, p.stdout + p.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
