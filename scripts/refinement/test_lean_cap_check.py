#!/usr/bin/env python3
"""scripts/refinement/lean-cap-check.py on lines of Lake 4.35's `lake -v build` log and the trace files it
writes (the shapes below are copied from them): a capped root compile passes, an uncapped or otherwise
capped one fails, whether it ran or was replayed from an earlier build (a module reused from a build
under another cap), a root module whose recorded trace lacks the cap fails, a log in which no root
compile ran fails, and dependencies' compiles and other programs are not the root's (CapCheck).
CapturedArgv gives the check strace captures in receipt.sh's form (the shapes copied from strace
6.8 with -f -xx -y -v): a compile's exact argv decides, Lean runs by a copy, an execveat, a memfd, a
deleted file or /proc/self/fd, modes other than a compile or --run (--stdin, --server, ...), writes
and renames of root artifacts by any other process (an overwrite after the capped build among
them), writes into --out, the refused calls, a thread's exec, an incomplete capture, --redact and
--snapshot. Round13 gives the attacks of review round 13, each one a capture the previous checker
passed (OLD_CHECKER=PATH runs them against it too, to show that): a directory swapped below a zone,
renames and opens through /proc/self/cwd, an olean whose bytes differ from what the capped compile
wrote, a renamed copy of Lean running `-M0 --run` by execve and execveat, the dynamic loader and a
script, and LAKE_CACHE_KEY in a redacted capture. Round14 gives review round 14's
(OLD14_CHECKER=PATH runs them against round 14's checker, which passes each): a second capped Lean
putting its olean over the logged compile's, bin and ir files written by other programs, the dynamic
loader under another name, a root lake environment receipt.sh's env -i does not pass, and the sealed
copy consumers read; and the toolchain's own clang and ld.lld writing objects and binaries. Byte
binding is tested throughout: writes() puts the bytes it traces on disk. Round15 gives review round
15's (OLD15_CHECKER=PATH runs them against round 15's checker, which passes each): a binary linked
otherwise than from its response file, a sealed copy moved aside through a directory the build's
user owns, and a binary forged in the build and its snapshot alike, which --relink refuses; and the
files the check binds against the snapshot, the sealed tree, its ancestors and --relink's refusals.
Round16 gives what round 16's first receipt found (OLD16_CHECKER=PATH: that checker must refuse
it): clang filling in an object's header by seeking back, which the check follows through lseek
and credits only over the zeros it wrote first.
Round17 gives round 16's review (OLD17_CHECKER=PATH: that checker passes each): a package's static
library a root binary links that no captured llvm-ar wrote, or whose members are no objects of its
package put in place, and extern objects that only the system's assembler under the system's cc,
both run as themselves, may write.
Round18 gives round 17's review (OLD18_CHECKER=PATH: that checker passes each refused capture): an
extern object swapped between the assembler's writes and llvm-ar's read, which each library member
must now match as the assembler wrote it, through its seeks, its raw reads and zeroed holes.
Round19 gives round 18's review (OLD18_CHECKER=PATH: that checker passes each refused capture):
package Lean artifacts no package compile of the root lake wrote, and the kernel replay's plan.
Round20 gives round 19's review (OLD19_CHECKER, OLD19_AXIOM_CLOSURE and OLD19_AXIOM_AUDIT=PATH:
round 19's checker, axiom-closure.py and axiom-audit.sh pass each refused case): a dotted olean
the replay plan flattened, a package shared library whose bytes nothing bound or a --setup
plugin outside the toolchain and the bound libraries, and an axiom pass that ran PATH's Lean,
ignored its exit and accepted a log that says nothing.
Round21 gives round 19's receipt (OLD20_CHECKER=PATH: round 19's checker refuses each passing
case): the shared libraries a real build links and loads, bound by their single writer and by
linking each again from its sealed response file.
Round22 gives round 20's receipt (OLD21_CHECKER=PATH: round 20's checker refuses the passing
case): ld.lld's worker threads ended by its exit in an exclusive create strace never finished.
Round23 gives round 21's review (OLD22_CHECKER=PATH: round 21's checker passes each refused case):
an olean whose module name leanchecker would read as an option (--silent.olean), and relink inputs
outside the seal (a toolchain path through '..', a bare -l the linker finds in the system's
libraries); and the toolchain root itself as a relink argument (--sysroot), which must pass.
Round24 gives round 22's receipt (OLD23_CHECKER=PATH: round 22's checker refuses the passing
case): a failed read, on a descriptor number the root lake had written a response file through,
by a lake thread that reads the pipe the number now names; and an ld.lld worker's exclusive
create that strace shows resumed with no return (= ?) before the thread's exit.
Round25 gives round 22's fifth receipt (OLD24_CHECKER=PATH: the checker that receipt ran refuses
the passing case): ld.lld's worker threads ended by its exit in a symlink whose path strace shows
as NULL, one of them resumed with no return.
Round26 gives round 22's review (OLD25_CHECKER=PATH: round 22's checker passes each refused case
or lacks the mode): a replay plan and a sealed tree written through a link another user put at
the output (each is now made new, O_EXCL and O_NOFOLLOW, or written to standard output for root
to keep); the sources' search path derived from the compiles in the build's logs (--src-path)
instead of by running Lake on the build's output; and a relink whose linker script INCLUDEs a file
outside the seal, which ld.lld's --trace never reports (the relink now runs under bwrap, where
nothing outside the seal is there to read).
scripts/refinement/test_lean_cap_rebuild.py runs the reviewer's case with the real Lake.
Run: python3 -I scripts/refinement/test_lean_cap_check.py"""

import atexit
import gzip
import hashlib
import importlib.util
import json
import os
import pathlib
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("lean_cap_check", HERE / "lean-cap-check.py")
lcc = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = lcc
spec.loader.exec_module(lcc)

# A toolchain for the captures: the checker reads what each exec ran, so lean and lake are files.
TOOLCHAIN = tempfile.mkdtemp()
atexit.register(shutil.rmtree, TOOLCHAIN)
LEAN = f"{TOOLCHAIN}/toolchains/leanprover--lean4---v4.35.0/bin/lean"
LAKE = f"{TOOLCHAIN}/toolchains/leanprover--lean4---v4.35.0/bin/lake"
os.makedirs(os.path.dirname(LEAN))
CLANG = f"{TOOLCHAIN}/toolchains/leanprover--lean4---v4.35.0/bin/clang"
LLD = f"{TOOLCHAIN}/toolchains/leanprover--lean4---v4.35.0/bin/ld.lld"
pathlib.Path(LEAN).write_text("a lean\n")
pathlib.Path(LAKE).write_text("a lake\n")
pathlib.Path(CLANG).write_text("a clang\n")
pathlib.Path(LLD).write_text("an ld.lld\n")
LLVM_AR = f"{TOOLCHAIN}/toolchains/leanprover--lean4---v4.35.0/bin/llvm-ar"
pathlib.Path(LLVM_AR).write_text("an llvm-ar\n")
# The system's cc and assembler, by the file, as the check names them.
CC = os.path.realpath("/usr/bin/cc")
AS = os.path.realpath("/usr/bin/as")


def compile_cmd(root: str, src: str, out: str, cap: str | None = "6000") -> str:
    env = f"LEAN_PATH={root}/.lake/packages/mathlib/.lake/build/lib/lean:{root}/.lake/build/lib/lean"
    m = "" if cap is None else f"-M {cap} "
    o = out.removesuffix(".olean")
    return f".> {env} {LEAN} {m}{src} -o {out} -i {o}.ilean -c {o}.c --setup {o}.setup.json --json"


def trace_doc(module: str, lean_args: list[str] | None, log: list[str]) -> dict:
    """A trace file as Lake 4.35 writes it (BuildMetadata), trimmed to the inputs that matter here."""
    inputs = [
        ["options", [["-Dbackward.do.legacy=true", "d0da94fd08dd3cf2"], ["-DmaxHeartbeats=1000000", "473576b8165088af"]]],
        ["isModule: false", "feefd2a0d3a1847e"],
        [f"Module.name: {module}", "46f1b9726259f843"],
        ["Package.id?: (some solidity-lean)", "bd31c82f7dc295be"],
    ]
    if lean_args is not None:
        inputs.append([f"Module.leanArgs: #[{', '.join(lean_args)}]", "00000000000006bb"])
    return {
        "synthetic": False,
        "schemaVersion": "2025-09-10",
        "outputs": {},
        "log": [{"message": m, "level": "trace"} for m in log],
        "inputs": inputs,
        "depHash": "1d2c3b4a5f6e7d8c",
    }


BUILT = "ℹ [3/5] Built Certify.Main (149ms)"
EMPTY = "no root-package Lean compile ran in the log: nothing was checked"


class CapCheck(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.root)
        self.lib = f"{self.root}/.lake/build/lib/lean"

    def olean(self, module: str) -> str:
        return f"{self.lib}/{module.replace('.', '/')}.olean"

    def cmd(self, module: str, cap: str | None = "6000", src_dir: str | None = None) -> str:
        src = f"{src_dir or self.root}/{module.replace('.', '/')}.lean"
        return compile_cmd(self.root, src, self.olean(module), cap)

    def line(self, module: str, cap: str | None = "6000", src_dir: str | None = None) -> str:
        """A log line of the compile of a root module."""
        return f"trace: {self.cmd(module, cap, src_dir)}"

    def trace(self, module: str, args: list[str] | None = None, log_cap: str | None = "6000", raw=None):
        """Writes MODULE's trace file: Module.leanArgs ARGS (["-M", "6000"] by default, None for no
        record) and a saved log with its compile under LOG_CAP; RAW replaces the file's text."""
        path = pathlib.Path(self.olean(module).removesuffix(".olean") + ".trace")
        path.parent.mkdir(parents=True, exist_ok=True)
        if raw is not None:
            path.write_text(raw)
            return str(path)
        args = ["-M", "6000"] if args is None else args
        doc = trace_doc(module, None if args == "none" else args, [self.cmd(module, log_cap)])
        path.write_text(json.dumps(doc))
        return str(path)

    def run_check(self, lines, cap="6000", may_be_empty=False):
        return lcc.check(lines, cap, self.root, may_be_empty)

    def test_capped_passes(self):
        for m in ("Certify.Main", "CertifyTest", "EvmRules.Arith"):
            self.trace(m)
        mathlib = compile_cmd(
            self.root,
            f"{self.root}/.lake/packages/mathlib/Mathlib/Logic/Basic.lean",
            f"{self.root}/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Logic/Basic.olean",
            None,
        )
        other = [BUILT, f"trace: .> {LEAN.removesuffix('lean')}leanc -c -o {self.root}/.lake/build/ir/Certify/Main.c.o.export -O0"]
        test = self.line("CertifyTest", src_dir=f"{self.root}/tests/certify")
        roots, traces, problems = self.run_check([*other, self.line("Certify.Main"), f"trace: {mathlib}", test])
        self.assertEqual(problems, [])
        self.assertEqual(
            [c.source for c in roots], [f"{self.root}/Certify/Main.lean", f"{self.root}/tests/certify/CertifyTest.lean"]
        )
        self.assertEqual([t.lean_args for t in traces], [("-M", "6000")] * 2)
        self.assertTrue(all(c.ran for c in roots))
        # A root library whose sources are outside the root's directory tree but whose oleans are in
        # the root's build (lean_lib EvmRules, srcDir vendor/evm-rules) is the root's.
        roots, _, problems = self.run_check([self.line("EvmRules.Arith", src_dir=f"{self.root}/vendor/evm-rules")])
        self.assertEqual((len(roots), problems), (1, []))

    def test_uncapped_root_fails(self):
        self.trace("Certify.Main")
        self.trace("Certify.Data", args=[], log_cap=None)
        d = f"{self.lib}/Certify/Data.trace"
        _, _, problems = self.run_check([self.line("Certify.Main"), self.line("Certify.Data", cap=None)])
        self.assertEqual(
            problems,
            [
                f"{self.root}/Certify/Data.lean: compiled with no -M, not -M 6000",
                f"{d}: the trace records Module.leanArgs with no -M, not -M 6000",
                f"{d}: the trace's saved compile of {self.root}/Certify/Data.lean has no -M, not -M 6000",
            ],
        )

    def test_other_cap_fails(self):
        self.trace("Certify.Main")
        main = self.line("Certify.Main")
        self.assertEqual(
            self.run_check([self.line("Certify.Main", cap="3000")])[2],
            [f"{self.root}/Certify/Main.lean: compiled with -M 3000, not -M 6000"],
        )
        above = main.replace("-M 6000", "-M 6000 -M 9000")
        self.assertEqual(
            self.run_check([above])[2], [f"{self.root}/Certify/Main.lean: compiled with -M 6000 -M 9000, above -M 6000"]
        )
        self.assertEqual(len(self.run_check([main.replace("-M 6000", "-M 6000 -M x")])[2]), 1)

    def test_zero_cap_fails(self):
        # -M 0 is no limit: after the cap it is the one Lean keeps. Round 8's check (every value
        # a numeral no higher than the cap) passed these; each fails, in the log and in the trace.
        def round8(caps, cap):
            return cap in caps and all(x.isdigit() and int(x) <= int(cap) for x in caps)

        main = self.line("Certify.Main")
        for caps in ("-M 6000 -M 0", "-M 0 -M 6000", "-M 6000 -M 00"):
            vals = tuple(caps.split(" ")[1::2])
            self.assertTrue(round8(vals, "6000"))
            self.assertEqual(lcc.cap_problem(vals, "6000"), f"{caps}: -M 0 is no limit")
            self.trace("Certify.Main")
            self.assertEqual(
                self.run_check([BUILT, main.replace("-M 6000", caps)])[2],
                [f"{self.root}/Certify/Main.lean: compiled with {caps}: -M 0 is no limit"],
            )
            path = self.trace("Certify.Main", args=caps.split(" "))
            self.assertIn(
                f"{path}: the trace records Module.leanArgs with {caps}: -M 0 is no limit",
                self.run_check([BUILT, main])[2],
            )
        # A numeral Python reads but Lean does not.
        self.assertEqual(lcc.cap_problem(("6000", "\u00b2"), "6000"), "-M 6000 -M \u00b2, not all numerals")

    def test_library_cap_after_the_cap_passes(self):
        # A library's own moreLeanArgs cap comes after -KleanMemory's; Lean keeps the last, the lower.
        main = self.line("Certify.Main")
        for caps in ("-M 6000 -M 3000", "-M 6000 -M 6000", "-M 3000 -M 6000"):
            self.trace("Certify.Main", args=caps.split(" "))
            self.assertEqual(self.run_check([BUILT, main.replace("-M 6000", caps)])[2], [])
        # Without -KleanMemory's cap the library's alone does not pass: -K was dropped.
        self.trace("Certify.Main", args=["-M", "3000"], log_cap="3000")
        self.assertEqual(len(self.run_check([BUILT, self.line("Certify.Main", cap="3000")])[2]), 3)

    def test_reviewer_case(self):
        # c35d907a7's CI: a module built under -M 7000 by the SolidCore step (its trace recording no
        # cap: weakLeanArgs are not hashed), replayed by the Certify step under 6000, whose top module
        # compiled. Both its replayed compile and its recorded trace refuse it.
        sha = self.trace("Certify.Schema.Sha256", args=[], log_cap="7000")
        self.trace("Certify.Audit.Canon")
        log = [
            "✔ [1/3] Ran «solidity-lean»:extraDep",
            "ℹ [2/3] Replayed Certify.Schema.Sha256",
            self.line("Certify.Schema.Sha256", cap="7000"),
            "ℹ [3/3] Built Certify.Audit.Canon (463ms)",
            self.line("Certify.Audit.Canon"),
            "Build completed successfully (3 jobs).",
        ]
        roots, _, problems = self.run_check(log)
        self.assertEqual([(c.ran, c.caps) for c in roots], [(True, ("6000",)), (False, ("7000",))])
        src = f"{self.root}/Certify/Schema/Sha256.lean"
        self.assertEqual(
            problems,
            [
                f"{src}: replayed: compiled in an earlier build with -M 7000, not -M 6000",
                f"{sha}: the trace records Module.leanArgs with no -M, not -M 6000",
                f"{sha}: the trace's saved compile of {src} has -M 7000, not -M 6000",
            ],
        )
        # With the cap traced, the 7000 build records it, and the trace alone still refuses it.
        self.trace("Certify.Schema.Sha256", args=["-M", "7000"], log_cap="7000")
        self.assertIn(f"{sha}: the trace records Module.leanArgs with -M 7000, not -M 6000", self.run_check(log)[2])
        # Replayed under the cap, it passes.
        self.trace("Certify.Schema.Sha256")
        self.assertEqual(self.run_check([*log[:2], self.line("Certify.Schema.Sha256"), *log[3:]])[2], [])

    def test_recorded_trace(self):
        self.trace("Certify.Main")
        main = [BUILT, self.line("Certify.Main")]
        # A replayed module whose saved log shows no compile: its header names it, its trace refuses it.
        t = self.trace("SolarTV.Sem", args=["-M", "3000"], log_cap="3000")
        _, traces, problems = self.run_check([*main, "ℹ [1/24] Replayed SolarTV.Sem"])
        self.assertEqual(len(traces), 2)
        self.assertEqual(problems[0], f"{t}: the trace records Module.leanArgs with -M 3000, not -M 6000")
        # A header for a dependency's module (no trace in the root's build) or a facet is not the root's.
        self.assertEqual(self.run_check([*main, "ℹ [1/24] Replayed Mathlib.Logic.Basic", "✔ [5/5] Built Certify.Main:c.o"])[2], [])
        # A trace without its Module.leanArgs record, unreadable, or missing.
        self.trace("Certify.Main", args="none")
        self.assertEqual(
            self.run_check(main)[2],
            [f"{self.lib}/Certify/Main.trace: the trace records no Module.leanArgs, so not the cap it was built under"],
        )
        for raw in ("{", "[]", json.dumps({"inputs": [["Module.leanArgs: [-M, 6000]", "0"]], "log": []})):
            self.trace("Certify.Main", raw=raw)
            (p,) = self.run_check(main)[2]
            self.assertTrue(p.startswith(f"{self.lib}/Certify/Main.trace: no readable recorded trace ("), p)
        pathlib.Path(f"{self.lib}/Certify/Main.trace").unlink()
        (p,) = self.run_check(main)[2]
        self.assertTrue(p.startswith(f"{self.lib}/Certify/Main.trace: no readable recorded trace ("), p)
        # The record says 6000, the saved compile 7000.
        self.trace("Certify.Main", log_cap="7000")
        self.assertEqual(
            self.run_check(main)[2],
            [f"{self.lib}/Certify/Main.trace: the trace's saved compile of {self.root}/Certify/Main.lean has -M 7000, not -M 6000"],
        )

    def test_no_compile_fails(self):
        self.trace("SolarTV.Sem")
        replayed = ["ℹ [1/24] Replayed SolarTV.Sem", self.line("SolarTV.Sem")]
        for lines in ([], [BUILT], replayed):
            self.assertEqual(self.run_check(lines)[2], [EMPTY])
            self.assertEqual(self.run_check(lines, may_be_empty=True)[2], [])
        # --may-be-empty still checks the compiles and traces it finds, replayed ones too.
        self.trace("Certify.Main", args=[], log_cap=None)
        self.assertEqual(len(self.run_check([self.line("Certify.Main", cap=None)], may_be_empty=True)[2]), 3)
        self.trace("SolarTV.Sem", args=["-M", "7000"], log_cap="7000")
        self.assertEqual(len(self.run_check(replayed, may_be_empty=True)[2]), 2)

    def test_compiled_required(self):
        # --compiled names a root module that must have compiled in this build, not been replayed.
        self.trace("Certify.Main")
        self.trace("SolidCore.Refinement.Generic.FieldTests")
        ft = self.line("SolidCore.Refinement.Generic.FieldTests")
        roots, _, problems = self.run_check([BUILT, self.line("Certify.Main"), "ℹ [2/3] Built SolidCore.Refinement.Generic.FieldTests", ft])
        self.assertEqual((problems, lcc.not_compiled(roots, ["SolidCore.Refinement.Generic.FieldTests"], self.root)), ([], []))
        roots, _, _ = self.run_check([BUILT, self.line("Certify.Main"), "ℹ [2/3] Replayed SolidCore.Refinement.Generic.FieldTests", ft])
        missing = ["SolidCore.Refinement.Generic.FieldTests: did not compile in this build"]
        self.assertEqual(lcc.not_compiled(roots, ["SolidCore.Refinement.Generic.FieldTests"], self.root), missing)
        roots, _, _ = self.run_check([BUILT, self.line("Certify.Main")])
        self.assertEqual(lcc.not_compiled(roots, ["SolidCore.Refinement.Generic.FieldTests"], self.root), missing)

    def test_decode(self):
        cmd = lcc.decode_command(self.line("Certify.Main"))
        self.assertEqual((cmd.cwd, cmd.env[0][0], cmd.program), (".", "LEAN_PATH", LEAN))
        self.assertIsNone(lcc.decode_command("✔ [5/5] Ran solidity-lean/Certify:default"))
        self.assertEqual(lcc.decode_header(BUILT), lcc.Header("Built", "Certify.Main"))
        self.assertEqual(lcc.decode_header("ℹ [2/3] Replayed Certify.Schema.Sha256\n"), lcc.Header("Replayed", "Certify.Schema.Sha256"))
        self.assertIsNone(lcc.decode_header("Build completed successfully (3 jobs)."))
        self.assertEqual(lcc.decode_lean_args("#[-M, 6000, -M, 3000]"), ("-M", "6000", "-M", "3000"))
        self.assertEqual(lcc.decode_lean_args("#[]"), ())
        for bad in ("[-M, 6000]", "#[-M, 6000", ""):
            with self.assertRaises(ValueError):
                lcc.decode_lean_args(bad)


    def test_every_memory_spelling(self):
        # Round 10. Lean 4.35 reads its arguments with glibc's getopt_long (permuted, long-option
        # prefixes, bundled short options, attached values) and -D max_memory sets the same limit, the
        # last one winning. Round 9 read only `-M X` pairs, so each override here passed it; each now
        # fails in the log, in the trace's Module.leanArgs and in the trace's saved compile.
        main = self.line("Certify.Main")
        src = f"{self.root}/Certify/Main.lean"
        t = f"{self.lib}/Certify/Main.trace"
        overrides = {
            "-M0": "-M 6000 -M0",
            "--memory=0": "-M 6000 --memory=0",
            "--memory 0": "-M 6000 --memory 0",
            "--memory=7000": "-M 6000 --memory=7000",
            "--mem=0": "-M 6000 --mem=0",
            "--m 0": "-M 6000 --m 0",
            "-qM0": "-M 6000 -qM0",
            "-aPM0": "-M 6000 -aPM0",
            "-M=0": "-M 6000 -M=0",
            "-D max_memory=0": "-M 6000 -D max_memory=0",
            "-Dmax_memory=0": "-M 6000 -Dmax_memory=0",
            "-Dweak.max_memory=0": "-M 6000 -Dweak.max_memory=0",
            "-D «max_memory»=0": "-M 6000 -D «max_memory»=0",
            "-D max_memory=7000": "-M 6000 -D max_memory=7000",
        }
        for name, args in overrides.items():
            with self.subTest(name):
                line = main.replace("-M 6000", args)
                self.trace("Certify.Main", args=args.split(" "), log_cap=None)
                # The trace's saved compile has the same arguments.
                doc = json.loads(pathlib.Path(t).read_text())
                doc["log"] = [{"message": line.removeprefix("trace: "), "level": "trace"}]
                pathlib.Path(t).write_text(json.dumps(doc))
                problems = self.run_check([BUILT, line])[2]
                self.assertEqual(len(problems), 3, problems)
                self.assertTrue(problems[0].startswith(f"{src}: compiled with -M 6000 "), problems)
                self.assertTrue(problems[1].startswith(f"{t}: the trace records Module.leanArgs with -M 6000 "), problems)
                self.assertTrue(problems[2].startswith(f"{t}: the trace's saved compile of {src} has -M 6000 "), problems)
                self.assertTrue(all(("no limit" in p) or ("above" in p) or ("numerals" in p) for p in problems), problems)
        # An override before the file counts too: getopt_long permutes the arguments.
        before = main.replace(f" -M 6000 {src}", f" --memory=0 {src} -M 6000")
        self.trace("Certify.Main")
        self.assertEqual(
            self.run_check([BUILT, before])[2], [f"{src}: compiled with --memory=0 -M 6000: -M 0 is no limit"]
        )
        # Spellings of the cap itself, and a lower limit after it, pass.
        for args in ("-M6000", "--memory=6000", "--memory 6000", "--mem 6000", "-qM6000", "-D max_memory=6000",
                     "-M 6000 --memory=3000", "-M 6000 -Dweak.max_memory=3000"):
            with self.subTest(args):
                self.trace("Certify.Main", args=args.split(" "))
                self.assertEqual(self.run_check([BUILT, main.replace("-M 6000", args)])[2], [])

    def test_arguments_lean_refuses(self):
        # An argument Lean refuses, or that this check cannot read as Lean does, fails the compile and
        # the trace rather than being skipped.
        main = self.line("Certify.Main")
        src = f"{self.root}/Certify/Main.lean"
        cases = {
            "--r": "ambiguous option `--r` (--run, --root)",
            "--de": "ambiguous option `--de` (--deps, --deps-json)",
            "--debug=x": "unrecognized option `--debug=x`",
            "--quiet=1": "option `--quiet=1` takes no value",
            "--o": "option `--o` needs `=value`",
            "-C x": "option `-C` is unknown to Lean",
            "-0": "option `-0` is unknown to Lean",
            "-k": "unrecognized option `-k` in `-k`",
            "--run": "`--run` runs the file rather than compiling it",
        }
        for args, why in cases.items():
            with self.subTest(args):
                self.trace("Certify.Main", args=["-M", "6000", *args.split(" ")])
                problems = self.run_check([BUILT, main.replace("-M 6000", f"-M 6000 {args}")])[2]
                self.assertIn(f"{src}: compiled with arguments Lean refuses or this check cannot read: {why}", problems)
                self.assertIn(
                    f"{self.lib}/Certify/Main.trace: the trace records Module.leanArgs that Lean refuses or this check cannot read: {why}",
                    problems,
                )
        # `--` ends the options: what follows is a file, so Lean has two.
        self.trace("Certify.Main")
        problems = self.run_check([BUILT, main.replace(f" {src}", f" -- {src} -M0")])[2]
        why = f"{src}: compiled with arguments Lean refuses or this check cannot read: Lean takes one file, not {src} -M0 -o "
        self.assertTrue(any(p.startswith(why) for p in problems), problems)
        # A value-taking option at the end has no value.
        problems = self.run_check([BUILT, main + " -M"])[2]
        self.assertIn(f"{src}: compiled with arguments Lean refuses or this check cannot read: option `-M` needs a value", problems)
        # POSIXLY_CORRECT stops getopt_long at the file.
        problems = self.run_check([BUILT, main.replace(".> ", ".> POSIXLY_CORRECT=1 ")])[2]
        self.assertIn(f"{src}: compiled with arguments Lean refuses or this check cannot read: POSIXLY_CORRECT changes how Lean reads its options", problems)

    def test_parse_lean_args(self):
        p = lcc.parse_lean_args(["F.lean", "-qM0", "--mem", "7", "-D", "a=b", "-o", "x", "--json", "--setup=s"])
        self.assertEqual(
            p.options,
            (("q", None, "-q"), ("M", "0", "-M"), ("M", "7", "--mem "), ("D", "a=b", "-D "), ("o", "x", "-o "), ("J", None, "--json"), ("u", "s", "--setup=")),
        )
        self.assertEqual((p.operands, p.problems), (("F.lean",), ()))
        self.assertEqual(lcc.memory_settings(p), (("-M0", "0"), ("--mem 7", "7")))

def hx(s: str) -> str:
    """S as strace -xx prints a string."""
    return '"' + "".join(f"\\x{b:02x}" for b in s.encode()) + '"'


def fd(n, path: str, deleted: bool = False) -> str:
    """A file descriptor as strace -y -xx prints it."""
    return f"{n}<{hx(path)[1:-1]}>" + ("(deleted)" if deleted else "")


def execve(pid: int, path: str, argv: list[str], envp: list[str], result: str = ") = 0") -> str:
    """A capture line: an execve as strace -f -xx -v prints it, ending in RESULT."""
    return f"{pid:<5} execve({hx(path)}, [{', '.join(map(hx, argv))}], [{', '.join(map(hx, envp))}]{result}"


def execveat(pid: int, dirfd: str, argv: list[str], envp: list[str], result: str = ") = 0") -> str:
    """An execveat of a file descriptor (fexecve), as strace -f -xx -y -v prints it."""
    return f'{pid:<5} execveat({dirfd}, "", [{", ".join(map(hx, argv))}], [{", ".join(map(hx, envp))}], AT_EMPTY_PATH{result}'


def clone(parent: int, child: int, thread: bool = False) -> str:
    if thread:
        flags = "CLONE_VM|CLONE_FS|CLONE_FILES|CLONE_SIGHAND|CLONE_THREAD|CLONE_SYSVSEM|CLONE_SETTLS|CLONE_PARENT_SETTID|CLONE_CHILD_CLEARTID"
        return f"{parent:<5} clone3({{flags={flags}, child_tid=0x7f00, parent_tid=0x7f00, exit_signal=0, stack=0x7e00, stack_size=0x3ffffec0, tls=0x7f00}} => {{parent_tid=[{child}]}}, 88) = {child}"
    return f"{parent:<5} clone(child_stack=NULL, flags=CLONE_CHILD_CLEARTID|CLONE_CHILD_SETTID|SIGCHLD, child_tidptr=0x7f00) = {child}"


def open_write(pid: int, cwd: str, path: str, n: int = 3) -> str:
    return f"{pid:<5} openat({fd('AT_FDCWD', cwd)}, {hx(path)}, O_WRONLY|O_CREAT|O_TRUNC, 0666) = {fd(n, path)}"


def write(pid: int, n: int, path: str, data: bytes) -> str:
    """A write of DATA to fd N open on PATH, as strace -xx -y prints it."""
    shown = '"' + "".join(f"\\x{b:02x}" for b in data) + '"'
    return f"{pid:<5} write({fd(n, path)}, {shown}, {len(data)}) = {len(data)}"


def rename(pid: int, src: str, dst: str) -> str:
    return f"{pid:<5} rename({hx(src)}, {hx(dst)}) = 0"


def exited(pid: int, code: int = 0) -> str:
    return f"{pid:<5} +++ exited with {code} +++"


LAKE_ARGV = ["lake", "-R", "-v", "build", "-KleanMemory=6000", "Certify"]


class CapturedArgv(unittest.TestCase):
    """What Lean ran with and what each process wrote, from a strace capture, against what the log
    shows."""

    setUp = CapCheck.setUp
    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check

    def ctx(self, out_dir=None):
        return lcc.Context("6000", self.root, lcc.LeanIdentity(LEAN), out_dir)

    def argv(self, module: str, cap: str | None = "6000") -> tuple[str, list[str], list[str]]:
        """The exact path, argv and envp of the compile `self.cmd(module, cap)` shows."""
        words = self.cmd(module, cap).split()
        return words[2], ["lean", *words[3:]], [words[1], "HOME=/home/ubuntu"]

    def setup(self, module: str, options=None) -> None:
        o = self.olean(module).removesuffix(".olean")
        pathlib.Path(o).parent.mkdir(parents=True, exist_ok=True)
        doc = {"name": module, "options": {"maxHeartbeats": 1000000} if options is None else options}
        pathlib.Path(o + ".setup.json").write_text(json.dumps(doc))

    def writes(self, pid: int, argv: list[str]) -> list[str]:
        """What Lean 4.35 writes for a compile with ARGV: its -o through a temporary file it renames,
        its -i directly, each in one write whose bytes it also puts on disk. Nothing for a compile
        outside the root's build or a --run."""
        if "--run" in argv or "-o" not in argv:
            return []
        o = argv[len(argv) - 1 - argv[::-1].index("-o") + 1]
        if not o.startswith(self.lib):
            return []
        pathlib.Path(o).parent.mkdir(parents=True, exist_ok=True)
        data = f"olean {pid}".encode()
        tmp = f"{o}.tmp.{pid}"
        lines = [open_write(pid, self.root, tmp), write(pid, 3, tmp, data), rename(pid, tmp, o)]
        pathlib.Path(o).write_bytes(data)
        if "-i" in argv:
            i = argv[argv.index("-i") + 1]
            lines += [open_write(pid, self.root, i, 4), write(pid, 4, i, b"ilean")]
            pathlib.Path(i).write_bytes(b"ilean")
        return lines

    def capture(self, compiles, top=None, tail=None, extra=()) -> str:
        """Writes a capture: lake (pid 100) running COMPILES, each (path, argv, envp), in its own
        process with what it writes, then the lines EXTRA."""
        lines = [execve(100, LAKE, LAKE_ARGV if top is None else top, ["HOME=/home/ubuntu"])]
        for k, (path, argv, envp) in enumerate(compiles):
            pid = 200 + k
            lines += [clone(100, pid), execve(pid, path, argv, envp), *self.writes(pid, argv), exited(pid)]
        lines += list(extra)
        lines += [exited(100)] if tail is None else tail
        path = pathlib.Path(self.root) / f"capture-{len(list(pathlib.Path(self.root).glob('capture-*')))}.txt"
        path.write_text("\n".join(lines) + "\n")
        return str(path)

    def read(self, path, out_dir=None):
        return lcc.read_capture(path, self.ctx(out_dir))

    def captured(self, log, captures, cap="6000"):
        roots, traces, problems = self.run_check(log, cap)
        caps = [self.read(c) for c in captures]
        _, ps = lcc.check_captured(roots, traces, caps, cap, self.root)
        return problems, ps

    def script(self, *args):
        return subprocess.run([sys.executable, "-I", str(HERE / "lean-cap-check.py"), *args], cwd=self.root, capture_output=True, text=True)

    def test_capture_passes(self):
        self.trace("Certify.Main")
        self.setup("Certify.Main")
        cap = self.capture([self.argv("Certify.Main")])
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [cap]), ([], []))
        self.assertEqual(set(self.read(cap).credits), {self.olean("Certify.Main"), self.olean("Certify.Main").removesuffix(".olean") + ".ilean"})
        # The script, as receipt.sh runs it.
        log = pathlib.Path(self.root) / "build.log"
        log.write_text("\n".join([BUILT, self.line("Certify.Main")]) + "\n")
        p = self.script("--lean", LEAN, "--execve", cap, str(log), "6000")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIn("1 captured root compiles ran with -M 6000", p.stdout)
        # Compressed, as the receipt keeps it.
        with open(cap, "rb") as f, gzip.open(cap + ".gz", "wb") as g:
            g.write(f.read())
        self.assertEqual(self.read(cap + ".gz").problems, ())

    def test_reviewer_case_r10(self):
        # Round 10's review: a string option whose value ends in ", -R", then -M0. The log joins
        # arguments with spaces and the trace with ", ", so both read "-R -M0" (-M0 as -R's value)
        # and pass; Lean gets "-Dweak.x=y, -R" and "-M0", and runs with no limit.
        self.setup("Certify.Main")
        path, argv, envp = self.argv("Certify.Main")
        i = argv.index("6000") + 1
        argv = [*argv[:i], "-Dweak.x=y, -R", "-M0", *argv[i:]]
        line = "trace: .> " + " ".join([envp[0], path, *argv[1:]])
        self.trace("Certify.Main", args=["-M", "6000", "-Dweak.x=y, -R", "-M0"])
        log_problems, ps = self.captured([BUILT, line], [self.capture([(path, argv, envp)])])
        self.assertEqual(log_problems, [])
        src = f"{self.root}/Certify/Main.lean"
        self.assertIn(f"{self.root}/capture-0.txt: process 200 compiled {src} with -M 6000 -M0: -M 0 is no limit", ps)
        # Its writes are not credited either: it is no capped compile.
        self.assertTrue(any("a root artifact only a capped root compile of the toolchain's lean may write" in p for p in ps), ps)

    def run_argv(self, *args) -> tuple[str, list[str], list[str]]:
        """A `lean ARGS` process with the compile's path and environment."""
        path, _, envp = self.argv("Certify.Main")
        return path, ["lean", *args], envp

    def test_lean_run(self):
        # A test module's `lean -M 6000 --run FILE ARGS` (Certify/Tests/LeanRun.lean), as round 11's
        # receipt captured it: it runs under the cap and writes no olean, so it passes. Lean reads no
        # option after `--run` (shell.cpp; Shell.lean passes the rest to `main`), so `-M0` there is none.
        self.trace("Certify.Main")
        self.setup("Certify.Main")
        log = [BUILT, self.line("Certify.Main")]
        main = self.argv("Certify.Main")
        dump = "Certify/Tests/Loop/Dump.lean"
        for args in (["Certify.Loop.Budget", "--", "Certify.Loop.cliHeartbeatsDefault"], ["-M0"], [], ["-M", "0", "--memory=0"]):
            roots, traces, problems = self.run_check(log)
            self.assertEqual(problems, [])
            runs = []
            cap = self.read(self.capture([main, self.run_argv("-M", "6000", "--run", dump, *args)]))
            self.assertEqual(lcc.check_captured(roots, traces, [cap], "6000", self.root, runs), ([lcc.decode_compile(lcc.Command(".", (), main[0], tuple(main[1][1:])), self.root)], []), args)
            self.assertEqual([r.source for r in runs], [dump])
        # Not under the cap, or not in the form leanRun starts it.
        cases = {
            ("--run", dump): ["with no -M, not -M 6000"],
            ("-M", "0", "--run", dump): ["with -M 0, not -M 6000"],
            ("-M", "6000", "-M0", "--run", dump): ["with -M 6000 -M0: -M 0 is no limit"],
            ("-M", "9000", "--run", dump): ["with -M 9000, not -M 6000"],
            ("-M", "6000", "-M", "9000", "--run", dump): ["with -M 6000 -M 9000, above -M 6000"],
            ("-M", "6000", "-D", "max_memory=0", "--run", dump): [
                "options other than `-M` before `--run`: -D",
                "with -M 6000 -D max_memory=0: -M 0 is no limit",
            ],
            ("-M", "6000", "--run", "-M0", dump): ["`--run` takes a `.lean` file first, not -M0"],
            ("-M", "6000", "-o", "/x/Dump.olean", "--run", dump): ["options other than `-M` before `--run`: -o"],
            ("-M", "6000", "Other.lean", "--run", dump): ["`Other.lean` before `--run`, which Lean drops"],
            ("-M", "6000", "-rM0", dump): ["`-r` is not the last option in `-rM0`", "`--run` takes a `.lean` file first, not -rM0"],
            ("-M", "6000", "--run"): ["`--run` takes a `.lean` file first, not nothing"],
        }
        for args, want in cases.items():
            roots, traces, _ = self.run_check(log)
            path = self.capture([main, self.run_argv(*args)])
            _, ps = lcc.check_captured(roots, traces, [self.read(path)], "6000", self.root)
            self.assertEqual(len(ps), len(want), (args, ps))
            for p, w in zip(ps, want):
                self.assertTrue(p.startswith(f"{path}: process 201 ran "), p)
                self.assertTrue(p.endswith(w), (p, w))
        # The log never shows a `--run` compile: one there still fails.
        line = self.line("Certify.Main").replace(" -M 6000 ", " -M 6000 --run ")
        self.assertIn("`--run` runs the file rather than compiling it", " ".join(self.run_check([BUILT, line])[2]))

    def test_no_capture_fails(self):
        self.trace("Certify.Main")
        roots, traces, _ = self.run_check([BUILT, self.line("Certify.Main")])
        self.assertEqual(len(lcc.check_captured(roots, traces, [], "6000", self.root)[1]), 1)
        log = pathlib.Path(self.root) / "build.log"
        log.write_text(self.line("Certify.Main") + "\n")
        p = self.script(str(log), "6000")
        self.assertEqual(p.returncode, 1)
        self.assertIn("no --execve capture", p.stderr)

    def test_uncaptured_compile_fails(self):
        # A compile the log shows that the capture lacks, or whose captured arguments differ.
        for m in ("Certify.Main", "Certify.Data"):
            self.trace(m)
            self.setup(m)
        cap = self.capture([self.argv("Certify.Main")])
        _, ps = self.captured([BUILT, self.line("Certify.Main"), self.line("Certify.Data")], [cap])
        self.assertEqual(
            ps,
            [
                f"{self.root}/Certify/Data.lean: compiled with no captured execve of the same command in {cap}",
                f"{self.olean('Certify.Data')}: no captured compile wrote it, so the arguments it was built with are unknown",
            ],
        )
        path, argv, envp = self.argv("Certify.Main")
        other = self.capture([(path, [*argv, "-DmaxHeartbeats=1"], envp)])
        _, ps = self.captured([BUILT, self.line("Certify.Main")], [other])
        self.assertEqual(
            ps,
            [
                f"{other}: process 200 compiled {self.root}/Certify/Main.lean, a compile the log does not show",
                f"{self.root}/Certify/Main.lean: compiled with no captured execve of the same command in {other}",
            ],
        )

    def test_replayed_needs_an_earlier_capture(self):
        # A replayed module: an earlier capture of the receipt must have compiled it under the cap.
        self.trace("Certify.Main")
        self.setup("Certify.Main")
        log = ["ℹ [1/2] Replayed Certify.Main", self.line("Certify.Main")]
        this = self.capture([])
        _, ps = self.captured(log, [this])
        self.assertEqual(ps, [f"{self.olean('Certify.Main')}: no captured compile wrote it, so the arguments it was built with are unknown"])
        earlier = self.capture([self.argv("Certify.Main")])
        self.assertEqual(self.captured(log, [this, earlier])[1], [])
        # Named only by its header: the same.
        self.assertEqual(len(self.captured(["ℹ [1/2] Replayed Certify.Main"], [this])[1]), 1)
        # An earlier capture that compiled it uncapped fails, though the log replays it capped.
        bad = self.capture([self.argv("Certify.Main", cap=None)])
        ps = self.captured(log, [this, bad])[1]
        self.assertTrue(any(p.endswith("with no -M, not -M 6000") for p in ps), ps)

    def test_setup_memory_fails(self):
        self.trace("Certify.Main")
        for options in ({"max_memory": 0}, {"weak.max_memory": 0}, {"maxMemory": 0}, [["max_memory", 0]]):
            self.setup("Certify.Main", options)
            _, ps = self.captured([BUILT, self.line("Certify.Main")], [self.capture([self.argv("Certify.Main")])])
            self.assertEqual(len([p for p in ps if "--setup file" in p]), 1, ps)
        pathlib.Path(self.olean("Certify.Main").removesuffix(".olean") + ".setup.json").unlink()
        _, ps = self.captured([BUILT, self.line("Certify.Main")], [self.capture([self.argv("Certify.Main")])])
        self.assertTrue(any("cannot be read" in p for p in ps), ps)

    def test_capture_form(self):
        self.trace("Certify.Main")
        self.setup("Certify.Main")
        log = [BUILT, self.line("Certify.Main")]
        good = self.argv("Certify.Main")
        # Incomplete: lake did not exit, or exited 1.
        for tail in ([], [exited(100, 1)], ["100   +++ killed by SIGKILL +++"]):
            ps = self.captured(log, [self.capture([good], tail=tail)])[1]
            self.assertTrue(any("capture is incomplete" in p for p in ps), ps)
        # Not lake under the cap.
        ps = self.captured(log, [self.capture([good], top=["lake", "build", "-KleanMemory=7000"])])[1]
        self.assertTrue(any("does not start with lake under -KleanMemory=6000" in p for p in ps), ps)
        # Truncated strings, an abbreviated environment, a call outside the trace set, a process
        # no clone started.
        path, argv, envp = good
        line = execve(200, path, argv, envp)
        for bad, lines in (
            ("truncated", [clone(100, 200), line.replace(hx(argv[1]), hx(argv[1]) + "...", 1)]),
            ("abbreviated", [clone(100, 200), line[: line.rindex("[")] + "0x7ffd /* 2 vars */) = 0"]),
            ("untraced", [clone(100, 200), '200   sendfile(3, 4, NULL, 9) = 9']),
            ("orphan", [line]),
        ):
            p = pathlib.Path(self.root) / "bad.txt"
            p.write_text("\n".join([execve(100, LAKE, LAKE_ARGV, []), *lines, exited(100)]) + "\n")
            self.assertEqual(len(self.read(str(p)).problems), 1, (bad, self.read(str(p)).problems))
        # A failed execve is no compile; an unfinished one takes its resumed result; a child's
        # records may come before its parent's clone returns.
        p = pathlib.Path(self.root) / "split.txt"
        p.write_text(
            "\n".join(
                [
                    execve(100, LAKE, LAKE_ARGV, []),
                    "100   clone(child_stack=NULL, flags=CLONE_CHILD_CLEARTID|CLONE_CHILD_SETTID|SIGCHLD, child_tidptr=0x7f00 <unfinished ...>",
                    execve(200, "/usr/local/bin/lean", argv, envp, ") = -1 ENOENT (No such file or directory)"),
                    "100   <... clone resumed>) = 200",
                    execve(200, path, argv, envp, " <unfinished ...>"),
                    clone(100, 201),
                    exited(201),
                    "200   <... execve resumed>)             = 0",
                    exited(200),
                    exited(100),
                ]
            )
            + "\n"
        )
        c = self.read(str(p))
        self.assertEqual((c.problems, [e.path for e in c.execs]), ((), [LAKE, path]))
        self.assertEqual(c.execs[1].argv, tuple(argv))

    def attack(self, extra, module="Certify.Main"):
        """The problems of a capped build of MODULE followed by EXTRA, the capture's other lines."""
        self.trace(module)
        self.setup(module)
        cap = self.capture([self.argv(module)], extra=extra)
        return self.captured([BUILT, self.line(module)], [cap])[1]

    def assert_refused(self, ps, *parts):
        for part in parts:
            self.assertTrue(any(part in p for p in ps), (part, ps))

    def test_stdin_overwrite(self):
        # Round 12's review (a): after the capped compile, `lean -M0 --stdin -o OLEAN` replaces the
        # olean. The log and the capped compile are unchanged; the capture shows the overwrite.
        o = self.olean("Certify.Main")
        path, _, envp = self.argv("Certify.Main")
        extra = [clone(100, 300), execve(300, path, ["lean", "-M0", "--stdin", "-o", o], envp), *self.writes(300, ["lean", "-o", o]), exited(300)]
        self.assertEqual(self.attack([]), [])
        ps = self.attack(extra)
        self.assert_refused(ps, "ran Lean with --stdin, a mode this check does not accept", f"opened to write {o}.tmp.300", f"renamed {o}.tmp.300 to {o}")

    def test_execveat(self):
        # Round 12's review (b): a process runs the toolchain's lean through a file descriptor
        # (fexecve), uncapped, onto the olean. execveat is traced and its file is the toolchain's.
        o = self.olean("Certify.Main")
        _, argv, envp = self.argv("Certify.Main", cap=None)
        argv = ["lean", "-M0", *argv[1:]]
        extra = [clone(100, 300), execve(300, sys.executable, ["python3", "-c", "..."], envp), execveat(300, fd(3, LEAN), argv, envp), *self.writes(300, argv), exited(300)]
        ps = self.attack(extra)
        self.assert_refused(ps, "process 300 compiled", "with -M0, not -M 6000", f"opened to write {o}.tmp.300", f"renamed {o}.tmp.300 to {o}")
        # A copy of the toolchain's lean under another name is the same program: still refused.
        copy = pathlib.Path(self.root) / "tool" / "cc"
        copy.parent.mkdir()
        shutil.copy(LEAN, copy)
        capped = self.argv("Certify.Main")[1]
        extra = [clone(100, 300), execve(300, str(copy), capped, envp), *self.writes(300, capped), exited(300)]
        self.assert_refused(self.attack(extra), f"opened to write {o}.tmp.300")
        # A memfd or a deleted file: what ran is unknown.
        for dirfd in (fd(4, "/memfd:x", deleted=True), fd(4, LEAN, deleted=True)):
            extra = [clone(100, 300), execveat(300, dirfd, ["lean", "--version"], envp), exited(300)]
            self.assert_refused(self.attack(extra), "ran a file descriptor with no file this check can read")
        # /proc/self/fd/N names no file either.
        extra = [clone(100, 300), execve(300, "/proc/self/fd/3", ["lean"], envp), exited(300)]
        self.assert_refused(self.attack(extra), "a path this check cannot follow")

    def test_lean_modes(self):
        _, _, envp = self.argv("Certify.Main")
        for args, want in (
            (["--server"], "with --server, a mode this check does not accept"),
            (["--deps", "A.lean"], "with --deps, a mode this check does not accept"),
            (["--load-dynlib=x.so", "A.lean"], "a mode this check does not accept"),
            (["A.lean", "B.lean"], "on A.lean B.lean, not one .lean file"),
        ):
            extra = [clone(100, 300), execve(300, LEAN, ["lean", *args], envp), exited(300)]
            self.assert_refused(self.attack(extra), want)
        for args in (["--version"], ["--print-prefix"], ["--githash"]):
            extra = [clone(100, 300), execve(300, LEAN, ["lean", *args], envp), exited(300)]
            self.assertEqual(self.attack(extra), [], args)

    def test_write_binding(self):
        o = self.olean("Certify.Main")
        _, _, envp = self.argv("Certify.Main")
        # Another program writes the olean directly, or renames a file onto it.
        extra = [clone(100, 300), execve(300, sys.executable, ["cp"], envp), open_write(300, self.root, o), exited(300)]
        self.assert_refused(self.attack(extra), f"opened to write {o}, a root artifact only a capped root compile")
        extra = [clone(100, 300), execve(300, sys.executable, ["mv"], envp), rename(300, f"{self.root}/x.olean", o), exited(300)]
        self.assert_refused(self.attack(extra), f"renamed {self.root}/x.olean to {o}; in the zones a process may only put in place")
        # A capped compile of another module writes this module's olean.
        self.trace("Certify.Data")
        self.setup("Certify.Data")
        path, argv, envp = self.argv("Certify.Data")
        extra = [clone(100, 300), execve(300, path, argv, envp), open_write(300, self.root, f"{o}.tmp.300"), exited(300)]
        self.assert_refused(self.attack(extra), f"opened to write {o}.tmp.300, which is not one of its outputs")
        # The capped compile's tmp renamed by someone else.
        extra = [clone(100, 300), execve(300, sys.executable, ["mv"], envp), rename(300, f"{o}.tmp.200", o), exited(300)]
        self.assert_refused(self.attack(extra), "from a temporary file it made itself, the file that temporary file is for")
        # Lake's own files are the root lake's alone, which writes them directly; the receipts'
        # directory is written by nobody traced.
        out = pathlib.Path(self.root) / "receipts"
        out.mkdir()
        trace = o.removesuffix(".olean") + ".trace"
        extra = [clone(100, 300), execve(300, sys.executable, ["x"], envp), open_write(300, self.root, trace + ".tmp"), rename(300, trace + ".tmp", trace), exited(300)]
        self.assert_refused(self.attack(extra), "Lake's own file, which only the root lake may write")
        self.assertEqual(self.attack([open_write(100, self.root, trace, 5)]), [])
        extra = [clone(100, 300), execve(300, sys.executable, ["x"], envp), open_write(300, self.root, f"{out}/SHA256SUMS"), exited(300)]
        cap = self.capture([self.argv("Certify.Main")], extra=extra)
        self.assert_refused(self.read(cap, out_dir=str(out)).problems, "in the receipts' directory")

    def test_refused_calls(self):
        o = self.olean("Certify.Main")
        _, _, envp = self.argv("Certify.Main")
        for call, want in (
            (f'300   symlink({hx("/x")}, {hx(o)}) = 0', "made a symbolic link"),
            (f'300   symlinkat({hx(o)}, AT_FDCWD<{hx("/tmp")}>, {hx("/tmp/a")}) = 0', "made a symbolic link"),
            (f'300   symlink({hx(self.root)}, {hx("/tmp/a")}) = 0', "made a symbolic link"),
            (f'300   symlink({hx("..")}, {hx(os.path.dirname(o) + "/x")}) = 0', "made a symbolic link"),
            (f'300   symlink({hx("../../..")}, {hx(self.root + "/.lake/x/y/z")}) = 0', "made a symbolic link"),
            ("300   io_uring_setup(8, {flags=0}) = 5", "ran io_uring_setup"),
            ('300   unshare(CLONE_NEWNS) = 0', "ran unshare"),
            (f'300   renameat2(AT_FDCWD, {hx(o + ".x")}, AT_FDCWD, {hx(o)}, RENAME_EXCHANGE) = 0', "exchanged two files"),
            (f'300   openat(AT_FDCWD, {hx("/proc/200/mem")}, O_RDWR) = 3', "a file whose path this check cannot follow"),
            (f'300   mknod({hx(o)}, S_IFIFO|0644) = 0', "made a node"),
        ):
            extra = [clone(100, 300), execve(300, sys.executable, ["x"], envp), call, exited(300)]
            self.assert_refused(self.attack(extra), want)
        # A link that neither sits in nor names the outputs or a directory above them: git's probe
        # of the file system, a test's fixture.
        for call in (
            f'300   symlink({hx("testing")}, {hx(self.root + "/vendor/x/.git/tAq0EGT")}) = 0',
            f'300   symlinkat({hx(self.root + "/.lake/tests/a/lake2")}, AT_FDCWD<{hx(self.root)}>, {hx(".lake/tests/b/lake2")}) = 0',
        ):
            extra = [clone(100, 300), execve(300, sys.executable, ["x"], envp), call, exited(300)]
            self.assertEqual(self.attack(extra), [], call)
        # A refused call that fails changed nothing.
        extra = [clone(100, 300), execve(300, sys.executable, ["x"], envp), "300   io_uring_setup(8, {flags=0}) = -1 EPERM (Operation not permitted)", exited(300)]
        self.assertEqual(self.attack(extra), [])

    def test_thread_exec(self):
        # A thread of lake runs execve: it takes over the leader's pid, and the leader's resumed
        # execve means nothing. The image is the new program's: an uncapped lean's write is refused.
        o = self.olean("Certify.Main")
        path, argv, envp = self.argv("Certify.Main", cap=None)
        argv = ["lean", "-M0", *argv[1:]]
        extra = [
            clone(100, 300),
            execve(300, sys.executable, ["python3"], envp),
            clone(300, 301, thread=True),
            execve(301, path, argv, envp, " <pid changed to 300 ...>"),
            "300   +++ superseded by execve in pid 301 +++",
            "300   <... execve resumed>)            = -1 (errno 18446744073709551359)",
            *self.writes(300, argv),
            exited(300),
        ]
        self.assert_refused(self.attack(extra), "process 300 compiled", f"opened to write {o}.tmp.300")

    def test_redaction(self):
        # receipt.sh pipes the capture through --redact: every environment value but the kept ones
        # is dropped, read-only opens go, and the capture still passes.
        self.trace("Certify.Main")
        self.setup("Certify.Main")
        path, argv, envp = self.argv("Certify.Main")
        envp = [*envp, "GH_TOKEN=ghp_secret", "AWS_SECRET_ACCESS_KEY=abc=def"]
        lines = [
            execve(100, LAKE, LAKE_ARGV, ["GH_TOKEN=ghp_secret"]),
            f'100   openat(AT_FDCWD, {hx("/etc/passwd")}, O_RDONLY|O_CLOEXEC) = 3<{hx("/etc/passwd")[1:-1]}>',
            clone(100, 200),
            execve(200, path, argv, envp),
            *self.writes(200, argv),
            exited(200),
            exited(100),
        ]
        raw = pathlib.Path(self.root) / "raw.txt"
        raw.write_text("\n".join(lines) + "\n")
        out = pathlib.Path(self.root) / "capture.strace.gz"
        p = subprocess.run([sys.executable, "-I", str(HERE / "lean-cap-check.py"), "--redact", "-", str(out)], input=raw.read_bytes(), capture_output=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        with gzip.open(out, "rt") as f:
            text = f.read()
        for secret in ("ghp_secret", "abc=def", "/etc/passwd"):
            self.assertNotIn(hx(secret)[1:-1], text)
        self.assertIn(hx("GH_TOKEN=" + lcc.REDACTED)[1:-1], text)
        self.assertIn(hx(envp[0])[1:-1], text)
        # The root lake's environment, which receipt.sh starts with env -i, holds only ROOT_ENV.
        env = f"{out}: its root lake ran with GH_TOKEN in its environment, which receipt.sh's env -i does not pass"
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [str(out)]), ([], [env]))

    def test_snapshot(self):
        self.trace("Certify.Main")
        self.setup("Certify.Main")
        cap = self.capture([self.argv("Certify.Main")])
        log = pathlib.Path(self.root) / "build.log"
        log.write_text("\n".join([BUILT, self.line("Certify.Main")]) + "\n")
        snap = pathlib.Path(self.root) / "snap.json"
        # The credited olean must be there, with the bytes its compile wrote, a regular file with
        # one link.
        o = pathlib.Path(self.olean("Certify.Main"))
        o.unlink()
        p = self.script("--lean", LEAN, "--snapshot", str(snap), "--execve", cap, str(log), "6000")
        self.assertEqual(p.returncode, 1)
        self.assertIn("credited but not there", p.stderr)
        o.write_bytes(b"olean 201")
        p = self.script("--lean", LEAN, "--snapshot", str(snap), "--execve", cap, str(log), "6000")
        self.assertEqual(p.returncode, 1)
        self.assertIn("its bytes are not what the capped root compile of the toolchain's lean that put it in place wrote", p.stderr)
        o.write_bytes(b"olean 200")
        os.link(o, o.with_suffix(".bak"))
        p = self.script("--lean", LEAN, "--snapshot", str(snap), "--execve", cap, str(log), "6000")
        self.assertIn("not a regular file with one link", p.stderr)
        o.with_suffix(".bak").unlink()
        p = self.script("--lean", LEAN, "--snapshot", str(snap), "--execve", cap, str(log), "6000")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(self.script("--verify-snapshot", str(snap)).returncode, 0)
        # Any later change to the build's outputs fails.
        o.write_bytes(b"other")
        p = self.script("--verify-snapshot", str(snap))
        self.assertEqual(p.returncode, 1)
        self.assertIn("Certify/Main.olean changed", p.stderr)


    def test_clone_restarted(self):
        # A signal during fork: the kernel makes no child and restarts the clone, which strace
        # shows as a record of its own (copied from receipt r14's build capture).
        self.trace("Certify.Main")
        self.setup("Certify.Main")
        cap = pathlib.Path(self.capture([self.argv("Certify.Main")]))
        flags = "child_stack=NULL, flags=CLONE_CHILD_CLEARTID|CLONE_CHILD_SETTID|SIGCHLD"
        restart = [
            f"100   clone({flags} <unfinished ...>",
            "100   <... clone resumed>, child_tidptr=0x7f00) = ? ERESTARTNOINTR (To be restarted)",
        ]
        lines = cap.read_text().splitlines()
        k = next(i for i, x in enumerate(lines) if x.startswith("100   clone("))
        cap.write_text("\n".join(lines[:k] + restart + lines[k:]) + "\n")
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [str(cap)]), ([], []))
        # A clone whose end strace did not show still fails: its child, if any, went unseen.
        unseen = [f"100   clone({flags}, child_tidptr=0x7f00) = ?"]
        cap.write_text("\n".join(lines[:k] + unseen + lines[k:]) + "\n")
        _, ps = self.captured([BUILT, self.line("Certify.Main")], [str(cap)])
        self.assertTrue(any("process 100's clone has no child this check can follow" in x for x in ps), ps)

    def test_root_lake_removes_stale(self):
        # Lake 4.35 removes a module's stale outputs before it compiles the module again.
        self.trace("Certify.Main")
        self.setup("Certify.Main")
        path, argv, envp = self.argv("Certify.Main")
        o = self.olean("Certify.Main")
        stale = [f"100   unlink({hx(f)}) = 0" for f in (o, o.removesuffix(".olean") + ".ilean")]
        lines = [execve(100, LAKE, LAKE_ARGV, ["HOME=/home/ubuntu"]), *stale, clone(100, 200), execve(200, path, argv, envp), *self.writes(200, argv), exited(200), exited(100)]
        cap = pathlib.Path(self.root) / "stale.txt"
        cap.write_text("\n".join(lines) + "\n")
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [str(cap)]), ([], []))
        # After the compile wrote it, the olean is the compile's: the root lake may not remove it.
        cap2 = self.capture([self.argv("Certify.Main")], extra=[f"100   unlink({hx(o)}) = 0"])
        self.assert_refused(self.captured([BUILT, self.line("Certify.Main")], [cap2])[1], f"removed {o}, a root artifact only a capped root compile")


OLD = os.environ.get("OLD_CHECKER")
OLD14 = os.environ.get("OLD14_CHECKER")
UNTRACED_BEFORE = re.compile(r"\d+\s+(write|writev|pwrite64|pwritev2?|mkdir|mkdirat)\(")


class Round13(unittest.TestCase):
    """Round 13's review, fail-first: each attack is refused here. With OLD_CHECKER set to round
    13's lean-cap-check.py, each also runs through it on the capture as its trace set saw it (no
    write-family or mkdir records) and must pass there, which is what the review found."""

    setUp = CapCheck.setUp
    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script

    def both(self, extra, *want, module="Certify.Main", old_passes=True):
        self.trace(module)
        self.setup(module)
        cap = self.capture([self.argv(module)], extra=extra)
        log = pathlib.Path(self.root) / "build.log"
        log.write_text("\n".join([BUILT, self.line(module)]) + "\n")
        self.disk()
        p = self.script("--lean", LEAN, "--execve", cap, str(log), "6000")
        self.assertEqual(p.returncode, 1, p.stderr)
        for w in want:
            self.assertIn(w, p.stderr)
        if OLD:
            old = pathlib.Path(cap + ".old")
            with open(cap) as f:
                old.write_text("".join(line for line in f if not UNTRACED_BEFORE.match(line)))
            q = subprocess.run([sys.executable, "-I", OLD, "--lean", LEAN, "--execve", str(old), str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 0 if old_passes else 1, q.stderr)
        return p.stderr

    def disk(self):
        """What the attack leaves on disk, after the capture's own writes."""

    def forge(self):
        self.disk = lambda: pathlib.Path(self.olean("Certify.Main")).write_bytes(b"forged")

    def test_nested_directory_swap(self):
        # A directory inside the zone, holding the credited olean, moved out and another moved in.
        self.forge()
        d = os.path.dirname(self.olean("Certify.Main"))
        stage = f"{self.root}/stage"
        _, _, envp = self.argv("Certify.Main")
        extra = [
            clone(100, 300),
            execve(300, sys.executable, ["python3"], envp),
            f'300   mkdir({hx(stage)}, 0777) = 0',
            open_write(300, self.root, f"{stage}/Main.olean"),
            write(300, 3, f"{stage}/Main.olean", b"forged"),
            rename(300, d, f"{self.root}/stash"),
            rename(300, stage, d),
            exited(300),
        ]
        self.both(extra, f"renamed {d} to {self.root}/stash", f"renamed {stage} to {d}", "its bytes are not what the capped root compile")

    def test_proc_self_cwd(self):
        # A non-Lean writer reaches the olean through /proc/self/cwd after a chdir into the zone,
        # or through a symbolic link to it; the check's own /proc/self/cwd is elsewhere.
        self.forge()
        o = self.olean("Certify.Main")
        d = os.path.dirname(o)
        _, _, envp = self.argv("Certify.Main")
        extra = [
            clone(100, 300),
            execve(300, sys.executable, ["python3"], envp),
            f"300   chdir({hx(d)}) = 0",
            f'300   openat(AT_FDCWD, {hx("/proc/self/cwd/Main.olean")}, O_WRONLY|O_CREAT|O_TRUNC, 0666) = {fd(3, o)}',
            write(300, 3, o, b"forged"),
            exited(300),
        ]
        # Opens take the file the kernel opened (strace -y), not the path, here as in round 13.
        self.both(extra, f"opened to write {o}, a root artifact only a capped root compile", "its bytes are not what the capped root compile", old_passes=False)
        # A rename has no descriptor: a path through procfs is one this check cannot follow.
        extra = [
            clone(100, 300),
            execve(300, sys.executable, ["python3"], envp),
            f"300   chdir({hx(d)}) = 0",
            rename(300, "/proc/self/cwd/forged.olean", "/proc/self/cwd/Main.olean"),
            exited(300),
        ]
        self.both(extra, "process 300 renamed a file whose path this check cannot follow")
        link = f"{self.root}/l"
        extra = [
            clone(100, 300),
            execve(300, sys.executable, ["python3"], envp),
            f"300   chdir({hx(d)}) = 0",
            f'300   symlink({hx("/proc/self/cwd")}, {hx(link)}) = 0',
            f'300   openat(AT_FDCWD, {hx(link + "/Main.olean")}, O_WRONLY|O_CREAT|O_TRUNC, 0666) = {fd(3, o)}',
            write(300, 3, o, b"forged"),
            exited(300),
        ]
        os.symlink("/proc/self/cwd", link)
        self.both(extra, f"opened to write {o}, a root artifact only a capped root compile", old_passes=False)
        extra = [
            clone(100, 300),
            execve(300, sys.executable, ["python3"], envp),
            f"300   chdir({hx(d)}) = 0",
            rename(300, link + "/forged.olean", link + "/Main.olean"),
            exited(300),
        ]
        self.both(extra, "process 300 renamed a file whose path this check cannot follow")

    def test_proc_self_cwd_chdir(self):
        # A chdir through /proc/self/cwd (the process's directory, the zone's here; the check's own
        # is the root), then a relative rename onto the olean.
        self.forge()
        d = os.path.dirname(self.olean("Certify.Main"))
        _, _, envp = self.argv("Certify.Main")
        extra = [
            clone(100, 300),
            execve(300, sys.executable, ["python3"], envp),
            f"300   chdir({hx(d)}) = 0",
            f'300   chdir({hx("/proc/self/cwd")}) = 0',
            rename(300, "forged.olean", "Main.olean"),
            exited(300),
        ]
        self.both(extra, "changed to /proc/self/cwd, a directory this check cannot follow", "renamed a file whose path this check cannot follow", "its bytes are not")

    def test_proc_self_cwd_exec(self):
        # As in round 13 (no fail-first): another program run as /proc/self/cwd/REL, where REL from the check's directory is the
        # toolchain's lean but from the process's is the other program, writes the olean.
        self.forge()
        o = self.olean("Certify.Main")
        _, argv, envp = self.argv("Certify.Main")
        rel = os.path.relpath(LEAN, self.root)
        cwd = f"{self.root}/fake/sub"
        fake = os.path.normpath(os.path.join(cwd, rel))
        os.makedirs(os.path.dirname(fake))
        pathlib.Path(fake).write_text("another program\n")
        tmp = f"{o}.tmp.300"
        extra = [
            clone(100, 300),
            f"300   chdir({hx(cwd)}) = 0",
            execve(300, "/proc/self/cwd/" + rel, argv, envp),
            open_write(300, cwd, tmp),
            write(300, 3, tmp, b"forged"),
            rename(300, tmp, o),
            exited(300),
        ]
        self.both(extra, f"ran /proc/self/cwd/{rel}, a path this check cannot follow", f"opened to write {tmp}, a root artifact only", old_passes=False)

    def test_bytes_bound(self):
        # The olean changes with no traced writer (a write the capture misses, an mmap): its bytes
        # are no longer the capped compile's.
        self.forge()
        self.both([], "its bytes are not what the capped root compile of the toolchain's lean that put it in place wrote")

    def test_renamed_lean_run(self):
        # A byte-identical copy of lean named cc runs -M0 --run, by execve and by execveat.
        copy = pathlib.Path(self.root) / "tool" / "cc"
        copy.parent.mkdir()
        shutil.copy(LEAN, copy)
        _, _, envp = self.argv("Certify.Main")
        dump = "Certify/Tests/Loop/Dump.lean"
        run = ["cc", "-M0", "--run", dump]
        self.both([clone(100, 300), execve(300, str(copy), run, envp), exited(300)], f"process 300 ran {dump}")
        extra = [clone(100, 300), execve(300, sys.executable, ["python3"], envp), execveat(300, fd(3, str(copy)), run, envp), exited(300)]
        self.both(extra, f"process 300 ran {dump}")

    def test_loader_and_script(self):
        # Lean run by the dynamic loader, or as a script's interpreter, uncapped.
        _, _, envp = self.argv("Certify.Main")
        dump = "Certify/Tests/Loop/Dump.lean"
        ld = "/lib64/ld-linux-x86-64.so.2"
        self.both([clone(100, 300), execve(300, ld, ["ld.so", LEAN, "-M0", "--run", dump], envp), exited(300)], "ran the dynamic loader ", "which runs a program no exec shows")
        script = pathlib.Path(self.root) / "x.lean"
        script.write_text(f"#!{LEAN} --run\ndef main : IO Unit := pure ()\n")
        self.both([clone(100, 300), execve(300, str(script), ["x.lean"], envp), exited(300)], f"process 300 ran {script}")

    def test_lake_cache_key_redacted(self):
        # No LAKE* variable is kept: a cache key is redacted like any other value.
        raw = pathlib.Path(self.root) / "raw.txt"
        raw.write_text("\n".join([execve(100, LAKE, LAKE_ARGV, ["LAKE_CACHE_KEY=dummy-key-123", "LAKE_HOME=/x"]), exited(100)]) + "\n")
        for checker, kept in ((HERE / "lean-cap-check.py", False), *(((pathlib.Path(OLD), True),) if OLD else ())):
            out = pathlib.Path(self.root) / "capture.strace.gz"
            p = subprocess.run([sys.executable, "-I", str(checker), "--redact", str(raw), str(out)], capture_output=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            with gzip.open(out, "rt") as f:
                text = f.read()
            self.assertEqual(hx("dummy-key-123")[1:-1] in text, kept, checker)

    def test_side_outputs_pass(self):
        # Control: the capped compile's .olean.server, .olean.private and .ir through their own
        # temporary files pass, with their bytes checked.
        o = self.olean("Certify.Main")
        stem = o.removesuffix(".olean")
        path, argv, envp = self.argv("Certify.Main")
        extra = []
        os.makedirs(os.path.dirname(o), exist_ok=True)
        for k, f in enumerate((o + ".server", o + ".private", stem + ".ir")):
            tmp = f"{f}.tmp.200"
            data = f"side {k}".encode()
            extra += [open_write(200, self.root, tmp, 5 + k), write(200, 5 + k, tmp, data), rename(200, tmp, f)]
            pathlib.Path(f).write_bytes(data)
        self.trace("Certify.Main")
        self.setup("Certify.Main")
        lines = [execve(100, LAKE, LAKE_ARGV, ["HOME=/home/ubuntu"]), clone(100, 200), execve(200, path, argv, envp), *self.writes(200, argv), *extra, exited(200), exited(100)]
        cap = pathlib.Path(self.root) / "side.txt"
        cap.write_text("\n".join(lines) + "\n")
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [str(cap)]), ([], []))
        pathlib.Path(o + ".server").write_bytes(b"forged")
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [str(cap)])[1], [f"{o}.server: its bytes are not what the capped root compile of the toolchain's lean that put it in place wrote"])


class Round14(unittest.TestCase):
    """Round 14's review, fail-first: each attack is refused here. With OLD14_CHECKER set to round
    14's lean-cap-check.py, each also runs through it on the same capture (round 14 traced every
    call these use) and must pass there, which is what the review found."""

    setUp = CapCheck.setUp
    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused

    def both(self, cap, *want, module="Certify.Main"):
        """Runs the checker on CAP, a capture of a capped build of MODULE: it must fail with each of
        WANT; round 14's (OLD14_CHECKER) must pass it."""
        log = pathlib.Path(self.root) / "build.log"
        log.write_text("\n".join([BUILT, self.line(module)]) + "\n")
        p = self.script("--lean", LEAN, "--execve", cap, str(log), "6000")
        self.assertEqual(p.returncode, 1, p.stderr)
        for w in want:
            self.assertIn(w, p.stderr)
        if OLD14:
            q = subprocess.run([sys.executable, "-I", OLD14, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 0, q.stderr)
        return p.stderr

    def build(self, extra=(), module="Certify.Main"):
        self.trace(module)
        self.setup(module)
        return self.capture([self.argv(module)], extra=extra)

    def bin(self, name="certify"):
        return f"{self.root}/.lake/build/bin/{name}"

    def obj(self, module="Certify.Main"):
        return f"{self.root}/.lake/build/ir/{module.replace('.', '/')}.c.o.export"

    def put(self, pid, path, data, n=3):
        """PID writes DATA to PATH in one write; the bytes go on disk too."""
        pathlib.Path(path).parent.mkdir(parents=True, exist_ok=True)
        pathlib.Path(path).write_bytes(data)
        return [open_write(pid, self.root, path, n), write(pid, n, path, data)]

    def test_second_capped_lean(self):
        # (1) A second Lean, capped like the logged compile and with its argv, puts its own olean
        # (a prebuilt one) over the logged compile's output.
        o = self.olean("Certify.Main")
        path, argv, envp = self.argv("Certify.Main")
        extra = [clone(100, 300), execve(300, path, argv, envp), *self.writes(300, argv), exited(300)]
        self.both(self.build(extra), f"{o} is the output of another process", f"{o} is the output of two compiles, processes 200 and 300")

    def test_binary_overwrite(self):
        # (3) A hook overwrites bin/certifyTest, which round 14's zones did not cover.
        _, _, envp = self.argv("Certify.Main")
        b = self.bin("certifyTest")
        extra = [clone(100, 300), execve(300, sys.executable, ["python3"], envp), *self.put(300, b, b"forged"), exited(300)]
        self.both(self.build(extra), f"opened to write {b}, a binary only the toolchain's ld.lld", f"{b}: no captured clang or ld.lld the root lake ran put it in place")

    def test_object_overwrite(self):
        # (3) The same for an object Lake links from.
        _, _, envp = self.argv("Certify.Main")
        x = self.obj()
        extra = [clone(100, 300), execve(300, sys.executable, ["python3"], envp), *self.put(300, x, b"forged"), exited(300)]
        self.both(self.build(extra), f"opened to write {x}, an object only the toolchain's clang", f"{x}: no captured clang or ld.lld the root lake ran put it in place")

    def test_renamed_loader(self):
        # (4a) A copy of the system's dynamic loader under a name no loader has runs lean -M0 --run.
        ld = next((p for p in ("/lib64/ld-linux-x86-64.so.2", "/lib/ld-linux-aarch64.so.1") if os.path.isfile(p)), None)
        if ld is None:
            self.skipTest("no dynamic loader at its usual path")
        runner = pathlib.Path(self.root) / "tool" / "runner"
        runner.parent.mkdir()
        shutil.copy(ld, runner)
        _, _, envp = self.argv("Certify.Main")
        run = ["runner", LEAN, "-M0", "--run", "Certify/Tests/Loop/Dump.lean"]
        extra = [clone(100, 300), execve(300, str(runner), run, envp), exited(300)]
        self.both(self.build(extra), f"ran the dynamic loader {runner}, which runs a program no exec shows")
        # Control: a static PIE (a shared object with no interpreter, as elan is) is a program, not
        # a loader.
        pie = pathlib.Path(self.root) / "tool" / "pie"
        pie.write_bytes(b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<H", 3) + bytes(46))
        extra = [clone(100, 300), execve(300, str(pie), ["pie"], envp), exited(300)]
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [self.build(extra)])[1], [])

    def test_root_environment(self):
        # (4b) The root lake runs with a variable receipt.sh's env -i does not pass.
        cap = self.build()
        lines = pathlib.Path(cap).read_text().splitlines()
        lines[0] = execve(100, LAKE, LAKE_ARGV, ["HOME=/home/ubuntu", "LAKE_CACHE_KEY=dummy-key-123"])
        pathlib.Path(cap).write_text("\n".join(lines) + "\n")
        self.both(cap, "its root lake ran with LAKE_CACHE_KEY in its environment, which receipt.sh's env -i does not pass")

    def test_sealed_copy(self):
        # (2) What consumers read is a root-owned copy: one the build's user owns, or whose bytes
        # differ from the snapshot, fails.
        build = pathlib.Path(self.root) / ".lake" / "build"
        for rel, data in (("lib/lean/Certify/Main.olean", b"olean"), ("ir/Certify/Main.c", b"c"), ("bin/certify", b"elf")):
            (build / rel).parent.mkdir(parents=True, exist_ok=True)
            (build / rel).write_bytes(data)
        snap = pathlib.Path(self.root) / "snapshot.json"
        snap.write_text(json.dumps(lcc.snapshot(self.root)))
        then = json.loads(snap.read_text())
        sealed = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(subprocess.run, ["sudo", "-n", "rm", "-rf", str(sealed)], capture_output=True)
        for sub in ("lib/lean", "ir", "bin"):
            shutil.copytree(build / sub, sealed / sub)
        ps = lcc.sealed_problems(then, str(sealed))
        self.assert_refused(ps, f"{sealed}/bin/certify: not owned by root and writable by no one else", f"{sealed}: not a directory owned by root")
        self.assertFalse(any("the sealed copy has" in p for p in ps), ps)
        (sealed / "bin" / "certify").write_bytes(b"forged")
        self.assert_refused(lcc.sealed_problems(then, str(sealed)), "bin/certify: the sealed copy has")
        if OLD14:
            q = subprocess.run([sys.executable, "-I", OLD14, "--verify-sealed", str(snap), str(sealed)], capture_output=True, text=True)
            self.assertEqual(q.returncode, 2, q.stderr)
        if subprocess.run(["sudo", "-n", "true"], capture_output=True).returncode != 0:
            self.skipTest("no sudo: the root-owned copy is checked in the receipt")
        (sealed / "bin" / "certify").write_bytes(b"elf")
        subprocess.run(["sudo", "-n", "chown", "-R", "root:root", str(sealed)], check=True)
        subprocess.run(["sudo", "-n", "chmod", "-R", "a+rX,go-w,u-w", str(sealed)], check=True)
        p = self.script("--verify-sealed", str(snap), str(sealed))
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(lcc.sealed_problems(then, str(sealed)), [])

    def test_toolchain_writers_pass(self):
        # Control: Lake's own files by the root lake; an object by the toolchain's clang the root
        # lake ran with -o it, through clang's temporary file; a binary by the toolchain's ld.lld
        # (args in a response file) that such a clang ran, through its temporary file, removing
        # a stale one.
        _, _, envp = self.argv("Certify.Main")
        x, b = self.obj(), self.bin()
        xtmp, btmp = x.replace(".c.o.export", ".c.o-1a2b.export.tmp"), b + ".tmp1a2b3c4"
        lake = []
        for k, f in enumerate((b + ".hash", b + ".rsp", b + ".trace", x.removesuffix(".o.export") + ".hash", x + ".hash", x.removesuffix(".c.o.export") + ".setup.json")):
            lake += self.put(100, f, b"lake", 10 + k)
        compile_ = [clone(100, 400), execve(400, CLANG, ["clang", "-c", "-o", x, f"{x.removesuffix('.o.export')}", "-O3"], envp), *self.put(400, xtmp, b"obj"), rename(400, xtmp, x), exited(400)]
        link = [
            clone(100, 410),
            execve(410, CLANG, ["clang", "-o", b, "@" + b + ".rsp"], envp),
            clone(410, 411),
            execve(411, LLD, ["ld.lld", "@/tmp/response-1"], envp),
            *self.put(411, btmp, b"elf"),
            rename(411, btmp, b),
            f"411   unlink({hx(b + '.tmp5d6e7f8')}) = 0",
            exited(411),
            exited(410),
        ]
        os.replace(xtmp, x)
        os.replace(btmp, b)
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [self.build([*lake, *compile_, *link])])[1], [])
        # Negatives: clang run with another -o, or ld.lld run by the root lake itself.
        bad = [clone(100, 400), execve(400, CLANG, ["clang", "-c", "-o", x + ".other"], envp), *self.put(400, xtmp, b"obj"), rename(400, xtmp, x), exited(400)]
        self.assert_refused(self.captured([BUILT, self.line("Certify.Main")], [self.build(bad)])[1], f"opened to write {xtmp}, an object only the toolchain's clang")
        bad = [clone(100, 411), execve(411, LLD, ["ld.lld", "@/tmp/response-1"], envp), *self.put(411, btmp, b"elf"), rename(411, btmp, b), exited(411)]
        self.assert_refused(self.captured([BUILT, self.line("Certify.Main")], [self.build(bad)])[1], f"opened to write {btmp}, a binary only the toolchain's ld.lld")


OLD15 = os.environ.get("OLD15_CHECKER")


def sudo() -> bool:
    return subprocess.run(["sudo", "-n", "true"], capture_output=True).returncode == 0


def real_toolchain() -> str | None:
    """The prefix of the lean on PATH, whose clang links the relink cases; None without one."""
    if shutil.which("lean") is None:
        return None
    p = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True)
    prefix = os.path.realpath(p.stdout.strip()) if p.returncode == 0 else ""
    return prefix if os.path.isfile(os.path.join(prefix, "bin", "clang")) else None


class Round15(unittest.TestCase):
    """Round 15's review, fail-first: each attack is refused here. With OLD15_CHECKER set to round
    15's lean-cap-check.py, the attacks it can be given (--execve, --verify-sealed) also run through
    it and must pass there, which is what the review found: a binary linked otherwise than from its
    response file, a sealed copy below a directory the build's user can write (moved aside and
    replaced), and a binary whose bytes are not the link of its objects. The rest test what binds
    the consumers' input: the files the check bound against the snapshot (snapshot_problems), the
    sealed tree (--tree, --verify-tree), its ancestors, and --relink's refusals."""

    setUp = CapCheck.setUp
    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    bin = Round14.bin
    obj = Round14.obj
    put = Round14.put

    def linked(self, link_argv=None):
        """A capture of a capped build that compiles an object and links bin/certify from it: lake
        writes bin/certify.rsp, the toolchain's clang the object, and a clang run with LINK_ARGV
        (Lake's ["clang", "-o", BIN, "@BIN.rsp"] by default) runs ld.lld, which writes the binary."""
        _, _, envp = self.argv("Certify.Main")
        x, b = self.obj(), self.bin()
        xtmp, btmp = x.replace(".c.o.export", ".c.o-1a2b.export.tmp"), b + ".tmp1a2b3c4"
        lake = self.put(100, b + ".rsp", ('"' + x + '"\n').encode(), 10)
        compile_ = [clone(100, 400), execve(400, CLANG, ["clang", "-c", "-o", x, x.removesuffix(".o.export"), "-O3"], envp), *self.put(400, xtmp, b"obj"), rename(400, xtmp, x), exited(400)]
        link = [
            clone(100, 410),
            execve(410, CLANG, link_argv or ["clang", "-o", b, "@" + b + ".rsp"], envp),
            clone(410, 411),
            execve(411, LLD, ["ld.lld", "@/tmp/response-1"], envp),
            *self.put(411, btmp, b"elf"),
            rename(411, btmp, b),
            exited(411),
            exited(410),
        ]
        os.replace(xtmp, x)
        os.replace(btmp, b)
        return self.build([*lake, *compile_, *link])

    def test_linker_argv(self):
        # (3) A binary linked from arguments on clang's command line, not its response file, which
        # --relink links again from: round 15 credits it.
        b, x = self.bin(), self.obj()
        cap = self.linked(["clang", "-o", b, x, "-fuse-ld=lld"])
        self.assert_refused(self.captured([BUILT, self.line("Certify.Main")], [cap])[1], f"{b}: process 410 linked it as clang -o {b} {x} -fuse-ld=lld, not as clang -o {b} @{b}.rsp")
        if OLD15:
            log = pathlib.Path(self.root) / "build.log"
            log.write_text("\n".join([BUILT, self.line("Certify.Main")]) + "\n")
            q = subprocess.run([sys.executable, "-I", OLD15, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 0, q.stderr)
        # Control: Lake's form passes.
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [self.linked()])[1], [])

    def test_bound_and_snapshot(self):
        # The check binds the olean, the object and the response file by their bytes and the binary
        # for --relink; a snapshot with any of them changed, or with an object or binary it did not
        # bind, fails.
        cap = self.linked()
        roots, traces, problems = self.run_check([BUILT, self.line("Certify.Main")])
        bound = {}
        _, ps = lcc.check_captured(roots, traces, [self.read(cap)], "6000", self.root, None, bound)
        self.assertEqual(problems + ps, [])
        b, x, o = self.bin(), self.obj(), self.olean("Certify.Main")
        self.assertEqual(set(bound), {o, x, b, b + ".rsp"})
        self.assertIsNone(bound[b])
        self.assertEqual(lcc.snapshot_problems(lcc.snapshot(self.root), bound, self.root), [])
        for path, data in ((x, b"other obj"), (b + ".rsp", b'"/elsewhere.c.o.export"\n'), (o, b"other olean")):
            old = pathlib.Path(path).read_bytes()
            pathlib.Path(path).write_bytes(data)
            self.assert_refused(lcc.snapshot_problems(lcc.snapshot(self.root), bound, self.root), f"{path}: the snapshot has")
            pathlib.Path(path).write_bytes(old)
        for extra in (x.replace("Main", "Other"), self.bin("other"), b + "2.rsp"):
            pathlib.Path(extra).write_bytes(b"added")
            self.assert_refused(lcc.snapshot_problems(lcc.snapshot(self.root), bound, self.root), f"{os.path.relpath(extra, self.root)}: in the snapshot but not a file the check bound")
            os.unlink(extra)
        self.assertEqual(lcc.snapshot_problems(lcc.snapshot(self.root), bound, self.root), [])

    def test_tree(self):
        # --tree refuses a link out of the tree, a file the user owns, and anything but files,
        # directories and links; its lines change with any byte, mode or entry.
        d = pathlib.Path(self.root) / "t"
        (d / "sub").mkdir(parents=True)
        (d / "sub" / "f").write_bytes(b"data")
        (d / "in").symlink_to("sub/f")
        (d / "out").symlink_to("/etc/hostname")
        os.mkfifo(d / "fifo")
        lines, ps = lcc.tree(str(d))
        self.assert_refused(ps, f"{d}/out: a link to /etc/hostname, outside {d}", f"{d}/fifo: neither a file, a directory nor a link", f"{d}/sub/f: not owned by root and writable by no one else", f"{self.root}, above {d}: not a directory owned by root")
        self.assertFalse(any(p.startswith(f"{d}/in:") for p in ps), ps)
        self.assertEqual(lcc.tree(str(d))[0], lines)
        (d / "sub" / "f").write_bytes(b"datb")
        self.assertNotEqual(lcc.tree(str(d))[0], lines)
        os.chmod(d / "sub" / "f", 0o600)
        (d / "sub" / "f").write_bytes(b"data")
        self.assertNotEqual(lcc.tree(str(d))[0], lines)
        p = self.script("--tree", str(d), str(pathlib.Path(self.root) / "t.gz"))
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertFalse((pathlib.Path(self.root) / "t.gz").exists())
        if not sudo():
            self.skipTest("no sudo: the root-owned tree is checked in the receipt")
        sealed = subprocess.run(["sudo", "-n", "mktemp", "-d", "/tmp/sealed-test.XXXXXX"], capture_output=True, text=True, check=True).stdout.strip()
        self.addCleanup(subprocess.run, ["sudo", "-n", "rm", "-rf", sealed], capture_output=True)
        subprocess.run(["sudo", "-n", "cp", "-R", str(d / "sub"), sealed + "/sub"], check=True)
        subprocess.run(["sudo", "-n", "ln", "-s", "sub/f", sealed + "/in"], check=True)
        subprocess.run(["sudo", "-n", "chmod", "-R", "a+rX,go-w,u-w", sealed], check=True)
        subprocess.run(["sudo", "-n", "chmod", "755", sealed], check=True)
        out = str(pathlib.Path(self.root) / "s.gz")
        p = self.script("--tree", sealed, out)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(self.script("--verify-tree", out, sealed).returncode, 0)
        subprocess.run(["sudo", "-n", "sh", "-c", f"chmod u+w {sealed}/sub/f && printf x >> {sealed}/sub/f && chmod u-w {sealed}/sub/f"], check=True)
        p = self.script("--verify-tree", out, sealed)
        self.assertEqual(p.returncode, 1)
        self.assertIn(f"{sealed} changed since {out}", p.stderr)

    def test_ancestors(self):
        # (2) A root-owned sealed copy below a directory the build's user owns: the user moves it
        # aside and puts its own where it was. --verify-sealed refuses it; round 15's passes it.
        self.assertEqual(lcc.ancestor_problems("/usr/bin/env"), [])
        self.assert_refused(lcc.ancestor_problems(f"{self.root}/a/b"), f"{self.root}/a: not there")
        self.assert_refused(lcc.ancestor_problems(f"{self.root}/a"), f"{self.root}, above {self.root}/a: not a directory owned by root")
        if not sudo():
            self.skipTest("no sudo: the root-owned copy is checked in the receipt")
        build = pathlib.Path(self.root) / ".lake" / "build"
        for rel, data in (("lib/lean/Certify/Main.olean", b"olean"), ("ir/Certify/Main.c", b"c"), ("bin/certify", b"elf")):
            (build / rel).parent.mkdir(parents=True, exist_ok=True)
            (build / rel).write_bytes(data)
        snap = pathlib.Path(self.root) / "snapshot.json"
        snap.write_text(json.dumps(lcc.snapshot(self.root)))
        then = json.loads(snap.read_text())
        parent = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(subprocess.run, ["sudo", "-n", "rm", "-rf", str(parent)], capture_output=True)
        sealed = parent / "sealed"
        sealed.mkdir()
        for sub in ("lib/lean", "ir", "bin"):
            shutil.copytree(build / sub, sealed / sub)
        subprocess.run(["sudo", "-n", "chown", "-R", "root:root", str(sealed)], check=True)
        subprocess.run(["sudo", "-n", "chmod", "-R", "a+rX,go-w,u-w", str(sealed)], check=True)
        self.assert_refused(lcc.sealed_problems(then, str(sealed)), f"{parent}, above {sealed}: not a directory owned by root")
        if OLD15:
            q = subprocess.run([sys.executable, "-I", OLD15, "--verify-sealed", str(snap), str(sealed)], capture_output=True, text=True)
            self.assertEqual(q.returncode, 0, q.stderr)
        # The attack: the user renames the root-owned copy and puts its own in its place.
        os.rename(sealed, parent / "moved")
        shutil.copytree(parent / "moved", sealed)
        (sealed / "bin" / "certify").chmod(0o644)
        (sealed / "bin" / "certify").write_bytes(b"forged")
        self.assert_refused(lcc.sealed_problems(then, str(sealed)), f"{sealed}/bin/certify: not owned by root")

    def relink_ws(self, tc: str) -> tuple[pathlib.Path, dict]:
        """A workspace whose bin/prog the toolchain TC's clang linked from ir/M.c.o.export as Lake
        links (`clang -o BIN @BIN.rsp`), and its snapshot."""
        ws = pathlib.Path(self.root) / "orig"
        build = ws / ".lake" / "build"
        (build / "ir").mkdir(parents=True)
        (build / "bin").mkdir()
        c = build / "ir" / "M.c"
        c.write_text("int main(void) { return 0; }\n")
        obj = build / "ir" / "M.c.o.export"
        subprocess.run([f"{tc}/bin/clang", "-c", "-o", str(obj), str(c)], check=True)
        rsp = build / "bin" / "prog.rsp"
        rsp.write_text("".join(f'"{a}"\n' for a in (str(obj), "-nostdlib", "-Wl,-e,main")))
        subprocess.run([f"{tc}/bin/clang", "-o", str(build / "bin" / "prog"), "@" + str(rsp)], env={"PATH": f"{tc}/bin"}, check=True)
        return ws, lcc.snapshot(str(ws))

    def test_relink(self):
        # (3) The binary consumers run must be the link of the objects the check bound: --relink
        # links it again in the sealed copy and requires the snapshot's bytes. A binary forged in
        # both the build and its snapshot passes round 15's --verify-sealed and fails here.
        tc = real_toolchain()
        if tc is None:
            self.skipTest("no Lean toolchain on PATH with its clang")
        ws, then = self.relink_ws(tc)
        sealed = pathlib.Path(self.root) / "sealed" / "ws"
        shutil.copytree(ws, sealed, symlinks=True)
        self.assertEqual(lcc.relink_problems(then, str(sealed), str(ws), tc, tc), (1, []))
        prog = ws / ".lake" / "build" / "bin" / "prog"
        prog.write_bytes(prog.read_bytes() + b"\0forged")
        (sealed / ".lake" / "build" / "bin" / "prog").write_bytes(prog.read_bytes())
        forged = lcc.snapshot(str(ws))
        n, ps = lcc.relink_problems(forged, str(sealed), str(ws), tc, tc)
        self.assertEqual(n, 0)
        self.assert_refused(ps, "bin/prog: linked again from its sealed objects it is")
        if OLD15 and sudo():
            snap = pathlib.Path(self.root) / "forged.json"
            snap.write_text(json.dumps(forged))
            copy = pathlib.Path(tempfile.mkdtemp())
            self.addCleanup(subprocess.run, ["sudo", "-n", "rm", "-rf", str(copy)], capture_output=True)
            for sub in ("lib/lean", "ir", "bin"):
                src = sealed / ".lake" / "build" / sub
                if src.exists():
                    shutil.copytree(src, copy / sub)
                else:
                    (copy / sub).mkdir(parents=True)
            subprocess.run(["sudo", "-n", "chown", "-R", "root:root", str(copy)], check=True)
            subprocess.run(["sudo", "-n", "chmod", "-R", "a+rX,go-w,u-w", str(copy)], check=True)
            q = subprocess.run([sys.executable, "-I", OLD15, "--verify-sealed", str(snap), str(copy)], capture_output=True, text=True)
            self.assertEqual(q.returncode, 0, q.stderr)

    def test_relink_refusals(self):
        # --relink links nothing from a response file that names another response file or a path in
        # neither the build's ir nor the toolchain, or that is not the snapshot's.
        tc = real_toolchain()
        if tc is None:
            self.skipTest("no Lean toolchain on PATH with its clang")
        ws, then = self.relink_ws(tc)
        rsp = ws / ".lake" / "build" / "bin" / "prog.rsp"
        good = rsp.read_text()
        cases = (
            ('"@/tmp/more.rsp"', "bin/prog.rsp: @/tmp/more.rsp names a response file"),
            ('"-Wl,@/tmp/more.rsp"', "bin/prog.rsp: -Wl,@/tmp/more.rsp names a response file"),
            ('"/home/x/evil.o"', "bin/prog.rsp: /home/x/evil.o names a path in neither the build's ir nor the toolchain"),
            ("bare", "bin/prog.rsp: a line this check cannot read"),
        )
        for line, want in cases:
            rsp.write_text(good + line + "\n")
            self.assert_refused(lcc.relink_problems(lcc.snapshot(str(ws)), str(ws), str(ws), tc, tc)[1], want)
            self.assert_refused(lcc.relink_problems(then, str(ws), str(ws), tc, tc)[1], "bin/prog: its response file is not the snapshot's")
        rsp.write_text(good)
        self.assertEqual(lcc.relink_problems(then, str(ws), str(ws), tc, tc), (1, []))


def lseek(pid: int, n: int, path: str, off: int, result: str | None = None) -> str:
    """An lseek of fd N open on PATH to OFF, as strace -y prints it."""
    return f"{pid:<5} lseek({fd(n, path)}, {off}, SEEK_SET) = {off if result is None else result}"


OLD16 = os.environ.get("OLD16_CHECKER")


class Round16(unittest.TestCase):
    """Round 16's first receipt: clang's ELF writer writes an object front to back, then seeks back
    and fills in the header's section-table offset (8 bytes at 40) and index (2 bytes at 62), which
    it first wrote as zeros. Without lseek in the trace set those writes look appended, so every
    object failed (with OLD16_CHECKER, that checker must still refuse this capture). The check now
    follows lseek and credits each byte to the last write over it, and only over zeros."""

    setUp = CapCheck.setUp
    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    bin = Round14.bin
    obj = Round14.obj
    put = Round14.put

    HEAD = b"\x7fELF" + b"h" * 36 + bytes(8) + b"h" * 14 + bytes(2)
    BODY = b"section data " * 50

    def patched(self, head=HEAD, final=None, seek=None, patches=((40, b"\x40\x02\0\0\0\0\0\0"), (62, b"\x07\0"))):
        """A capture of a capped build in which clang writes the object (HEAD, then BODY) to its
        temporary file, seeks back to fill in PATCHES and seeks to the end after each (SEEK, when
        given, is the first seek's result), and puts it in place; FINAL, when given, is on disk."""
        _, _, envp = self.argv("Certify.Main")
        x, b = self.obj(), self.bin()
        xtmp, btmp = x.replace(".c.o.export", ".c.o-1a2b.export.tmp"), b + ".tmp1a2b3c4"
        data = bytearray(head + self.BODY)
        writes = [open_write(400, self.root, xtmp, 5), write(400, 5, xtmp, head), write(400, 5, xtmp, self.BODY)]
        for i, (off, p) in enumerate(patches):
            data[off : off + len(p)] = p
            writes += [lseek(400, 5, xtmp, off, seek if i == 0 else None), write(400, 5, xtmp, p), lseek(400, 5, xtmp, len(data))]
        pathlib.Path(xtmp).parent.mkdir(parents=True, exist_ok=True)
        pathlib.Path(xtmp).write_bytes(bytes(data) if final is None else final)
        lake = self.put(100, b + ".rsp", ('"' + x + '"\n').encode(), 10)
        compile_ = [clone(100, 400), execve(400, CLANG, ["clang", "-c", "-o", x, x.removesuffix(".o.export"), "-O3"], envp), *writes, rename(400, xtmp, x), exited(400)]
        link = [clone(100, 410), execve(410, CLANG, ["clang", "-o", b, "@" + b + ".rsp"], envp), clone(410, 411), execve(411, LLD, ["ld.lld", "@/tmp/response-1"], envp), *self.put(411, btmp, b"elf"), rename(411, btmp, b), exited(411), exited(410)]
        os.replace(xtmp, x)
        os.replace(btmp, b)
        return self.build([*lake, *compile_, *link]), bytes(data)

    def test_backpatch(self):
        cap, data = self.patched()
        self.assertEqual(pathlib.Path(self.obj()).read_bytes(), data)
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [cap])[1], [])
        if OLD16:
            log = pathlib.Path(self.root) / "build.log"
            log.write_text("\n".join([BUILT, self.line("Certify.Main")]) + "\n")
            q = subprocess.run([sys.executable, "-I", OLD16, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 1, q.stderr)
            self.assertIn(f"{self.obj()}: its bytes are not what the clang the root lake ran with -o it that put it in place wrote", q.stderr)

    def test_backpatch_refusals(self):
        # Bytes on disk other than the fill-in's, a fill-in over bytes that were not zeros, a seek
        # whose result the trace does not show, and a seek that leaves a hole: none is credited.
        x = self.obj()
        want = f"{x}: its bytes are not what the clang the root lake ran with -o it that put it in place wrote"
        _, data = self.patched()
        forged = bytearray(data)
        forged[41] ^= 1
        cases = (
            dict(final=bytes(forged)),
            dict(head=self.HEAD[:44] + b"\x01" + self.HEAD[45:]),
            dict(seek="-1 EINVAL (Invalid argument)"),
            dict(patches=((40, b"\x40\x02\0\0\0\0\0\0"), (len(data) + 4, b"tail"))),
        )
        for case in cases:
            with self.subTest(case=sorted(case)):
                cap, _ = self.patched(**case)
                self.assert_refused(self.captured([BUILT, self.line("Certify.Main")], [cap])[1], want)

    def test_writes_match(self):
        h = lambda b: hashlib.sha256(b).hexdigest()
        self.assertTrue(lcc.writes_match(b"abcdef", [(0, 3, h(b"abc")), (3, 3, h(b"def"))]))
        self.assertTrue(lcc.writes_match(b"", []))
        self.assertTrue(lcc.writes_match(b"xyz", [(0, 3, h(bytes(3))), (0, 3, h(b"xyz"))]))
        self.assertFalse(lcc.writes_match(b"abc", [(0, 3, h(b"abc")), (2, 3, h(b"cde"))]))
        self.assertFalse(lcc.writes_match(b"abcde", [(0, 3, h(b"abc")), (4, 1, h(b"e"))]))
        self.assertFalse(lcc.writes_match(b"xbc", [(0, 3, h(b"abc")), (0, 1, h(b"x"))]))
        self.assertTrue(lcc.writes_match(b"xbc", [(0, 3, h(b"\0bc")), (0, 1, h(b"x"))]))


class Round16b(unittest.TestCase):
    """Round 16's second receipt: --relink refused every root binary, since each also links the
    objects of the packages (in DEP/.lake/build/ir) and their static libraries (DEP/.lake/build/lib),
    which named a path in neither the build's ir nor the toolchain (OLD16_CHECKER: that checker's
    relink_problems still refuses them). Each package object a root binary links must now be what a
    clang the root lake ran with -o it wrote and put in place, the snapshot records it and each
    package library (dep:PATH), and --relink links them from the sealed workspace's copies, which
    must have the snapshot's bytes."""

    setUp = CapCheck.setUp
    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    bin = Round14.bin
    obj = Round14.obj
    put = Round14.put

    @staticmethod
    def manifest(root) -> None:
        doc = {
            "version": "1.1.0",
            "packagesDir": ".lake/packages",
            "packages": [
                {"type": "path", "name": "dep", "dir": "vendor/dep"},
                {"type": "git", "name": "mathlib", "url": "https://example.invalid/mathlib"},
            ],
        }
        pathlib.Path(root, "lake-manifest.json").write_text(json.dumps(doc))

    def dep_obj(self, root=None):
        return f"{root or self.root}/vendor/dep/.lake/build/ir/D.c.o.export"

    def dep_lib(self, root=None):
        return f"{root or self.root}/vendor/dep/.lake/build/lib/libdep.a"

    def ext_obj(self, root=None):
        return f"{root or self.root}/vendor/dep/.lake/build/E.o"

    def library(self, envp, lib_how="llvm-ar", members=None, cc_argv=None, cc_env=(), ar_env=(), as_parent="cc"):
        """The capture lines that build the package library: the system's cc (pid 430) compiles the
        extern object E through the system's assembler (pid 431, which opens it read-write as as
        does), then LIB_HOW writes the library: "llvm-ar" (the toolchain's llvm-ar the root lake ran,
        pid 440, through its temporary file), "lake" (the root lake itself) or "none" (on disk
        only). MEMBERS (default: D's and E's bytes) are the archive's members."""
        e, lib, d = self.ext_obj(), self.dep_lib(), self.dep_obj()
        pathlib.Path(e).parent.mkdir(parents=True, exist_ok=True)
        pathlib.Path(e).write_bytes(b"ext obj")
        data = ar_bytes(members if members is not None else [("D.c.o.export", b"dep obj"), ("E.o", b"ext obj")])
        cc = cc_argv or ["cc", "-c", "-o", e, e.removesuffix(".o") + ".c", "-O3", "-fPIC"]
        if as_parent == "cc":
            ext = [clone(100, 430), execve(430, CC, cc, [*envp, *cc_env]), clone(430, 431)]
        else:
            ext = [clone(100, 431)]
        ext += [
            execve(431, AS, ["as", "--64", "-o", e, "/tmp/ccAb12Cd.s"], [*envp, *cc_env]),
            f"431   openat({fd('AT_FDCWD', self.root)}, {hx(e)}, O_RDWR|O_CREAT|O_TRUNC, 0666) = {fd(3, e)}",
            write(431, 3, e, b"ext obj"),
            exited(431),
        ]
        ext += [exited(430)] if as_parent == "cc" else []
        pathlib.Path(lib).parent.mkdir(parents=True, exist_ok=True)
        if lib_how == "llvm-ar":
            tmp = lib + ".temp-archive-a1b2c3d.a"
            pathlib.Path(lib).unlink(missing_ok=True)
            out = [clone(100, 440), execve(440, LLVM_AR, ["llvm-ar", "rcs", lib, d, e], [*envp, *ar_env]), *self.put(440, tmp, data), rename(440, tmp, lib), exited(440)]
            os.replace(tmp, lib)
        elif lib_how == "lake":
            out = self.put(100, lib, data, 12)
        else:
            pathlib.Path(lib).write_bytes(data)
            out = []
        return ext + out

    def linked(self, how="clang", **opts):
        """A capture of a capped build linking bin/certify from the root's object, the package object
        D and the package library (library(), with OPTS): HOW is "clang" (a clang the root lake ran
        compiles D through its temporary file), "lake" (the root lake writes D itself) or "none" (D
        is on disk, never put in place in the capture)."""
        self.manifest(self.root)
        _, _, envp = self.argv("Certify.Main")
        x, b, d, lib = self.obj(), self.bin(), self.dep_obj(), self.dep_lib()
        xtmp, dtmp, btmp = x.replace(".c.o.export", ".c.o-1a2b.export.tmp"), d.replace(".c.o.export", ".c.o-3c4d.export.tmp"), b + ".tmp1a2b3c4"
        lake = self.put(100, b + ".rsp", "".join(f'"{a}"\n' for a in (x, d, lib)).encode(), 10)
        compile_ = [clone(100, 400), execve(400, CLANG, ["clang", "-c", "-o", x, x.removesuffix(".o.export"), "-O3"], envp), *self.put(400, xtmp, b"obj"), rename(400, xtmp, x), exited(400)]
        if how == "clang":
            dep = [clone(100, 420), execve(420, CLANG, ["clang", "-c", "-o", d, d.removesuffix(".o.export"), "-O3"], envp), *self.put(420, dtmp, b"dep obj"), rename(420, dtmp, d), exited(420)]
            os_moves = [(dtmp, d)]
        elif how == "lake":
            dep = self.put(100, d, b"dep obj", 11)
            os_moves = []
        else:
            pathlib.Path(d).parent.mkdir(parents=True, exist_ok=True)
            pathlib.Path(d).write_bytes(b"dep obj")
            dep, os_moves = [], []
        link = [
            clone(100, 410),
            execve(410, CLANG, ["clang", "-o", b, "@" + b + ".rsp"], envp),
            clone(410, 411),
            execve(411, LLD, ["ld.lld", "@/tmp/response-1"], envp),
            *self.put(411, btmp, b"elf"),
            rename(411, btmp, b),
            exited(411),
            exited(410),
        ]
        for src, dst in [(xtmp, x), *os_moves, (btmp, b)]:
            os.replace(src, dst)
        return self.build([*lake, *compile_, *dep, *self.library(envp, **opts), *link])

    def test_dep_builds(self):
        self.manifest(self.root)
        real = os.path.realpath(self.root)
        self.assertEqual(lcc.dep_builds(self.root), (f"{real}/vendor/dep/.lake/build", f"{real}/.lake/packages/mathlib/.lake/build"))
        # A shared packages directory, by link: named by the root's path, resolved by the tracker.
        shared = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, shared)
        (shared / "mathlib").mkdir()
        pathlib.Path(self.root, ".lake").mkdir(exist_ok=True)
        os.symlink(shared, pathlib.Path(self.root, ".lake", "packages"))
        self.assertEqual(lcc.dep_builds(self.root)[1], f"{real}/.lake/packages/mathlib/.lake/build")
        self.assertIn(f"{os.path.realpath(shared)}/mathlib/.lake/build", lcc.Context("6000", self.root, lcc.LeanIdentity(LEAN)).deps)
        for bad in ("../elsewhere", "/abs", ".", "", ".lake/build/x"):
            doc = {"packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "p", "dir": bad}]}
            pathlib.Path(self.root, "lake-manifest.json").write_text(json.dumps(doc))
            with self.subTest(dir=bad), self.assertRaises(ValueError):
                lcc.dep_builds(self.root)
        os.unlink(pathlib.Path(self.root, "lake-manifest.json"))
        self.assertEqual(lcc.dep_builds(self.root), ())

    def test_dep_object_credited(self):
        cap = self.linked()
        roots, traces, problems = self.run_check([BUILT, self.line("Certify.Main")])
        bound = {}
        _, ps = lcc.check_captured(roots, traces, [self.read(cap)], "6000", self.root, None, bound)
        self.assertEqual(problems + ps, [])
        d, lib = self.dep_obj(), self.dep_lib()
        self.assertEqual(bound[d], hashlib.sha256(b"dep obj").hexdigest())
        self.assertEqual(bound[lib], hashlib.sha256(pathlib.Path(lib).read_bytes()).hexdigest())
        self.assertEqual(self.captured([BUILT, self.line("Certify.Main")], [cap])[1], [])

    def test_dep_object_refusals(self):
        d = self.dep_obj()
        cap = self.linked("lake")
        self.assert_refused(self.captured([BUILT, self.line("Certify.Main")], [cap])[1], f"{d}, an object only the toolchain's clang, run by the root lake with -o {d}, may write")
        self.setUp()
        cap = self.linked("none")
        self.assert_refused(self.captured([BUILT, self.line("Certify.Main")], [cap])[1], f"{self.dep_obj()}: a package object a root binary links, but no captured clang the root lake ran put it in place")

    def test_dep_snapshot(self):
        cap = self.linked()
        roots, traces, _ = self.run_check([BUILT, self.line("Certify.Main")])
        bound = {}
        lcc.check_captured(roots, traces, [self.read(cap)], "6000", self.root, None, bound)
        d, lib = self.dep_obj(), self.dep_lib()
        taken = lcc.snapshot(self.root)
        self.assertEqual(taken["dep:vendor/dep/.lake/build/ir/D.c.o.export"]["sha256"], hashlib.sha256(b"dep obj").hexdigest())
        self.assertEqual(taken["dep:vendor/dep/.lake/build/lib/libdep.a"]["type"], "file")
        self.assertEqual(lcc.snapshot_problems(taken, bound, self.root), [])
        pathlib.Path(d).write_bytes(b"forged")
        self.assert_refused(lcc.snapshot_problems(lcc.snapshot(self.root), bound, self.root), f"{d}: the snapshot has")
        pathlib.Path(d).write_bytes(b"dep obj")
        unbound = {k: v for k, v in bound.items() if k != d}
        self.assert_refused(lcc.snapshot_problems(lcc.snapshot(self.root), unbound, self.root), "vendor/dep/.lake/build/ir/D.c.o.export: a package input or Lean artifact, in the snapshot but not a file the check bound")
        unbound = {k: v for k, v in bound.items() if k != lib}
        self.assert_refused(lcc.snapshot_problems(lcc.snapshot(self.root), unbound, self.root), "vendor/dep/.lake/build/lib/libdep.a: a package")
        good = pathlib.Path(lib).read_bytes()
        pathlib.Path(lib).write_bytes(good + b"\n")
        self.assert_refused(lcc.snapshot_problems(lcc.snapshot(self.root), bound, self.root), f"{lib}: the snapshot has")
        pathlib.Path(lib).write_bytes(good)
        os.unlink(lib)
        self.assert_refused(lcc.snapshot_problems(lcc.snapshot(self.root), bound, self.root), "vendor/dep/.lake/build/lib/libdep.a: a package input or Lean artifact, but the snapshot has {'type': 'missing'}")

    def relink_ws(self, tc: str) -> tuple[pathlib.Path, dict]:
        """A workspace whose bin/prog the toolchain TC's clang linked, as Lake links, from the root's
        ir/M.c.o.export, the path package's ir/D.c.o.export and its lib/libdep.a; and its snapshot."""
        ws = pathlib.Path(self.root) / "orig"
        build = ws / ".lake" / "build"
        (build / "ir").mkdir(parents=True)
        (build / "bin").mkdir()
        self.manifest(ws)
        dep = ws / "vendor" / "dep" / ".lake" / "build"
        (dep / "ir").mkdir(parents=True)
        (dep / "lib").mkdir()
        files = {build / "ir" / "M.c": "int d(void); int e(void); int main(void) { return d() + e(); }\n", dep / "ir" / "D.c": "int d(void) { return 0; }\n", dep / "E.c": "int e(void) { return 0; }\n"}
        for c, text in files.items():
            c.write_text(text)
            subprocess.run([f"{tc}/bin/clang", "-c", "-o", str(c) + (".o.export" if c.parent.name == "ir" else ".o"), str(c)], check=True)
        ar = f"{tc}/bin/llvm-ar" if os.path.isfile(f"{tc}/bin/llvm-ar") else shutil.which("ar")
        if ar is None:
            self.skipTest("no ar")
        subprocess.run([ar, "rcs", str(dep / "lib" / "libdep.a"), str(dep / "E.c.o")], check=True)
        rsp = build / "bin" / "prog.rsp"
        args = (str(build / "ir" / "M.c.o.export"), str(dep / "ir" / "D.c.o.export"), str(dep / "lib" / "libdep.a"), "-nostdlib", "-Wl,-e,main")
        rsp.write_text("".join(f'"{a}"\n' for a in args))
        subprocess.run([f"{tc}/bin/clang", "-o", str(build / "bin" / "prog"), "@" + str(rsp)], env={"PATH": f"{tc}/bin"}, check=True)
        return ws, lcc.snapshot(str(ws))

    def test_relink_deps(self):
        tc = real_toolchain()
        if tc is None:
            self.skipTest("no Lean toolchain on PATH with its clang")
        ws, then = self.relink_ws(tc)
        ws = pathlib.Path(os.path.realpath(ws))
        # The package's ir/D.c is a Lean artifact (lean -c writes it), so the snapshot records it too.
        self.assertEqual(sorted(k for k in then if k.startswith("dep:")), ["dep:vendor/dep/.lake/build/ir/D.c", "dep:vendor/dep/.lake/build/ir/D.c.o.export", "dep:vendor/dep/.lake/build/lib/libdep.a"])
        sealed = pathlib.Path(self.root) / "sealed" / "ws"
        shutil.copytree(ws, sealed, symlinks=True)
        self.assertEqual(lcc.relink_problems(then, str(sealed), str(ws), tc, tc), (1, []))
        d = str(ws / "vendor/dep/.lake/build/ir/D.c.o.export")
        if OLD16:
            snap = pathlib.Path(self.root) / "then.json"
            snap.write_text(json.dumps(then))
            q = subprocess.run([sys.executable, "-I", OLD16, "--relink", str(snap), str(sealed), str(ws), tc, tc], capture_output=True, text=True)
            self.assertEqual(q.returncode, 1, q.stderr)
            self.assertIn(f"bin/prog.rsp: {d} names a path in neither the build's ir nor the toolchain", q.stderr)
        # A dependency input the snapshot does not record, or not as the snapshot has it.
        less = {k: v for k, v in then.items() if not k.endswith("D.c.o.export")}
        self.assert_refused(lcc.relink_problems(less, str(sealed), str(ws), tc, tc)[1], f"bin/prog.rsp: {d} names a path in neither the build's ir nor the toolchain")
        sd = sealed / "vendor/dep/.lake/build/ir/D.c.o.export"
        good = sd.read_bytes()
        sd.write_bytes(good + b"\0")
        self.assert_refused(lcc.relink_problems(then, str(sealed), str(ws), tc, tc)[1], f"bin/prog.rsp: {sd} is not the snapshot's dep:vendor/dep/.lake/build/ir/D.c.o.export")
        sd.write_bytes(good)
        sl = sealed / "vendor/dep/.lake/build/lib/libdep.a"
        sl.write_bytes(sl.read_bytes() + b"\n")
        self.assert_refused(lcc.relink_problems(then, str(sealed), str(ws), tc, tc)[1], f"bin/prog.rsp: {sl} is not the snapshot's dep:vendor/dep/.lake/build/lib/libdep.a")
        shutil.rmtree(sealed)
        # A path that is not normalized is no package input, so the snapshot does not record it.
        rsp = ws / ".lake" / "build" / "bin" / "prog.rsp"
        odd = str(ws / "vendor/dep/.lake/build/ir/../ir/D.c.o.export")
        rsp.write_text(rsp.read_text().replace(d, odd))
        taken = lcc.snapshot(str(ws))
        self.assertNotIn("dep:vendor/dep/.lake/build/ir/../ir/D.c.o.export", taken)
        self.assert_refused(lcc.relink_problems(taken, str(ws), str(ws), tc, tc)[1], f"bin/prog.rsp: {odd} names a path in neither the build's ir nor the toolchain")



def ar_bytes(members, gnu=True) -> bytes:
    """An ar archive of MEMBERS ((name, bytes)), as GNU ar writes it (a symbol table, names ending
    in /, long names in the // table) or, with GNU false, as BSD ar does (#1/N names)."""
    def head(name: str, size: int) -> bytes:
        return f"{name:<16}{0:<12}{0:<6}{0:<6}{644:<8}{size:<10}".encode() + b"\x60\n"

    def pad(b: bytes) -> bytes:
        return b + (b"\n" if len(b) & 1 else b"")

    out, longs = [b"!<arch>\n"], b""
    if gnu:
        symtab = b"\0\0\0\0"
        out.append(head("/", len(symtab)) + pad(symtab))
        table = {}
        for name, _ in members:
            if len(name) > 15:
                table[name] = len(longs)
                longs += name.encode() + b"/\n"
        if longs:
            out.append(head("//", len(longs)) + pad(longs))
        for name, body in members:
            label = f"/{table[name]}" if name in table else name + "/"
            out.append(head(label, len(body)) + pad(body))
    else:
        for name, body in members:
            n = name.encode()
            out.append(head(f"#1/{len(n)}", len(n) + len(body)) + pad(n + body))
    return b"".join(out)


OLD17 = os.environ.get("OLD17_CHECKER")


class Round17(unittest.TestCase):
    """Round 16's review: the receipt bound each package object a root binary links, but its static
    libraries (evmyul's libleanffi.a, its members ffi.o, sha-256.o and sha3.o built by the system's
    cc) only by their bytes in the snapshot, whoever wrote them. Each such library must now be what
    the toolchain's llvm-ar the root lake ran wrote and put in place, each member byte for byte an
    object of the same package that a captured compile put in place: an ir object, or an extern
    object (X.o outside ir and lib) that the system's assembler, under the system's cc the root lake
    ran with -o it, wrote; cc, as and llvm-ar run with no loader variable, and cc with no option or
    variable naming other programs. With OLD17_CHECKER, that checker passes each refused capture."""

    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    bin = Round14.bin
    obj = Round14.obj
    put = Round14.put
    manifest = staticmethod(Round16b.manifest)
    dep_obj = Round16b.dep_obj
    dep_lib = Round16b.dep_lib
    ext_obj = Round16b.ext_obj
    library = Round16b.library
    linked = Round16b.linked

    def setUp(self):
        CapCheck.setUp(self)
        if not (os.path.isfile(CC) and os.path.isfile(AS)):
            self.skipTest("no /usr/bin/cc or /usr/bin/as")

    def both(self, cap, *want):
        """The checker refuses CAP with each of WANT, and round 16's (OLD17_CHECKER) passes it."""
        log = pathlib.Path(self.root) / "build.log"
        log.write_text("\n".join([BUILT, self.line("Certify.Main")]) + "\n")
        p = self.script("--lean", LEAN, "--execve", cap, str(log), "6000")
        self.assertEqual(p.returncode, 1, p.stderr)
        for w in want:
            self.assertIn(w, p.stderr)
        if OLD17:
            q = subprocess.run([sys.executable, "-I", OLD17, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 0, q.stderr)

    def test_library_passes(self):
        cap = self.linked()
        log = pathlib.Path(self.root) / "build.log"
        log.write_text("\n".join([BUILT, self.line("Certify.Main")]) + "\n")
        p = self.script("--lean", LEAN, "--execve", cap, str(log), "6000")
        self.assertEqual(p.returncode, 0, p.stderr)
        # BSD names read alike.
        self.setUp()
        cap = self.linked()
        lib = self.dep_lib()
        bsd = ar_bytes([("D.c.o.export", b"dep obj"), ("E.o", b"ext obj")], gnu=False)
        self.assertEqual(lcc.ar_members(bsd), lcc.ar_members(pathlib.Path(lib).read_bytes()))

    def test_library_writer(self):
        lib = self.dep_lib()
        self.both(self.linked(lib_how="lake"), f"{lib}, a package's static library only the toolchain's llvm-ar, run by the root lake with {lib} as its archive, may write")
        self.setUp()
        self.both(self.linked(lib_how="none"), f"{self.dep_lib()}: a package library a root binary links, but no captured toolchain's llvm-ar the root lake ran with it as its archive put it in place")
        self.setUp()
        self.both(self.linked(ar_env=("LD_PRELOAD=/tmp/x.so",)), "a package's static library only the toolchain's llvm-ar")

    def test_library_members(self):
        lib = self.dep_lib()
        # A member that is no object of the package put in place.
        self.both(self.linked(members=[("D.c.o.export", b"dep obj"), ("E.o", b"other")]), f"{lib}: its member E.o is not, byte for byte, what a captured writer of an object of its package with that name wrote")
        self.setUp()
        self.both(self.linked(members=[("evil.o", b"ext obj")]), f"{self.dep_lib()}: its member evil.o is not")
        # An extern object the root lake writes itself before the assembler does.
        cap = self.forged_extobj()
        self.both(cap, f"{self.ext_obj()}, an extern object only the system's assembler")
        # Bytes that are no archive this check reads.
        self.setUp()
        cap = self.linked()
        lib = self.dep_lib()
        thin = b"!<thin>\n"
        self.assertIsNone(lcc.ar_members(thin))
        pathlib.Path(lib).write_bytes(b"!<arch>\n" + b"x" * 7)
        self.both(cap, f"{lib}:")

    def forged_extobj(self):
        """A capture whose extern object E the root lake writes itself."""
        self.setUp()
        cap = self.linked()
        lines = pathlib.Path(cap).read_text().splitlines()
        e = self.ext_obj()
        lines.insert(1, open_write(100, self.root, e, 13))
        lines.insert(2, write(100, 13, e, b"forged!"))
        pathlib.Path(cap).write_text("\n".join(lines) + "\n")
        return cap

    def test_library_replaced(self):
        # The archive llvm-ar wrote, replaced on disk after the capture.
        cap = self.linked()
        lib = self.dep_lib()
        pathlib.Path(lib).write_bytes(ar_bytes([("D.c.o.export", b"dep obj"), ("E.o", b"ext obj"), ("F.o", b"more")]))
        self.both(cap, f"{lib}")

    def test_extobj_writer(self):
        def want():
            e = self.ext_obj()
            return f"{e}, an extern object only the system's assembler, run by the system's cc that the root lake ran with -o {e}"

        # The assembler the root lake runs directly, not under cc.
        self.both(self.linked(as_parent="lake"), want())
        # cc naming another program to run, or run with a loader variable or one naming programs.
        for name, kw in (
            ("-B", lambda e: {"cc_argv": ["cc", "-B/tmp/evil/", "-c", "-o", e, "E.c"]}),
            ("-wrapper", lambda e: {"cc_argv": ["cc", "-wrapper", "/tmp/w", "-c", "-o", e, "E.c"]}),
            ("-fplugin", lambda e: {"cc_argv": ["cc", "-fplugin=/tmp/p.so", "-c", "-o", e, "E.c"]}),
            ("@file", lambda e: {"cc_argv": ["cc", "@/tmp/opts", "-c", "-o", e, "E.c"]}),
            ("other -o", lambda e: {"cc_argv": ["cc", "-c", "-o", e + ".x", "E.c"]}),
            ("LD_PRELOAD", lambda e: {"cc_env": ("LD_PRELOAD=/tmp/x.so",)}),
            ("GCC_EXEC_PREFIX", lambda e: {"cc_env": ("GCC_EXEC_PREFIX=/tmp/evil/",)}),
            ("COMPILER_PATH", lambda e: {"cc_env": ("COMPILER_PATH=/tmp/evil",)}),
        ):
            with self.subTest(name):
                self.setUp()
                self.both(self.linked(**kw(self.ext_obj())), want())
        # The same cc with its own options passes.
        self.setUp()
        e = self.ext_obj()
        cap = self.linked(cc_argv=["cc", "-c", "-o", e, "E.c", "-I", "/w/include", "-O3", "-fPIC", "-Wall"])
        log = pathlib.Path(self.root) / "build.log"
        log.write_text("\n".join([BUILT, self.line("Certify.Main")]) + "\n")
        p = self.script("--lean", LEAN, "--execve", cap, str(log), "6000")
        self.assertEqual(p.returncode, 0, p.stderr)

    def test_dep_extern(self):
        deps = ("/w/vendor/dep/.lake/build",)
        b = deps[0]
        self.assertEqual(lcc.dep_extern(f"{b}/lib/libleanffi.a", deps), ("library", f"{b}/lib/libleanffi.a"))
        self.assertEqual(lcc.dep_extern(f"{b}/lib/libleanffi.a.temp-archive-Ab12cD3.a", deps), ("library", f"{b}/lib/libleanffi.a"))
        self.assertEqual(lcc.dep_extern(f"{b}/ffi.o", deps), ("extobj", f"{b}/ffi.o"))
        for none in (f"{b}/lib/lean/Foo.olean", f"{b}/ir/D.c.o.export", f"{b}/lib/lean/libx.a", "/w/.lake/build/ffi.o", f"{b}/deps/sha3/x.c"):
            with self.subTest(none):
                self.assertIsNone(lcc.dep_extern(none, deps))

    def test_ar_members(self):
        members = [("ffi.o", b"a"), ("sha-256.o", b"bb"), ("a-very-long-member-name.o", b"ccc")]
        self.assertEqual(lcc.ar_members(ar_bytes(members)), members)
        self.assertEqual(lcc.ar_members(ar_bytes(members, gnu=False)), members)
        self.assertEqual(lcc.ar_members(b"!<arch>\n"), [])
        for bad in (b"", b"!<thin>\n", b"!<arch>\n" + b"x" * 60, ar_bytes(members)[:-2], ar_bytes([("../x.o", b"a")], gnu=False)):
            with self.subTest(bad=bad[:20]):
                self.assertIsNone(lcc.ar_members(bad))

    def test_real_ar(self):
        tc = real_toolchain()
        if tc is None or not os.path.isfile(f"{tc}/bin/llvm-ar"):
            self.skipTest("no Lean toolchain with its llvm-ar")
        d = pathlib.Path(self.root) / "ar"
        d.mkdir()
        names = ["ffi.o", "sha-256.o", "sha3.o", "a-very-long-member-name.o"]
        for k, n in enumerate(names):
            (d / n).write_bytes(bytes([k]) * (k + 1))
        subprocess.run([f"{tc}/bin/llvm-ar", "rcs", str(d / "lib.a"), *(str(d / n) for n in names)], check=True)
        got = lcc.ar_members((d / "lib.a").read_bytes())
        self.assertEqual(got, [(n, bytes([k]) * (k + 1)) for k, n in enumerate(names)])


OLD18 = os.environ.get("OLD18_CHECKER")


def raw_read(pid: int, n: int, size: int, result: str | None = None) -> str:
    """A read of SIZE bytes from fd N, as strace -e raw=read prints it (hex, no path)."""
    return f"{pid:<5} read({n:#x}, 0x55d0a1b2c000, 0x1000) = {f'{size:#x}' if result is None else result}"


class Round18(unittest.TestCase):
    """Round 17's review: each member of a package library was checked against the extern object's
    bytes on disk, so an E.o swapped after the assembler wrote it and before llvm-ar read it passed
    (with OLD18_CHECKER, that checker passes the swap). Each member is now matched against what a
    captured writer wrote: the assembler's credit, which the check follows through its seeks and
    the reads (strace -e raw=read,readv,preadv2) that move its offset between them, and in which
    bytes no write covered must be zeros, since the assembler opened the file with O_TRUNC."""

    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    bin = Round14.bin
    obj = Round14.obj
    put = Round14.put
    manifest = staticmethod(Round16b.manifest)
    dep_obj = Round16b.dep_obj
    dep_lib = Round16b.dep_lib
    ext_obj = Round16b.ext_obj
    library = Round16b.library
    linked = Round16b.linked
    setUp = Round17.setUp

    def assembled(self, ops, data, member=None):
        """A capture whose assembler writes E by OPS in place of one write of "ext obj": ("w", bytes)
        writes, ("s", offset) seeks, ("r", n) reads n bytes and ("l", line) is a line of its own.
        DATA is E's bytes on disk and MEMBER (default DATA) the library's member E.o."""
        cap = self.linked(members=[("D.c.o.export", b"dep obj"), ("E.o", data if member is None else member)])
        e = self.ext_obj()
        pathlib.Path(e).write_bytes(data)
        lines = []
        for op, v in ops:
            if op == "w":
                lines.append(write(431, 3, e, v))
            elif op == "s":
                lines.append(lseek(431, 3, e, v))
            elif op == "r":
                lines.append(raw_read(431, 3, v))
            else:
                lines.append(v)
        old = write(431, 3, e, b"ext obj")
        text = pathlib.Path(cap).read_text()
        self.assertEqual(text.count(old + "\n"), 1)
        pathlib.Path(cap).write_text(text.replace(old + "\n", "".join(x + "\n" for x in lines)))
        return cap

    def verdict(self, cap):
        log = pathlib.Path(self.root) / "build.log"
        log.write_text("\n".join([BUILT, self.line("Certify.Main")]) + "\n")
        return self.script("--lean", LEAN, "--execve", cap, str(log), "6000")

    def passes(self, cap):
        p = self.verdict(cap)
        self.assertEqual(p.returncode, 0, p.stderr)

    def refused(self, cap, *want):
        """The checker refuses CAP with each of WANT and nothing else."""
        p = self.verdict(cap)
        self.assertEqual(p.returncode, 1, p.stderr)
        for w in want:
            self.assertIn(w, p.stderr)
        for line in p.stderr.splitlines():
            self.assertTrue(any(w in line for w in want), p.stderr)

    def both(self, cap, *want):
        """The checker refuses CAP with each of WANT, and round 17's (OLD18_CHECKER) passes it."""
        self.refused(cap, *want)
        if OLD18:
            log = pathlib.Path(self.root) / "build.log"
            q = subprocess.run([sys.executable, "-I", OLD18, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 0, q.stderr)

    def member(self):
        return f"{self.dep_lib()}: its member E.o is not, byte for byte, what a captured writer of an object of its package with that name wrote"

    def test_swapped(self):
        # The assembler wrote "ext obj"; E.o and the library's member are another object.
        self.both(self.assembled([("w", b"ext obj")], b"forged!"), self.member())
        self.setUp()
        self.passes(self.assembled([("w", b"ext obj")], b"ext obj"))
        # The member matches the assembler's writes even when E.o on disk is replaced afterwards.
        self.setUp()
        self.passes(self.assembled([("w", b"ext obj")], b"forged!", member=b"ext obj"))

    def test_reads_move(self):
        # as's pattern: zeros first, then back to the start, a read over them, and a write after it.
        data = b"\0" * 4 + b"XYZW" + b"abcd"
        ops = [("w", b"\0" * 8 + b"abcd"), ("s", 0), ("r", 4), ("w", b"XYZW")]
        self.passes(self.assembled(ops, data))
        # Without the read, the write lands at 0.
        self.setUp()
        self.refused(self.assembled([op for op in ops if op[0] != "r"], data), self.member())
        # A read whose result the trace does not show, or a preadv2, leaves no credit.
        for last in (raw_read(431, 3, 4, "?"), "431   preadv2(0x3, 0x7ffd1234, 0x1, 0x0, 0x0) = 0x4"):
            with self.subTest(last):
                self.setUp()
                self.refused(self.assembled([*ops[:2], ("l", last), ops[3]], data), self.member())
        # A read that failed moves nothing and keeps the credit (round 22's receipt): the read after
        # it moves the offset, so the write lands at 4.
        self.setUp()
        self.passes(self.assembled([*ops[:2], ("l", raw_read(431, 3, 0, "-1 (errno 4)")), ("r", 4), ops[3]], data))
        # Without that read, the write lands at 0 again.
        self.setUp()
        self.refused(self.assembled([*ops[:2], ("l", raw_read(431, 3, 0, "-1 (errno 4)")), ops[3]], data), self.member())

    def test_holes(self):
        # A gap the assembler seeked over reads as zeros.
        ops = [("w", b"ab"), ("s", 10), ("w", b"cd")]
        self.passes(self.assembled(ops, b"ab" + bytes(8) + b"cd"))
        # A gap of other bytes is no object it wrote.
        self.setUp()
        self.both(self.assembled(ops, b"ab\x01" + bytes(7) + b"cd"), self.member())
        # Nor are bytes past its last write.
        self.setUp()
        self.both(self.assembled(ops, b"ab" + bytes(8) + b"cd\0"), self.member())
        # Holes count only for an object its writer truncated.
        self.setUp()
        cap = self.assembled(ops, b"ab" + bytes(8) + b"cd")
        text = pathlib.Path(cap).read_text()
        pathlib.Path(cap).write_text(text.replace("O_RDWR|O_CREAT|O_TRUNC, 0666", "O_RDWR|O_CREAT, 0666"))
        self.refused(cap, self.member())

    def test_read_forms(self):
        e = self.ext_obj()
        # A read strace printed with its descriptor's path, not raw, is no capture this check reads.
        line = f"431   read({fd(3, e)}, \"\\x00\", 4096) = 1"
        p = self.verdict(self.assembled([("w", b"ext obj"), ("l", line)], b"ext obj"))
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn("not strace's raw form (-e raw=read,readv,preadv2)", p.stderr)
        # A read of E through a descriptor another program inherited moves the offset the
        # assembler writes at, so E has no credit.
        self.setUp()
        ops = [("l", clone(431, 432)), ("l", execve(432, CC, ["cc", "--version"], [])), ("l", raw_read(432, 3, 4)), ("l", exited(432)), ("w", b"ext obj")]
        self.refused(self.assembled(ops, b"ext obj"), self.member())
        # The trace sets name what receipt.sh passes strace.
        self.assertEqual(lcc.RAW_SET, ("read", "readv", "preadv2"))
        self.assertTrue(set(lcc.RAW_SET) <= set(lcc.TRACE_SET))


class Round19(unittest.TestCase):
    """Round 18's review: the kernel replay ran leanchecker under lake env, whose search path a
    package's file could shadow a root module in, and the receipt bound no package's Lean artifact,
    so a package olean from a cache or another process reached the replay unchecked (OLD18_CHECKER,
    round 18's checker, passes each refused capture). Each package artifact (lib/lean, ir) must now
    be what the toolchain's lean, run by the root lake to compile that package's module from its own
    source, wrote; each package shared library (lib/X.so) what a toolchain ld.lld under a clang the
    root lake ran with -o it put in place; each other file of a package's lib or ir (Lake's) the root
    lake's. The replay runs the pinned toolchain's leanchecker on a search path --replay-plan checks:
    no link, no ':', no module in two entries, every olean the sealed snapshot's."""

    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    put = Round14.put
    manifest = staticmethod(Round16b.manifest)
    verdict = Round18.verdict
    passes = Round18.passes

    def setUp(self):
        CapCheck.setUp(self)
        self.manifest(self.root)

    def both(self, cap, *want):
        """The checker refuses CAP with each of WANT (and what follows from it, such as the writes
        through the refused descriptor), and round 18's (OLD18_CHECKER) passes it."""
        p = self.verdict(cap)
        self.assertEqual(p.returncode, 1, p.stderr)
        for w in want:
            self.assertIn(w, p.stderr)
        if OLD18:
            log = pathlib.Path(self.root) / "build.log"
            q = subprocess.run([sys.executable, "-I", OLD18, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 0, q.stderr)

    def db(self):
        return f"{self.root}/vendor/dep/.lake/build"

    def artifact(self):
        return f"{self.db()}/lib/lean/D.olean"

    def dep_compile(self, pid=500, src=None, setup=None, parent=100):
        """The capture lines of PARENT (the root lake) running the toolchain's lean (PID) on the
        path package's module D from SRC (default the package's D.lean) with -o, -i and -c in the
        package's build, which it writes (the .olean through its temporary file), their bytes on
        disk too; SETUP, a --setup document it passes."""
        db, pkg = self.db(), f"{self.root}/vendor/dep"
        src = src or f"{pkg}/D.lean"
        pathlib.Path(src).parent.mkdir(parents=True, exist_ok=True)
        pathlib.Path(src).write_text("def d := 0\n")
        o, i, c = self.artifact(), f"{db}/lib/lean/D.ilean", f"{db}/ir/D.c"
        argv = ["lean", src, "-o", o, "-i", i, "-c", c, "--json"]
        if setup is not None:
            s = f"{db}/lib/lean/D.setup.json"
            pathlib.Path(s).parent.mkdir(parents=True, exist_ok=True)
            pathlib.Path(s).write_text(json.dumps(setup))
            argv[-1:-1] = ["--setup", s]
        tmp = f"{o}.tmp.{pid}"
        lines = [clone(parent, pid), execve(pid, LEAN, argv, [f"LEAN_PATH={db}/lib/lean", "HOME=/home/ubuntu"])]
        lines += [*self.put(pid, tmp, b"dep olean"), rename(pid, tmp, o)]
        os.replace(tmp, o)
        lines += [*self.put(pid, i, b"dep ilean", 4), *self.put(pid, c, b"dep c", 5), exited(pid)]
        return lines

    def so(self):
        return f"{self.db()}/lib/libdep_D.so"

    def linked_so(self, pid=530, argv=None):
        """The root lake's clang (PID - 10) compiling the package's object, the root lake writing the
        package's shared library's response file and running clang (PID) as Lake links it (clang
        -shared -o SO @SO.rsp, or ARGV), whose ld.lld writes it to its temporary file and renames
        that into place."""
        so, d = self.so(), f"{self.db()}/ir/D.c.o.export"
        tmp, dtmp = so + ".tmp5e6f7a8", d.replace(".c.o.export", ".c.o-3c4d.export.tmp")
        argv = argv or ["clang", "-shared", "-o", so, f"@{so}.rsp"]
        lines = [clone(100, pid - 10), execve(pid - 10, CLANG, ["clang", "-c", "-o", d, d.removesuffix(".o.export"), "-O3"], ["HOME=/home/ubuntu"])]
        lines += [*self.put(pid - 10, dtmp, b"dep obj"), rename(pid - 10, dtmp, d), exited(pid - 10)]
        os.replace(dtmp, d)
        lines += [*self.put(100, so + ".rsp", f'"{d}"\n'.encode(), 11)]
        lines += [clone(100, pid), execve(pid, CLANG, argv, ["HOME=/home/ubuntu"])]
        lines += [clone(pid, pid + 1), execve(pid + 1, LLD, ["ld.lld", "@/tmp/response-2"], ["HOME=/home/ubuntu"]), *self.put(pid + 1, tmp, b"shared elf")]
        lines += [rename(pid + 1, tmp, so), exited(pid + 1), exited(pid)]
        os.replace(tmp, so)
        return lines

    def what(self):
        return f"{self.artifact()}: process"

    def writer_rule(self):
        return "a package's Lean artifact only the toolchain's lean, run by the root lake to compile that package's module from its source to it, may write"

    def test_dep_compile_passes(self):
        self.passes(self.build(self.dep_compile()))
        self.setUp()
        self.passes(self.build(self.dep_compile(setup={"name": "D", "plugins": [], "importArts": {"D0": f"{self.db()}/lib/lean/D0.olean"}})))
        # Lake's own files of a package's build are the root lake's.
        self.setUp()
        self.passes(self.build([*self.dep_compile(), *self.put(100, f"{self.db()}/lib/lean/D.trace", b"{}", 9)]))

    def test_dep_artifact_writer(self):
        # (1b) The root lake (or any process but a package compile) puts a cached olean in place.
        o = self.artifact()
        extra = [*self.put(100, o, b"cached olean", 9), *self.put(100, f"{self.db()}/lib/lean/D.ilean", b"i", 10), *self.put(100, f"{self.db()}/ir/D.c", b"c", 11)]
        self.both(self.build(extra), self.writer_rule(), f"{o}: no toolchain lean the root lake ran", "D.ilean: no toolchain lean", "D.c: no toolchain lean")
        self.setUp()
        o = self.artifact()
        cp = [clone(100, 510), execve(510, "/usr/bin/cp", ["cp", "/cache/D.olean", o], []), *self.put(510, o, b"cached olean"), exited(510)]
        compile_ = [line for line in self.dep_compile() if not line.startswith("500   ") or "D.olean" not in line]
        p = self.verdict(self.build([*compile_, *cp]))
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn(self.writer_rule(), p.stderr)

    def test_dep_artifact_uncredited(self):
        # (1b) A package olean on disk that no capture wrote (an untraced download), or replaced
        # after its compile wrote it.
        o = self.artifact()
        pathlib.Path(o).parent.mkdir(parents=True)
        pathlib.Path(o).write_bytes(b"downloaded olean")
        self.both(self.build(), f"{o}: no toolchain lean the root lake ran to compile that package's module wrote it in place")
        self.setUp()
        o = self.artifact()
        cap = self.build(self.dep_compile())
        pathlib.Path(o).write_bytes(b"replaced!")
        self.both(cap, f"{o}: its bytes are not what the toolchain lean the root lake ran to compile that package's module")
        self.setUp()
        o = self.artifact()
        cap = self.build(self.dep_compile())
        os.unlink(o)
        os.symlink(f"{self.root}/elsewhere.olean", o)
        pathlib.Path(self.root, "elsewhere.olean").write_bytes(b"dep olean")
        self.both(cap, f"{o}: a package's Lean artifact that is not a regular file")

    def test_dep_source(self):
        # A package compile from a source outside the package (the root's), in its .lake, or of
        # another module.
        for src in (f"{self.root}/D.lean", f"{self.root}/vendor/dep/.lake/D.lean", f"{self.root}/vendor/dep/E.lean"):
            with self.subTest(src=src):
                self.setUp()
                self.both(self.build(self.dep_compile(src=src)), self.writer_rule(), "no toolchain lean the root lake ran")

    def test_dep_setup(self):
        # A package compile whose --setup loads a plugin outside the toolchain and the packages'
        # shared libraries, or imports an artifact from elsewhere.
        evil = pathlib.Path(self.root, "evil.so")
        evil.write_bytes(b"elf")
        for setup in ({"name": "D", "plugins": [str(evil)]}, {"name": "D", "dynlibs": [{"path": str(evil)}]}, {"name": "D", "importArts": {"D0": f"{self.root}/x/D0.olean"}}, {"name": "D", "plugins": [7]}):
            with self.subTest(setup=setup):
                self.setUp()
                evil.parent.mkdir(parents=True, exist_ok=True)
                evil.write_bytes(b"elf")
                self.both(self.build(self.dep_compile(setup=setup)), self.writer_rule(), "no toolchain lean the root lake ran")

    def test_dep_compile_parent(self):
        # A package compile a process other than the root lake ran.
        extra = [clone(100, 600), execve(600, LAKE, ["lake", "build"], ["HOME=/home/ubuntu"]), *self.dep_compile(parent=600), exited(600)]
        p = self.verdict(self.build(extra))
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn(self.writer_rule(), p.stderr)

    def test_deplake_writer(self):
        t = f"{self.db()}/lib/lean/D.trace"
        extra = [clone(100, 520), execve(520, "/bin/sh", ["sh", "-c", "true"], []), *self.put(520, t, b"{}"), exited(520)]
        self.both(self.build([*self.dep_compile(), *extra]), f"{t}, Lake's own file in a package's build, which only the root lake may write")

    def test_dep_shared(self):
        # A package's shared library the root lake itself writes, or that no captured process put
        # in place.
        so = self.so()
        self.both(self.build([*self.dep_compile(), *self.put(100, so, b"shared elf", 9)]), f"a package's shared library only the toolchain's ld.lld, run by a clang the root lake ran with -o {so}, may write")
        self.setUp()
        so = self.so()
        pathlib.Path(so).parent.mkdir(parents=True, exist_ok=True)
        pathlib.Path(so).write_bytes(b"shared elf")
        self.both(self.build(self.dep_compile()), f"{so}: a package's shared library no captured ld.lld the root lake's clang ran put in place")

    def toolchain(self) -> tuple[str, str]:
        """A toolchain (lib/lean/Init.olean, bin/leanchecker, a link inside) and its pin."""
        tc = pathlib.Path(self.root, "tc")
        (tc / "lib" / "lean").mkdir(parents=True)
        (tc / "bin").mkdir()
        (tc / "lib" / "lean" / "Init.olean").write_bytes(b"init")
        (tc / "bin" / "leanchecker").write_text("#!/bin/sh\n")
        (tc / "bin" / "leanchecker").chmod(0o755)
        os.symlink("leanchecker", tc / "bin" / "lc")
        p = self.script("--toolchain-digest", str(tc))
        self.assertEqual(p.returncode, 0, p.stderr)
        pin = pathlib.Path(self.root, "tc.sha256")
        pin.write_text(p.stdout.strip() + " test\n")
        self.assertEqual(p.stdout.split()[1], "6")
        return str(tc), str(pin)

    def test_verify_toolchain(self):
        tc, pin = self.toolchain()
        self.assertEqual(self.script("--verify-toolchain", pin, tc).returncode, 0)
        lc = pathlib.Path(tc, "bin", "leanchecker")
        for change in ("add", "bytes", "mode", "link", "outside"):
            with self.subTest(change=change):
                shutil.rmtree(tc)
                os.unlink(pin)
                tc, pin = self.toolchain()
                lc = pathlib.Path(tc, "bin", "leanchecker")
                if change == "add":
                    pathlib.Path(tc, "lib", "lean", "Extra.olean").write_bytes(b"x")
                elif change == "bytes":
                    lc.write_text("#!/bin/sh\nexit 0\n")
                elif change == "mode":
                    lc.chmod(0o644)
                elif change == "link":
                    os.unlink(pathlib.Path(tc, "bin", "lc"))
                    os.symlink("../lib", pathlib.Path(tc, "bin", "lc"))
                else:
                    os.unlink(pathlib.Path(tc, "bin", "lc"))
                    os.symlink("/usr/bin/true", pathlib.Path(tc, "bin", "lc"))
                p = self.script("--verify-toolchain", pin, tc)
                self.assertEqual(p.returncode, 1, p.stdout)
                self.assertIn("error: ", p.stderr)
        self.assertIn("no toolchain pin", self.script("--verify-toolchain", tc, tc).stderr)

    def replay_ws(self):
        """A sealed workspace: the root's lib/lean/A.olean, the path package's lib/lean/D.olean, and
        its snapshot (a file)."""
        ws = pathlib.Path(self.root, "ws")
        (ws / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
        (ws / ".lake" / "build" / "lib" / "lean" / "A.olean").write_bytes(b"a")
        dep = ws / "vendor" / "dep" / ".lake" / "build" / "lib" / "lean"
        dep.mkdir(parents=True)
        (dep / "D.olean").write_bytes(b"d")
        self.manifest(ws)
        snap = pathlib.Path(self.root, "snap.json")
        snap.write_text(json.dumps(lcc.snapshot(str(ws))))
        return ws, dep, str(snap)

    def test_replay_plan_root(self):
        tc, pin = self.toolchain()
        kc = pathlib.Path(self.root, "kc")
        kc.mkdir()
        (kc / "K.olean").write_bytes(b"k")
        out = pathlib.Path(self.root, "plan")
        p = self.script("--replay-plan", pin, tc, str(out), "--root", str(kc))
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual((out / "modules").read_text(), "K\n")
        self.assertEqual((out / "lean-path").read_text(), f"{os.path.realpath(kc)}:{os.path.realpath(tc)}/lib/lean")
        # A module the toolchain also has, a link in the entry, or a changed toolchain.
        (kc / "Init.olean").write_bytes(b"shadow")
        self.assertIn("module Init: in both", self.script("--replay-plan", pin, tc, str(out), "--root", str(kc)).stderr)
        os.unlink(kc / "Init.olean")
        os.symlink(kc / "K.olean", kc / "L.olean")
        self.assertIn("in a library the kernel replay reads, and not a file or a directory", self.script("--replay-plan", pin, tc, str(out), "--root", str(kc)).stderr)
        os.unlink(kc / "L.olean")
        pathlib.Path(tc, "lib", "lean", "Init.olean").write_bytes(b"forged init")
        self.assertIn("not the 6 with", self.script("--replay-plan", pin, tc, str(out), "--root", str(kc)).stderr)

    def test_replay_plan_ws(self):
        tc, pin = self.toolchain()
        ws, dep, snap = self.replay_ws()
        out = str(pathlib.Path(self.root, "plan"))
        # As a member runs it, nothing is root's: only the ownership problems.
        p = self.script("--replay-plan", pin, tc, out, "--ws", str(ws), "--snapshot", snap)
        self.assertEqual(p.returncode, 1)
        a = f"{os.path.realpath(ws)}/.lake/build/lib/lean/A.olean"
        self.assertIn(f"{a}: not owned by root and writable by no one else", p.stderr)
        self.assertNotIn("not the file the snapshot records", p.stderr)
        self.assertNotIn("in both", p.stderr)
        path, modules, _ = lcc.replay_plan(pin, tc, str(ws), json.loads(pathlib.Path(snap).read_text()), None)
        self.assertEqual((path, modules), ([f"{os.path.realpath(ws)}/.lake/build/lib/lean", f"{os.path.realpath(dep)}", f"{os.path.realpath(tc)}/lib/lean"], ["A"]))
        # (1a) A package olean shadowing a root module; a root olean changed since the snapshot;
        # one the snapshot has that is gone; a package olean the snapshot lacks.
        (dep / "A.olean").write_bytes(b"shadow")
        p = self.script("--replay-plan", pin, tc, out, "--ws", str(ws), "--snapshot", snap)
        self.assertIn(f"module A: in both {a} and {os.path.realpath(dep)}/A.olean", p.stderr)
        self.assertIn(f"{os.path.realpath(dep)}/A.olean: not the file the snapshot records (dep:vendor/dep/.lake/build/lib/lean/A.olean: none)", p.stderr)
        os.unlink(dep / "A.olean")
        pathlib.Path(a).write_bytes(b"kernel-invalid")
        self.assertIn(f"{a}: not the file the snapshot records (lib/lean/A.olean:", self.script("--replay-plan", pin, tc, out, "--ws", str(ws), "--snapshot", snap).stderr)
        os.unlink(dep / "D.olean")
        self.assertIn("dep:vendor/dep/.lake/build/lib/lean/D.olean: in the snapshot but in no library the kernel replay reads", self.script("--replay-plan", pin, tc, out, "--ws", str(ws), "--snapshot", snap).stderr)
        # Round 18's checker has no replay plan: its receipt ran lake env leanchecker.
        if OLD18:
            q = subprocess.run([sys.executable, "-I", OLD18, "--replay-plan", pin, tc, out, "--root", str(ws)], capture_output=True, text=True)
            self.assertNotEqual(q.returncode, 0)


OLD19 = os.environ.get("OLD19_CHECKER")
OLD19_AXIOM_CLOSURE = os.environ.get("OLD19_AXIOM_CLOSURE")
OLD19_AXIOM_AUDIT = os.environ.get("OLD19_AXIOM_AUDIT")
AXIOM_PARTS = ("Main", "C4", "MulX", "W4", "CounterGeneric", "Contracts", "Token", "VerifyCounter", "Lanes")
# What a part's Lean prints: one result for its file's one #print axioms, and the sweep line.
AXIOM_RESULT = "'foo' does not depend on any axioms\n"
AXIOM_SWEEP = "axiom sweep: 3 declarations (2 theorems) under [SolidCore], 0 with axioms outside [propext, Classical.choice, Quot.sound]\n"
# A fake toolchain lean for the axiom pass, run from the checkout: it writes its part's closure
# (the two files axiom-closure.py's known hits are in) to AXIOM_OUT and prints what ./mode says:
# full (the results and sweep), silent (nothing), fail (the results and sweep, then exit 1).
FAKE_LEAN = """#!/bin/sh
if [ "$1" = --print-prefix ]; then echo /nonexistent-prefix; exit 0; fi
part=$(basename "$3" .lean)
lc=$(echo "$part" | tr '[:upper:]' '[:lower:]')
printf 'SolidCore.Refinement.Evm.Symex %s\\nEvmYul.UInt256 %s\\n' "$PWD/SolidCore/Refinement/Evm/Symex.lean" "$PWD/vendor/evmyul/EvmYul/UInt256.lean" > "$AXIOM_OUT/axiom-closure-$lc.txt"
mode=$(cat "$PWD/mode")
[ "$mode" = silent ] && exit 0
printf '%s' "$RESULT_SWEEP"
cat "$PWD/output"
[ "$mode" = fail ] && exit 1
exit 0
"""


class Round20(unittest.TestCase):
    """Round 19's review (OLD19_CHECKER=PATH: round 19's checker passes each refused case; with
    OLD19_AXIOM_CLOSURE and OLD19_AXIOM_AUDIT, round 19's axiom-closure.py and axiom-audit.sh pass
    each refused axiom log). (1) A dotted olean (Tiny.Sub.olean beside Tiny/Sub.olean) flattened to
    the module Tiny.Sub, so the replay never checked it: every olean part must now sit at its
    module's canonical path, and every root olean the snapshot records be one replayed module's.
    (2) A package's shared library was credited to ld.lld, which writes it through mmap, so its
    bytes were never bound: each one (and the root's lib/X.so) must now be linked as Lake links it,
    clang -shared -o X.so @X.so.rsp, its response file the root lake's, and --relink links it again
    from the sealed objects and response file and requires the same bytes (Round21); a .so in the
    snapshot that the check did not bind is refused, and every compile's --setup may load only the
    toolchain's libraries and such bound shared libraries. (3) The axiom pass ran lake
    env lean and PATH's lean --print-prefix and ignored Lean's exit: it now runs the sealed
    toolchain's bin/lean by its path, fails on its exit, and requires one result for each #print
    axioms of each file and one axiom sweep, so a lean that prints nothing fails."""

    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    put = Round14.put
    manifest = staticmethod(Round16b.manifest)
    verdict = Round18.verdict
    passes = Round18.passes
    setUp = Round19.setUp
    db = Round19.db
    artifact = Round19.artifact
    dep_compile = Round19.dep_compile
    so = Round19.so
    linked_so = Round19.linked_so
    toolchain = Round19.toolchain
    replay_ws = Round19.replay_ws

    def both(self, cap, *want):
        """The checker refuses CAP with each of WANT, and round 19's (OLD19_CHECKER) passes it."""
        p = self.verdict(cap)
        self.assertEqual(p.returncode, 1, p.stderr)
        for w in want:
            self.assertIn(w, p.stderr)
        if OLD19:
            log = pathlib.Path(self.root) / "build.log"
            q = subprocess.run([sys.executable, "-I", OLD19, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 0, q.stderr)
        return p.stderr

    def old19(self):
        spec = importlib.util.spec_from_file_location("lean_cap_check_old19", OLD19)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        return mod

    def test_olean_module(self):
        lib = f"{self.root}/lib"
        self.assertEqual(lcc.olean_module(f"{lib}/Tiny/Sub.olean", lib), "Tiny.Sub")
        self.assertEqual(lcc.olean_module(f"{lib}/Tiny/Sub.olean.private", lib), "Tiny.Sub")
        self.assertEqual(lcc.olean_module(f"{lib}/Ti'ny/Sub?.olean", lib), "Ti'ny.Sub?")
        for bad in ("Tiny.Sub.olean", "Tiny/.olean", "Tiny/S b.olean", "Tiny/«Sub».olean", "Tiny/Sub.ilean", "--silent.olean", "Tiny/-x.olean", "Tiny/1a.olean", "'Tiny/Sub.olean"):
            with self.subTest(bad=bad):
                self.assertIsNone(lcc.olean_module(f"{lib}/{bad}", lib))

    def test_dotted_olean(self):
        # (1) Tiny.Sub.olean beside Tiny/Sub.olean, both in the snapshot (as the build left them).
        tc, pin = self.toolchain()
        ws, dep, snap = self.replay_ws()
        lib = pathlib.Path(ws, ".lake", "build", "lib", "lean")
        (lib / "Tiny").mkdir()
        (lib / "Tiny" / "Sub.olean").write_bytes(b"checked")
        (lib / "Tiny.Sub.olean").write_bytes(b"never replayed")
        then = lcc.snapshot(str(ws))
        self.assertIn("lib/lean/Tiny.Sub.olean", then)
        path, modules, problems = lcc.replay_plan(pin, tc, str(ws), then, None)
        self.assertEqual(modules, ["A", "Tiny.Sub"])
        real = os.path.realpath(lib)
        self.assertIn(f"{real}/Tiny.Sub.olean: an olean part not at its module's canonical path (a component that is no identifier: empty, with a '.', a space or a guillemet, or a leading digit or '-')", problems)
        self.assertIn("lib/lean/Tiny.Sub.olean: a root olean part in the snapshot not at its module's canonical path", problems)
        # Without it, nothing but the ownership a member's run has.
        os.unlink(lib / "Tiny.Sub.olean")
        _, modules, problems = lcc.replay_plan(pin, tc, str(ws), lcc.snapshot(str(ws)), None)
        self.assertEqual(modules, ["A", "Tiny.Sub"])
        self.assertEqual([p for p in problems if "canonical" in p or "root modules" in p], [])
        (lib / "Tiny.Sub.olean").write_bytes(b"never replayed")
        # A root olean the snapshot records that no replayed module has (a module whose olean is
        # gone, its .olean.private left), and more root .olean files recorded than replayed.
        then = lcc.snapshot(str(ws))
        then["lib/lean/Gone.olean.private"] = then["lib/lean/A.olean"]
        _, _, problems = lcc.replay_plan(pin, tc, str(ws), then, None)
        self.assertIn("lib/lean/Gone.olean.private: a root olean part in the snapshot whose module Gone the replay does not check", problems)
        # Round 19's checker flattens it: the module Tiny.Sub once, and only ownership problems.
        if OLD19:
            old = self.old19()
            then = old.snapshot(str(ws))
            _, modules, problems = old.replay_plan(pin, tc, str(ws), then, None)
            self.assertEqual(modules, ["A", "Tiny.Sub"])
            self.assertEqual([p for p in problems if "Tiny.Sub.olean" in p and "owned by root" not in p], [])

    def test_linked_so(self):
        # (2) The package's shared library, linked by the root lake's clang through ld.lld as Lake
        # links it, passes (--relink binds its bytes); linked otherwise, with nothing to link it
        # again from, it is refused.
        self.passes(self.build([*self.dep_compile(), *self.linked_so()]))
        self.setUp()
        so, obj = self.so(), f"{self.db()}/ir/D.c.o.export"
        cap = self.build([*self.dep_compile(), *self.linked_so(argv=["clang", "-shared", "-o", so, obj])])
        self.both(cap, f"{so}: process 530 linked it as clang -shared -o {so} {obj}, not as clang -shared -o {so} @{so}.rsp")
        self.setUp()
        so = self.so()
        cap = self.build([*self.dep_compile(), *self.linked_so()])
        os.unlink(so + ".rsp")
        self.both(cap, f"{so}: no response file {so}.rsp to relink it from")

    def test_dep_setup_so(self):
        # (2) A package compile whose --setup loads, as a plugin or a dynlib, a shared library of
        # no build; one that loads the package's bound shared library or a toolchain library passes.
        for key in ("plugins", "dynlibs"):
            with self.subTest(key=key):
                self.setUp()
                plug = pathlib.Path(self.root, "plug.so")
                plug.write_bytes(b"elf")
                entry = str(plug) if key == "plugins" else {"path": str(plug)}
                p = self.verdict(self.build(self.dep_compile(setup={"name": "D", key: [entry]})))
                self.assertEqual(p.returncode, 1, p.stderr)
                self.assertIn(f"{self.artifact()}: no toolchain lean the root lake ran", p.stderr)
                self.setUp()
                so = self.so()
                entry = so if key == "plugins" else {"path": so}
                self.passes(self.build([*self.linked_so(), *self.dep_compile(setup={"name": "D", key: [entry]})]))
        self.setUp()
        plug = pathlib.Path(os.path.dirname(os.path.dirname(LEAN)), "lib", "lean", "libPlug.so")
        plug.parent.mkdir(parents=True, exist_ok=True)
        plug.write_bytes(b"toolchain elf")
        self.addCleanup(os.unlink, plug)
        self.passes(self.build(self.dep_compile(setup={"name": "D", "plugins": [str(plug)], "dynlibs": [{"path": str(plug)}]})))

    def test_root_setup_so(self):
        # (2) A root compile whose --setup (rewritten after the build planned it) loads a plugin
        # outside the toolchain and the bound shared libraries: a file of no build, or a package's
        # shared library no captured process linked.
        for kind in ("file", "dep"):
            with self.subTest(kind=kind):
                self.setUp()
                olean = self.olean("Certify.Main")
                setup = olean.removesuffix(".olean") + ".setup.json"
                plug = pathlib.Path(self.root, "plug.so") if kind == "file" else pathlib.Path(self.so())
                plug.parent.mkdir(parents=True, exist_ok=True)
                plug.write_bytes(b"elf")
                cap = self.build()
                pathlib.Path(setup).write_text(json.dumps({"name": "Certify.Main", "options": {"maxHeartbeats": 1000000}, "plugins": [str(plug)]}))
                p = self.verdict(cap)
                self.assertEqual(p.returncode, 1, p.stderr)
                self.assertIn(olean if kind == "file" else f"{plug}: a package's shared library no captured ld.lld the root lake's clang ran put in place", p.stderr)
                if OLD19 and kind == "file":
                    log = pathlib.Path(self.root) / "build.log"
                    q = subprocess.run([sys.executable, "-I", OLD19, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
                    self.assertEqual(q.returncode, 0, q.stderr)
        # A toolchain library passes.
        self.setUp()
        plug = pathlib.Path(os.path.dirname(os.path.dirname(LEAN)), "lib", "lean", "libPlug.so")
        plug.parent.mkdir(parents=True, exist_ok=True)
        plug.write_bytes(b"toolchain elf")
        self.addCleanup(os.unlink, plug)
        setup = self.olean("Certify.Main").removesuffix(".olean") + ".setup.json"
        cap = self.build()
        pathlib.Path(setup).write_text(json.dumps({"name": "Certify.Main", "options": {"maxHeartbeats": 1000000}, "plugins": [str(plug)]}))
        self.passes(cap)

    def test_snapshot_so(self):
        # (2) A package's shared library in the sealed snapshot is one the check never bound.
        so = self.so()
        pathlib.Path(so).parent.mkdir(parents=True, exist_ok=True)
        pathlib.Path(so).write_bytes(b"shared elf")
        taken = lcc.snapshot(self.root)
        key = "dep:" + os.path.relpath(so, self.root)
        self.assertIn(key, taken)
        self.assertIn(f"{key[4:]}: a package input or Lean artifact, in the snapshot but not a file the check bound", lcc.snapshot_problems(taken, {}, self.root))
        if OLD19:
            self.assertNotIn(key, self.old19().snapshot(self.root))

    def axiom_tree(self, output=AXIOM_RESULT + AXIOM_SWEEP, mode="full"):
        """A checkout for the axiom pass: the nine Axioms files (one #print axioms each, one more
        commented out), the two files with axiom-closure.py's known hits, axiom-closure.py and
        axiom-audit.sh, a fake toolchain (tc/bin/lean, FAKE_LEAN) printing OUTPUT in MODE, and the
        same lean with a lake running it (bin/lake: lake env lean ...) for round 19's script."""
        t = pathlib.Path(self.root, "co")
        (t / "SolidCore" / "Refinement" / "Axioms").mkdir(parents=True)
        for part in AXIOM_PARTS:
            (t / "SolidCore" / "Refinement" / "Axioms" / f"{part}.lean").write_text("import SolidCore\n-- #print axioms bar\n/- #print axioms baz -/\n#print axioms foo\n")
        (t / "SolidCore" / "Refinement" / "Evm").mkdir(parents=True)
        (t / "SolidCore" / "Refinement" / "Evm" / "Symex.lean").write_text("  | bv_decide (config := { enums := false })))\n")
        (t / "vendor" / "evmyul" / "EvmYul").mkdir(parents=True)
        (t / "vendor" / "evmyul" / "EvmYul" / "UInt256.lean").write_text("  rw [show 2 ^ 8 = UInt8.size by native_decide]\n")
        (t / "scripts" / "refinement").mkdir(parents=True)
        for name in ("axiom-closure.py", "axiom-audit.sh"):
            shutil.copy(HERE / name, t / "scripts" / "refinement" / name)
        (t / "output").write_text(output)
        (t / "mode").write_text(mode)
        for b in ("tc/bin", "bin"):
            (t / b).mkdir(parents=True)
            (t / b / "lean").write_text(FAKE_LEAN)
            (t / b / "lean").chmod(0o755)
        (t / "bin" / "lake").write_text('#!/bin/sh\nshift 2\nexec "$(dirname "$0")/lean" "$@"\n')
        (t / "bin" / "lake").chmod(0o755)
        return t

    def audit(self, t, **env):
        """Runs the checkout T's axiom-audit.sh with ENV (and PATH with T's bin first)."""
        base = {"PATH": f"{t}/bin:/usr/bin:/bin", "AXIOM_OUT": f"{t}/out"}
        return subprocess.run(["bash", str(t / "scripts" / "refinement" / "axiom-audit.sh")], env={**base, **env}, capture_output=True, text=True)

    def full_env(self, t):
        return {"AXIOM_TOOLCHAIN": f"{t}/tc", "AXIOM_LEAN_PATH": f"{t}/lib", "AXIOM_SRC_PATH": f"{t}"}

    def old_audit(self, t):
        """Round 19's axiom-audit.sh and axiom-closure.py in T, run with T's lake and lean on PATH:
        True when it reports AXIOM PASS OK."""
        shutil.copy(OLD19_AXIOM_AUDIT, t / "scripts" / "refinement" / "axiom-audit.sh")
        shutil.copy(OLD19_AXIOM_CLOSURE, t / "scripts" / "refinement" / "axiom-closure.py")
        os.makedirs(t / "out", exist_ok=True)
        q = self.audit(t)
        return "AXIOM PASS OK" in q.stdout

    def test_axiom_audit_passes(self):
        t = self.axiom_tree()
        p = self.audit(t, **self.full_env(t))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("AXIOM PASS OK", p.stdout)
        self.assertIn(f"#print axioms lines: {len(AXIOM_PARTS)}", p.stdout)

    def test_axiom_audit_refuses(self):
        # (3) A lean that prints nothing and exits 0; one that prints a full pass and exits 1; one
        # result short; no sweep; and AXIOM_TOOLCHAIN unset (round 19 ran PATH's lake and lean).
        cases = {
            "silent": dict(mode="silent"),
            "exit": dict(mode="fail"),
            "short": dict(output=AXIOM_SWEEP),
            "nosweep": dict(output=AXIOM_RESULT),
            "twosweeps": dict(output=AXIOM_RESULT + AXIOM_SWEEP + AXIOM_SWEEP),
        }
        for name, kw in cases.items():
            with self.subTest(case=name):
                self.setUp()
                t = self.axiom_tree(**kw)
                p = self.audit(t, **self.full_env(t))
                self.assertNotEqual(p.returncode, 0, p.stdout)
                self.assertIn("AXIOM AUDIT FAILED", p.stdout)
                if name == "exit":
                    self.assertIn("Main: lean exit 1", p.stdout)
                elif name in ("silent", "short"):
                    self.assertIn("0 #print axioms results, but", p.stdout)
                else:
                    self.assertIn("not exactly one axiom sweep", p.stdout)
                if OLD19_AXIOM_AUDIT and OLD19_AXIOM_CLOSURE:
                    self.assertTrue(self.old_audit(t), name)
        self.setUp()
        t = self.axiom_tree()
        for unset in ("AXIOM_TOOLCHAIN", "AXIOM_LEAN_PATH", "AXIOM_SRC_PATH"):
            with self.subTest(unset=unset):
                env = self.full_env(t)
                del env[unset]
                p = self.audit(t, **env)
                self.assertEqual(p.returncode, 2, p.stdout)
                self.assertIn(f"error: {unset} is not set", p.stderr)
        p = self.audit(t, **{**self.full_env(t), "AXIOM_TOOLCHAIN": "tc"})
        self.assertEqual(p.returncode, 2, p.stdout)
        self.assertIn("not an absolute path to an executable", p.stderr)

    def closure(self, t, logs, closures):
        return subprocess.run([sys.executable, "-I", str(HERE / "axiom-closure.py"), "--toolchain", f"{t}/tc", "--sources", str(t), *logs, "--", *closures], capture_output=True, text=True)

    def test_axiom_closure(self):
        # (3) axiom-closure.py on its own: a closure with a module of no source, a missing or empty
        # closure, a log of no Axioms file, and logs and closures that do not pair up.
        t = self.axiom_tree()
        out = t / "out"
        out.mkdir()
        logs, closures = [], []
        for part in AXIOM_PARTS:
            (out / f"axiom-{part}.log").write_text(AXIOM_RESULT + AXIOM_SWEEP)
            (out / f"axiom-closure-{part.lower()}.txt").write_text(f"SolidCore.Refinement.Evm.Symex {t}/SolidCore/Refinement/Evm/Symex.lean\nEvmYul.UInt256 {t}/vendor/evmyul/EvmYul/UInt256.lean\n")
            logs.append(str(out / f"axiom-{part}.log"))
            closures.append(str(out / f"axiom-closure-{part.lower()}.txt"))
        p = self.closure(t, logs, closures)
        self.assertEqual(p.returncode, 0, p.stdout)
        with open(closures[0], "a") as f:
            f.write("SolidCore.Unsourced ?\n")
        p = self.closure(t, logs, closures)
        self.assertEqual(p.returncode, 1, p.stdout)
        self.assertIn(f"NO SOURCE for SolidCore.Unsourced in {closures[0]}", p.stdout)
        if OLD19_AXIOM_CLOSURE:
            q = subprocess.run([sys.executable, "-I", OLD19_AXIOM_CLOSURE, "--toolchain", f"{t}/tc", *logs, "--", *closures], capture_output=True, text=True)
            self.assertEqual(q.returncode, 0, q.stdout)
        pathlib.Path(closures[0]).write_text("")
        self.assertIn(f"{closures[0]}: no closure", self.closure(t, logs, closures).stdout)
        os.unlink(closures[0])
        self.assertIn(f"{closures[0]}: no closure", self.closure(t, logs, closures).stdout)
        self.assertIn("8 logs but 9 closures", self.closure(t, logs[1:], closures).stdout)
        (out / "axiom-Extra.log").write_text(AXIOM_RESULT + AXIOM_SWEEP)
        self.assertIn("no SolidCore/Refinement/Axioms source", self.closure(t, [str(out / "axiom-Extra.log")], closures[:1]).stdout)
        self.assertNotEqual(subprocess.run([sys.executable, "-I", str(HERE / "axiom-closure.py"), *logs, "--", *closures], capture_output=True, text=True).returncode, 0)


OLD20 = os.environ.get("OLD20_CHECKER")


class Round21(unittest.TestCase):
    """Round 19's receipt (OLD20_CHECKER=PATH: round 19's checker, which refused every package
    shared library, refuses the build each passing case is): EthLib sets precompileModules, so Lake
    links a shared library for each of its modules and loads them into the compiles that import
    them, and the root's specHuntNative target links lib/libspecHuntNative.so, so refusing them
    refused the real build. Each one must now be what the toolchain's ld.lld, run by a clang the
    root lake ran as Lake links it (clang -shared -o X.so @X.so.rsp), put in place, its response
    file the root lake's, and --relink links it again from the sealed objects and response file and
    must get the bytes the snapshot and the sealed copy have (round 18's, OLD19_CHECKER, links no
    shared library again, so it takes any bytes)."""

    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    put = Round14.put
    manifest = staticmethod(Round16b.manifest)
    verdict = Round18.verdict
    passes = Round18.passes
    setUp = Round19.setUp
    db = Round19.db
    artifact = Round19.artifact
    dep_compile = Round19.dep_compile
    so = Round19.so
    linked_so = Round19.linked_so

    def root_so(self, pid=560):
        """The root lake writing the root's shared library's response file and running clang (PID)
        as Lake links it, whose ld.lld writes it to its temporary file and renames that into place."""
        so = f"{self.root}/.lake/build/lib/libR.so"
        tmp = so + ".tmp1a2b3c4"
        lines = [*self.put(100, so + ".rsp", f'"{self.root}/.lake/build/ir/R.c.o.export"\n'.encode(), 12)]
        lines += [clone(100, pid), execve(pid, CLANG, ["clang", "-shared", "-o", so, f"@{so}.rsp"], ["HOME=/home/ubuntu"])]
        lines += [clone(pid, pid + 1), execve(pid + 1, LLD, ["ld.lld", "@/tmp/response-3"], ["HOME=/home/ubuntu"]), *self.put(pid + 1, tmp, b"root elf", 4)]
        lines += [rename(pid + 1, tmp, so), exited(pid + 1), exited(pid)]
        os.replace(tmp, so)
        return so, lines

    def test_bound_so(self):
        # A package's shared library and the root's, each linked as Lake links them, the package's
        # loaded into its compile as a plugin and a dynlib, and the root's into a root compile.
        so = self.so()
        rso, lines = self.root_so()
        cap = self.build([*self.linked_so(), *lines, *self.dep_compile(setup={"name": "D", "plugins": [so], "dynlibs": [{"path": so}]})])
        setup = self.olean("Certify.Main").removesuffix(".olean") + ".setup.json"
        pathlib.Path(setup).write_text(json.dumps({"name": "Certify.Main", "options": {"maxHeartbeats": 1000000}, "plugins": [rso]}))
        self.passes(cap)
        if OLD20:
            log = pathlib.Path(self.root) / "build.log"
            q = subprocess.run([sys.executable, "-I", OLD20, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 1, q.stderr)
            self.assertIn(f"{so}: a package's shared library; its bytes cannot be bound (ld.lld writes it through mmap), so every one is refused", q.stderr)

    def test_root_so_writer(self):
        # The root's shared library linked otherwise than as Lake links it.
        so = f"{self.root}/.lake/build/lib/libR.so"
        obj = f"{self.root}/.lake/build/ir/R.c.o.export"
        tmp = so + ".tmp1a2b3c4"
        lines = [clone(100, 560), execve(560, CLANG, ["clang", "-shared", "-o", so, obj], ["HOME=/home/ubuntu"])]
        lines += [clone(560, 561), execve(561, LLD, ["ld.lld", "@/tmp/response-3"], ["HOME=/home/ubuntu"]), *self.put(561, tmp, b"root elf", 4)]
        lines += [rename(561, tmp, so), exited(561), exited(560)]
        os.replace(tmp, so)
        p = self.verdict(self.build(lines))
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn(f"{so}: process 560 linked it as clang -shared -o {so} {obj}, not as clang -shared -o {so} @{so}.rsp", p.stderr)

    def test_relink_shared(self):
        tc = real_toolchain()
        if tc is None:
            self.skipTest("no Lean toolchain on PATH with its clang")
        # A package's shared library linked from its ir object, and the root's from the root's
        # object and the package's, with the toolchain's lib/lean as its run path.
        ws = pathlib.Path(os.path.realpath(self.root)) / "orig"
        build = ws / ".lake" / "build"
        (build / "ir").mkdir(parents=True)
        (build / "lib").mkdir()
        self.manifest(ws)
        dep = ws / "vendor" / "dep" / ".lake" / "build"
        (dep / "ir").mkdir(parents=True)
        (dep / "lib").mkdir()
        for c, text in {build / "ir" / "M.c": "int m(void) { return 1; }\n", dep / "ir" / "D.c": "int d(void) { return 0; }\n"}.items():
            c.write_text(text)
            subprocess.run([f"{tc}/bin/clang", "-c", "-fPIC", "-o", f"{c}.o.export", str(c)], check=True)
        dso, rso = dep / "lib" / "libdep_D.so", build / "lib" / "libR.so"
        d_obj, m_obj = str(dep / "ir" / "D.c.o.export"), str(build / "ir" / "M.c.o.export")
        rpath = f"-Wl,-rpath,{tc}/lib/lean"
        for so, args in {dso: (d_obj, "-nostdlib"), rso: (m_obj, d_obj, "-nostdlib", rpath)}.items():
            pathlib.Path(f"{so}.rsp").write_text("".join(f'"{a}"\n' for a in args))
            subprocess.run([f"{tc}/bin/clang", "-shared", "-o", str(so), f"@{so}.rsp"], env={"PATH": f"{tc}/bin"}, check=True)
        then = lcc.snapshot(str(ws))
        dkey = "dep:vendor/dep/.lake/build/lib/libdep_D.so"
        for k in (dkey, dkey + ".rsp", "dep:vendor/dep/.lake/build/ir/D.c.o.export", "lib/libR.so", "lib/libR.so.rsp"):
            self.assertIn(k, then)
        sealed = pathlib.Path(self.root) / "sealed" / "ws"
        shutil.copytree(ws, sealed, symlinks=True)
        self.assertEqual(lcc.relink_problems(then, str(sealed), str(ws), tc, tc), (2, []))
        sd = sealed / "vendor/dep/.lake/build/lib/libdep_D.so"
        good = sd.read_bytes()
        # Bytes the link did not make, in the snapshot and the sealed copy (ld.lld's mapping
        # written by another process), or in the sealed copy only.
        forged = {**then, dkey: {**then[dkey], "sha256": hashlib.sha256(b"forged elf").hexdigest()}}
        sd.write_bytes(b"forged elf")
        self.assert_refused(lcc.relink_problems(forged, str(sealed), str(ws), tc, tc)[1], f"{dkey}: linked again from its sealed objects it is {then[dkey]['sha256']}, but the snapshot has {forged[dkey]['sha256']} and the sealed copy {forged[dkey]['sha256']}")
        if OLD19:
            spec = importlib.util.spec_from_file_location("lean_cap_check_old19", OLD19)
            old = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = old
            spec.loader.exec_module(old)
            n, problems = old.relink_problems(forged, str(sealed), str(ws), tc, tc)
            self.assertEqual((n, [p for p in problems if ".so" in p]), (0, []))
        self.assert_refused(lcc.relink_problems(then, str(sealed), str(ws), tc, tc)[1], f"{dkey}: linked again from its sealed objects it is {then[dkey]['sha256']}, but the snapshot has {then[dkey]['sha256']} and the sealed copy {forged[dkey]['sha256']}")
        sd.write_bytes(good)
        # A response file that is not the snapshot's.
        sr = sealed / "vendor/dep/.lake/build/lib/libdep_D.so.rsp"
        text = sr.read_text()
        sr.write_text(text + '"-Wl,-e,d"\n')
        self.assert_refused(lcc.relink_problems(then, str(sealed), str(ws), tc, tc)[1], f"{dkey}: its response file is not the snapshot's")
        sr.write_text(text)
        # A snapshot entry under a package that is no package's shared library.
        odd = {**then, "dep:vendor/other/lib/x.so": then[dkey]}
        self.assert_refused(lcc.relink_problems(odd, str(sealed), str(ws), tc, tc)[1], "dep:vendor/other/lib/x.so: no package's shared library")
        shutil.rmtree(sealed)
        # A run path outside the toolchain, or an input outside the build and the toolchain.
        rr = pathlib.Path(f"{rso}.rsp")
        good_rsp = rr.read_text()
        for bad, arg in ((rpath, "-Wl,-rpath,/opt/x"), (m_obj, "/etc/hostname")):
            with self.subTest(arg=arg):
                rr.write_text(good_rsp.replace(bad, arg))
                taken = lcc.snapshot(str(ws))
                self.assert_refused(lcc.relink_problems(taken, str(ws), str(ws), tc, tc)[1], f"lib/libR.so.rsp: {arg} names a path in neither the build's ir nor the toolchain")
        rr.write_text(good_rsp)


OLD21 = os.environ.get("OLD21_CHECKER")


class Round22(unittest.TestCase):
    """Round 20's receipt (OLD21_CHECKER=PATH: round 20's checker, which fails a capture on any open
    that never finished, refuses the build the passing case is): ld.lld's idle worker threads were
    in an O_RDWR|O_CREAT|O_EXCL openat, whose path strace could not read, when the link's exit_group
    ended them, so the trace shows each call unfinished and then the thread's exit. Such a call
    could only have made a new empty file. An unfinished open that could open or truncate a file
    that is there, or one whose thread made another call after it, still fails the capture."""

    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    put = Round14.put
    manifest = staticmethod(Round16b.manifest)
    verdict = Round18.verdict
    passes = Round18.passes
    setUp = Round19.setUp
    db = Round19.db
    artifact = Round19.artifact
    dep_compile = Round19.dep_compile
    so = Round19.so
    linked_so = Round19.linked_so

    def killed(self, call, after=()):
        """The package's shared library linked as Lake links it, its ld.lld (531) with two worker
        threads (535, 536) each in CALL when the link exits, AFTER (535's) between."""
        lines = self.linked_so()
        i = lines.index(next(line for line in lines if line.startswith("531   execve(")))
        end = lines.index(exited(531))
        opens = [f"{t:<5} {call} <unfinished ...>" for t in (535, 536)]
        threads = [clone(531, 535, thread=True), clone(531, 536, thread=True)]
        return [*lines[: i + 1], *threads, *lines[i + 1 : end], *opens, *after, exited(535), exited(536), *lines[end:]]

    def cap(self, call, after=()):
        so = self.so()
        return self.build([*self.killed(call, after), *self.dep_compile(setup={"name": "D", "plugins": [so], "dynlibs": [{"path": so}]})])

    def openat(self, flags):
        return f"openat({fd('AT_FDCWD', self.root)}, 0x7ffe53b18ea8, {flags}, 0666"

    def test_killed_create(self):
        cap = self.cap(self.openat("O_RDWR|O_CREAT|O_EXCL|O_CLOEXEC"))
        self.passes(cap)
        if OLD21:
            log = pathlib.Path(self.root) / "build.log"
            q = subprocess.run([sys.executable, "-I", OLD21, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 1, q.stderr)
            self.assertIn(f"{cap}: process 535's openat never finished", q.stderr)

    def test_killed_open_refused(self):
        tmp = f"{self.root}/x.tmp"
        cases = {
            "no O_EXCL": self.openat("O_RDWR|O_CREAT|O_CLOEXEC"),
            "O_TRUNC": self.openat("O_WRONLY|O_CREAT|O_TRUNC"),
            "open": "open(0x7ffe53b18ea8, O_RDWR|O_APPEND",
            "creat": "creat(0x7ffe53b18ea8, 0666",
            "rename": f"rename({hx(tmp)}, 0x7ffe53b18ea8",
        }
        for name, call in cases.items():
            with self.subTest(name):
                self.setUp()
                cap = self.cap(call)
                p = self.verdict(cap)
                self.assertEqual(p.returncode, 1, p.stderr)
                self.assertIn(f"{cap}: process 535's {call.partition('(')[0]} never finished", p.stderr)
        # The thread made another call after its exclusive open (a trace cannot show that unless
        # the call did finish).
        self.setUp()
        after = [f"535   openat({fd('AT_FDCWD', self.root)}, {hx('/etc/hostname')}, O_RDONLY|O_CLOEXEC) = {fd(7, '/etc/hostname')}"]
        cap = self.cap(self.openat("O_RDWR|O_CREAT|O_EXCL|O_CLOEXEC"), after)
        p = self.verdict(cap)
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn(f"{cap}: process 535's openat never finished", p.stderr)

    def test_exclusive_create(self):
        yes = lcc.exclusive_create
        self.assertTrue(yes(self.openat("O_RDWR|O_CREAT|O_EXCL|O_CLOEXEC")))
        self.assertTrue(yes("open(0x7ffe53b18ea8, O_EXCL|O_CREAT|O_WRONLY, 0600"))
        for head in (self.openat("O_RDWR|O_CREAT"), self.openat("O_RDWR|O_EXCL"), "creat(0x1, 0666", "openat2(AT_FDCWD, 0x1, {flags=O_CREAT|O_EXCL}, 24", "open(0x1"):
            with self.subTest(head):
                self.assertFalse(yes(head))


OLD22 = os.environ.get("OLD22_CHECKER")


class Round23(unittest.TestCase):
    """Round 21's review (OLD22_CHECKER=PATH: round 21's checker passes each refused case). (1) An
    olean named --silent.olean is the module --silent, which leanchecker reads as its option and so
    never replays: every module component must now be an identifier, so the plan refuses it (and
    receipt.sh passes each module as one argument after the plan, never through a shell's word
    splitting). (2) --relink took a toolchain argument with '..' in it, which leaves the seal, and
    a bare -l, which ld.lld finds in the system's libraries: every path it rewrites must be in
    normal form inside the seal, and every input ld.lld's --trace reports a path in normal form
    inside the sealed workspace or toolchain. The seal's roots themselves pass (--sysroot TC)."""

    manifest = staticmethod(Round16b.manifest)
    assert_refused = CapturedArgv.assert_refused
    setUp = Round19.setUp
    toolchain = Round19.toolchain
    replay_ws = Round19.replay_ws
    script = CapturedArgv.script

    def old22(self):
        spec = importlib.util.spec_from_file_location("lean_cap_check_old22", OLD22)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        return mod

    def test_option_olean(self):
        tc, pin = self.toolchain()
        ws, dep, snap = self.replay_ws()
        lib = pathlib.Path(ws, ".lake", "build", "lib", "lean")
        (lib / "Tiny").mkdir()
        (lib / "--silent.olean").write_bytes(b"never replayed")
        (lib / "Tiny" / "-x.olean").write_bytes(b"never replayed")
        then = lcc.snapshot(str(ws))
        _, modules, problems = lcc.replay_plan(pin, tc, str(ws), then, None)
        self.assertEqual(modules, ["A"])
        real = os.path.realpath(lib)
        why = "an olean part not at its module's canonical path (a component that is no identifier: empty, with a '.', a space or a guillemet, or a leading digit or '-')"
        for bad in ("--silent.olean", "Tiny/-x.olean"):
            with self.subTest(bad=bad):
                self.assertIn(f"{real}/{bad}: {why}", problems)
                self.assertIn(f"lib/lean/{bad}: a root olean part in the snapshot not at its module's canonical path", problems)
        # Round 21's plan lists both as modules to replay and finds nothing wrong with either but
        # the ownership a member's run has.
        if OLD22:
            old = self.old22()
            _, modules, problems = old.replay_plan(pin, tc, str(ws), old.snapshot(str(ws)), None)
            self.assertEqual(sorted(modules), ["--silent", "A", "Tiny.-x"])
            self.assertEqual([p for p in problems if "owned by root" not in p], [])

    def relink_ws(self):
        """A root shared library linked from its ir object, with a toolchain (TC: links to the real
        one's bin and lib, beside an object OUTSIDE it) the relink rewrites its arguments into."""
        real = real_toolchain()
        if real is None:
            self.skipTest("no Lean toolchain on PATH with its clang")
        base = pathlib.Path(os.path.realpath(self.root))
        tc = base / "tc"
        tc.mkdir()
        for d in ("bin", "lib", "include"):
            os.symlink(f"{real}/{d}", tc / d)
        ws = base / "orig"
        build = ws / ".lake" / "build"
        (build / "ir").mkdir(parents=True)
        (build / "lib").mkdir()
        self.manifest(ws)
        for c, text in {build / "ir" / "M.c": "int m(void) { return 1; }\n", base / "outside.c": "int o(void) { return 2; }\n"}.items():
            c.write_text(text)
            subprocess.run([f"{real}/bin/clang", "-c", "-fPIC", "-o", f"{c}.o.export" if c.parent != base else str(base / "outside.o"), str(c)], check=True)
        return str(tc), ws, build / "lib" / "libR.so", str(build / "ir" / "M.c.o.export")

    def link(self, tc, so, args):
        pathlib.Path(f"{so}.rsp").write_text("".join(f'"{a}"\n' for a in args))
        subprocess.run([f"{tc}/bin/clang", "-shared", "-o", str(so), f"@{so}.rsp"], env={"PATH": f"{tc}/bin"}, check=True)

    def test_relink_outside(self):
        tc, ws, so, obj = self.relink_ws()
        self.link(tc, so, [obj, "-nostdlib"])
        self.assertEqual(lcc.relink_problems(lcc.snapshot(str(ws)), str(ws), str(ws), tc, tc), (1, []))
        outside = os.path.join(os.path.dirname(tc), "outside.o")
        cases = {
            "dotdot": ([obj, "-nostdlib", f"{tc}/../outside.o"], f"lib/libR.so.rsp: {tc}/../outside.o is not in normal form inside the sealed toolchain"),
            # Round 26 links it again under bwrap, where the system's libraries are not there.
            "bare -l": ([obj, "-nostdlib", "-lc"], "lib/libR.so: linking it again failed (1): ld.lld: error: unable to find library -lc"),
        }
        for name, (args, want) in cases.items():
            with self.subTest(name):
                self.link(tc, so, args)
                then = lcc.snapshot(str(ws))
                n, problems = lcc.relink_problems(then, str(ws), str(ws), tc, tc)
                self.assertEqual(n, 0)
                self.assertTrue(any(p.startswith(want) for p in problems), problems)
                # Round 21's relink links it again from outside the seal and takes the bytes.
                if OLD22:
                    old = self.old22()
                    self.assertEqual(old.relink_problems(old.snapshot(str(ws)), str(ws), str(ws), tc, tc), (1, []))
        self.assertTrue(os.path.isfile(outside))

    def test_relink_sysroot(self):
        # The toolchain root itself, as Lake's link passes it (--sysroot TC), is inside the seal;
        # round 22's first checker (it took only paths below a seal root) refused the real build.
        tc, ws, so, obj = self.relink_ws()
        self.link(tc, so, [obj, "-nostdlib", "--sysroot", tc])
        self.assertEqual(lcc.relink_problems(lcc.snapshot(str(ws)), str(ws), str(ws), tc, tc), (1, []))
        for bad in (f"{tc}/", f"{tc}/."):
            with self.subTest(bad=bad):
                self.link(tc, so, [obj, "-nostdlib", "--sysroot", bad])
                self.assertIn(f"lib/libR.so.rsp: {bad} is not in normal form inside the sealed toolchain", lcc.relink_problems(lcc.snapshot(str(ws)), str(ws), str(ws), tc, tc)[1])


OLD23 = os.environ.get("OLD23_CHECKER")


class Round24(unittest.TestCase):
    """Round 22's receipt (OLD23_CHECKER=PATH: round 22's checker refuses the passing case): the
    root lake wrote a package shared library's response file through descriptor 11 and closed it
    (the trace has no close), and a lake thread then read descriptor 11, by then a pipe, and the
    kernel restarted the read (-1 ERESTARTSYS). A failed read moves no offset, so it now leaves the
    response file's credit as it was; a read whose result the trace does not show, or a preadv2,
    still leaves the stream with no credit."""

    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    put = Round14.put
    manifest = staticmethod(Round16b.manifest)
    verdict = Round18.verdict
    passes = Round18.passes
    setUp = Round19.setUp
    db = Round19.db
    artifact = Round19.artifact
    dep_compile = Round19.dep_compile
    so = Round19.so
    linked_so = Round19.linked_so
    killed = Round22.killed
    killed_cap = Round22.cap
    openat = Round22.openat

    def cap(self, reads):
        """The package's shared library linked as Lake links it, with READS by a thread (777) of
        the root lake after it wrote the response file and before it ran clang."""
        so = self.so()
        lines = self.linked_so()
        i = lines.index(clone(100, 530))
        lines = [*lines[:i], clone(100, 777, thread=True), *reads, exited(777), *lines[i:]]
        return self.build([*lines, *self.dep_compile(setup={"name": "D", "plugins": [so], "dynlibs": [{"path": so}]})])

    def stale(self):
        return f"{self.so()}.rsp: its bytes are not what the root lake that put it in place wrote"

    def test_restarted_read(self):
        restarted = [raw_read(777, 11, 0, "-1 ERESTARTSYS (Unknown error 512)"), raw_read(777, 11, 0)]
        cap = self.cap(restarted)
        self.passes(cap)
        if OLD23:
            log = pathlib.Path(self.root) / "build.log"
            q = subprocess.run([sys.executable, "-I", OLD23, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 1, q.stderr)
            self.assertIn(self.stale(), q.stderr)

    def test_failed_reads_pass(self):
        for result in ("-1 EINTR (Interrupted system call)", "-1 EAGAIN (Resource temporarily unavailable)", "? ERESTARTSYS (To be restarted if SA_RESTART is set)"):
            with self.subTest(result):
                self.setUp()
                self.passes(self.cap([raw_read(777, 11, 0, result)]))

    def test_unknown_reads_refused(self):
        cases = {
            "unseen result": [raw_read(777, 11, 4, "?")],
            "preadv2": ["777   preadv2(0xb, 0x7ffd1234, 0x1, 0x0, 0x0) = 0x4"],
        }
        for name, reads in cases.items():
            with self.subTest(name):
                self.setUp()
                cap = self.cap(reads)
                p = self.verdict(cap)
                self.assertEqual(p.returncode, 1, p.stderr)
                self.assertIn(self.stale(), p.stderr)

    def test_killed_create_resumed(self):
        # Round 22's second receipt: ld.lld's exit_group ended worker 535 in its exclusive create,
        # and strace showed the call resumed with no return (= ?) before the thread's exit.
        create = self.openat("O_RDWR|O_CREAT|O_EXCL|O_CLOEXEC")
        gone = "535   <... openat resumed>)             = ?"
        cap = self.killed_cap(create, [gone])
        self.passes(cap)
        if OLD23:
            log = pathlib.Path(self.root) / "build.log"
            q = subprocess.run([sys.executable, "-I", OLD23, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 1, q.stderr)
            self.assertIn("a openat this check cannot read: not a -xx string: '0x7ffe53b18ea8'", q.stderr)
        # The thread made another call after it: the create did not end with the thread.
        self.setUp()
        after = [gone, f"535   openat({fd('AT_FDCWD', self.root)}, {hx('/etc/hostname')}, O_RDONLY|O_CLOEXEC) = {fd(7, '/etc/hostname')}"]
        cap = self.killed_cap(create, after)
        p = self.verdict(cap)
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn(f"{cap}: process 535's openat never finished", p.stderr)
        # An open that could open or truncate a file that is there, resumed with no return.
        for name, flags in (("no O_EXCL", "O_RDWR|O_CREAT|O_CLOEXEC"), ("O_TRUNC", "O_WRONLY|O_CREAT|O_TRUNC")):
            with self.subTest(name):
                self.setUp()
                cap = self.killed_cap(self.openat(flags), [gone])
                p = self.verdict(cap)
                self.assertEqual(p.returncode, 1, p.stderr)
        # A restarted create is not one that never returned: strace shows the call again.
        self.assertIsNone(lcc.NO_RETURN.fullmatch("535   <... openat resumed>) = ? ERESTARTSYS (To be restarted)", len("535   <... openat resumed>")))


OLD24 = os.environ.get("OLD24_CHECKER")


class Round25(unittest.TestCase):
    """Round 22's fifth receipt (OLD24_CHECKER=PATH: the checker that receipt ran refuses the
    passing case): ld.lld's new worker threads were each in a symlink whose first path strace
    shows as NULL when the link's exit_group ended them, and strace showed one resumed with no
    return (= ?). The kernel faults on a NULL path (EFAULT) before it looks at the file system, so
    such a call made nothing. A symlink whose path strace could not read, or one near the outputs,
    still fails the capture."""

    olean = CapCheck.olean
    cmd = CapCheck.cmd
    line = CapCheck.line
    trace = CapCheck.trace
    run_check = CapCheck.run_check
    ctx = CapturedArgv.ctx
    argv = CapturedArgv.argv
    setup = CapturedArgv.setup
    writes = CapturedArgv.writes
    capture = CapturedArgv.capture
    read = CapturedArgv.read
    captured = CapturedArgv.captured
    script = CapturedArgv.script
    assert_refused = CapturedArgv.assert_refused
    build = Round14.build
    put = Round14.put
    manifest = staticmethod(Round16b.manifest)
    verdict = Round18.verdict
    passes = Round18.passes
    setUp = Round19.setUp
    db = Round19.db
    artifact = Round19.artifact
    dep_compile = Round19.dep_compile
    so = Round19.so
    linked_so = Round19.linked_so
    killed = Round22.killed
    cap = Round22.cap

    def refused(self, cap, want):
        p = self.verdict(cap)
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn(want, p.stderr)

    def test_killed_null_symlink(self):
        gone = "535   <... symlink resumed>)            = ?"
        cap = self.cap("symlink(NULL, 0x70f23fffcc60", [gone])
        self.passes(cap)
        if OLD24:
            log = pathlib.Path(self.root) / "build.log"
            q = subprocess.run([sys.executable, "-I", OLD24, "--lean", LEAN, "--execve", cap, str(log), "6000"], cwd=self.root, capture_output=True, text=True)
            self.assertEqual(q.returncode, 1, q.stderr)
            self.assertIn("a symlink this check cannot read: not a -xx string: 'NULL'", q.stderr)
        cases = {
            "never resumed": ("symlink(NULL, 0x70f23fffcc60", []),
            "NULL link": (f"symlink({hx('/etc/hostname')}, NULL", [gone]),
            "symlinkat": (f"symlinkat(NULL, {fd('AT_FDCWD', '/')}, 0x70f23fffcc60", ["535   <... symlinkat resumed>) = ?"]),
            "symlinkat NULL link": (f"symlinkat(0x70f23fffcc60, {fd('AT_FDCWD', '/')}, NULL", ["535   <... symlinkat resumed>) = ?"]),
        }
        for name, (call, after) in cases.items():
            with self.subTest(name):
                self.setUp()
                self.passes(self.cap(call, after))

    def test_symlinks_refused(self):
        # Each case's paths are under the root its own setUp makes.
        z = "{z}"
        cases = {
            "unread pointer": ("symlink(0x70f23fffcc60, 0x70f23fffcc90", ["535   <... symlink resumed>) = 0"], "a symlink this check cannot read: not a -xx string: '0x70f23fffcc60'"),
            "unread pointer, no return": ("symlink(0x70f23fffcc60, 0x70f23fffcc90", ["535   <... symlink resumed>)            = ?"], "a symlink this check cannot read: not a -xx string: '0x70f23fffcc60'"),
            "near the outputs": (f"symlink({hx('/etc/hostname')}, {z}", ["535   <... symlink resumed>) = 0"], "made a symbolic link"),
            "symlinkat near the outputs": (f"symlinkat({hx('/etc/hostname')}, {fd('AT_FDCWD', '/')}, {z}", ["535   <... symlinkat resumed>) = 0"], "made a symbolic link"),
        }
        for name, (call, after, want) in cases.items():
            with self.subTest(name):
                self.setUp()
                call = call.replace(z, hx(os.path.dirname(self.artifact()) + "/x"))
                self.refused(self.cap(call, after), want)



OLD25 = os.environ.get("OLD25_CHECKER")


class Round26(unittest.TestCase):
    """Round 22's review (OLD25_CHECKER=PATH: round 22's checker passes each refused case or lacks
    the mode). (1) The replay plan and the sealed tree were written with open(), which follows a
    link the kernel replay's user put at the output, so the replay could read a plan other than the
    checked one: each output is now made new (O_EXCL, O_NOFOLLOW) or goes to standard output (-) for
    root to keep. (2) The axiom pass took its sources' search path from lake env, which runs the
    build's own lakefile.olean: --src-path derives it from the compiles in the build's logs, with no
    Lake. (3) ld.lld's --trace does not report a linker script's INCLUDE, so a relink could read a
    file outside the seal: the relink now runs under bwrap with nothing outside the seal there."""

    manifest = staticmethod(Round16b.manifest)
    setUp = Round19.setUp
    toolchain = Round19.toolchain
    script = CapturedArgv.script
    relink_ws = Round23.relink_ws
    link = Round23.link

    def old25(self):
        spec = importlib.util.spec_from_file_location("lean_cap_check_old25", OLD25)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        return mod

    def old_script(self, *args):
        return subprocess.run([sys.executable, "-I", OLD25, *args], capture_output=True, text=True)

    def test_plan_through_link(self):
        tc, pin = self.toolchain()
        kc = pathlib.Path(self.root, "kc")
        kc.mkdir()
        (kc / "K.olean").write_bytes(b"k")
        want = f"{os.path.realpath(kc)}:{os.path.realpath(tc)}/lib/lean"
        out = pathlib.Path(self.root, "plan")
        victim = pathlib.Path(self.root, "forged")
        out.mkdir()
        os.symlink(victim, out / "lean-path")
        victim.write_text("/elsewhere")
        p = self.script("--replay-plan", pin, tc, str(out), "--root", str(kc))
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn(f"error: {out}: the plan not written as a new directory", p.stderr)
        self.assertEqual(victim.read_text(), "/elsewhere")
        # Round 22's checker writes the plan through the link another user put there.
        if OLD25:
            q = self.old_script("--replay-plan", pin, tc, str(out), "--root", str(kc))
            self.assertEqual(q.returncode, 0, q.stderr)
            self.assertEqual(victim.read_text(), want)
        # A link at OUT itself, and a file there.
        shutil.rmtree(out)
        os.symlink(self.root, out)
        self.assertIn("the plan not written as a new directory", self.script("--replay-plan", pin, tc, str(out), "--root", str(kc)).stderr)
        os.unlink(out)
        out.write_text("")
        self.assertIn("the plan not written as a new directory", self.script("--replay-plan", pin, tc, str(out), "--root", str(kc)).stderr)
        os.unlink(out)
        # A new directory, and standard output: the search path, then one module a line.
        p = self.script("--replay-plan", pin, tc, str(out), "--root", str(kc))
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(((out / "lean-path").read_text(), (out / "modules").read_text()), (want, "K\n"))
        self.assertEqual({(f.name, f.stat().st_mode & 0o7777) for f in out.iterdir()}, {("lean-path", 0o644), ("modules", 0o644)})
        p = self.script("--replay-plan", pin, tc, "-", "--root", str(kc))
        self.assertEqual((p.returncode, p.stdout), (0, f"{want}\nK\n"), p.stderr)
        self.assertIn("kernel replay of 1 modules", p.stderr)

    def test_tree_through_link(self):
        if not sudo():
            self.skipTest("no sudo: the root-owned tree is checked in the receipt")
        sealed = subprocess.run(["sudo", "-n", "mktemp", "-d", "/tmp/sealed-test.XXXXXX"], capture_output=True, text=True, check=True).stdout.strip()
        self.addCleanup(subprocess.run, ["sudo", "-n", "rm", "-rf", sealed], capture_output=True)
        subprocess.run(["sudo", "-n", "sh", "-c", f"printf data > {sealed}/f && chmod 755 {sealed} && chmod 444 {sealed}/f"], check=True)
        lines = lcc.tree(sealed)
        self.assertEqual(lines[1], [])
        out = pathlib.Path(self.root, "t.gz")
        victim = pathlib.Path(self.root, "forged")
        victim.write_text("keep")
        os.symlink(victim, out)
        p = self.script("--tree", sealed, str(out))
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn(f"error: {out}: not written as a new file", p.stderr)
        self.assertEqual(victim.read_text(), "keep")
        if OLD25:
            q = self.old_script("--tree", sealed, str(out))
            self.assertEqual(q.returncode, 0, q.stderr)
            self.assertEqual(gzip.decompress(victim.read_bytes()).decode().splitlines(), lines[0])
        # Standard output: the same bytes each time (no name, no time in the header).
        a, b = (subprocess.run([sys.executable, "-I", str(HERE / "lean-cap-check.py"), "--tree", sealed, "-"], capture_output=True) for _ in range(2))
        self.assertEqual((a.returncode, a.stdout), (0, b.stdout), a.stderr)
        self.assertEqual(gzip.decompress(a.stdout).decode().splitlines(), lines[0])
        self.assertIn(b"entries of", a.stderr)

    def src_ws(self):
        """A build in WORK (the root package's A.B and the path package's D, compiled from there),
        its sealed copy SEALED, a toolchain with sources (Init, Lake), and the build's log."""
        base = pathlib.Path(os.path.realpath(self.root))
        work, sealed, tc = base / "work", base / "sealed", base / "tcs"
        for ws in (work, sealed):
            (ws / "A").mkdir(parents=True)
            (ws / "A" / "B.lean").write_text("def b := 1\n")
            (ws / "vendor" / "dep").mkdir(parents=True)
            (ws / "vendor" / "dep" / "D.lean").write_text("def d := 1\n")
        for d in ("src/lean/Init", "src/lean/lake/Lake"):
            (tc / d).mkdir(parents=True)
        (tc / "src" / "lean" / "Init.lean").write_text("")
        log = base / "build.log"
        log.write_text(self.compiles(work, [(work, "A.B"), (work / "vendor" / "dep", "D")]))
        return str(work), sealed, str(tc), str(log)

    def compiles(self, work, mods) -> str:
        lines = []
        for d, m in mods:
            rel = m.replace(".", "/")
            lines.append(f"trace: {compile_cmd(str(work), f'{d}/{rel}.lean', f'{d}/.lake/build/lib/lean/{rel}.olean')}\n")
        return "".join(lines)

    def test_src_path(self):
        work, sealed, tc, log = self.src_ws()
        p = self.script("--src-path", work, str(sealed), tc, log)
        self.assertEqual((p.returncode, p.stdout), (0, f"{sealed}:{sealed}/vendor/dep\n"), p.stderr)
        self.assertIn("source search path of 2 directories", p.stderr)
        # Round 22's checker has no such mode: its receipt ran lake env printenv.
        if OLD25:
            q = self.old_script("--src-path", work, str(sealed), tc, log)
            self.assertEqual(q.returncode, 2, q.stderr)

        def refused(want, logs=(log,)):
            p = self.script("--src-path", work, str(sealed), tc, *logs)
            self.assertEqual(p.returncode, 1, p.stdout)
            self.assertIn(want, p.stderr)
            self.assertEqual(p.stdout, "")

        dep = sealed / "vendor" / "dep"
        cases = {
            # A workspace directory standing in for the toolchain's sources.
            "toolchain dir": (dep / "Init", "mkdir", f"error: {dep}: has Init, a root of the toolchain's sources"),
            "toolchain file": (sealed / "Lake.lean", "file", f"error: {sealed}: has Lake, a root of the toolchain's sources"),
            # A compiled module's root in another entry, which Lean's lookup by root may take.
            "root elsewhere": (dep / "A", "mkdir", f"error: module A.B: its root A is also in {dep}"),
            "root file elsewhere": (sealed / "D.lean", "file", f"error: module D: its root D is also in {sealed}"),
        }
        for name, (path, how, want) in cases.items():
            with self.subTest(name):
                path.mkdir() if how == "mkdir" else path.write_text("")
                refused(want)
                path.rmdir() if how == "mkdir" else path.unlink()
        with self.subTest("source a link"):
            src = sealed / "A" / "B.lean"
            os.rename(src, sealed / "B.lean.real")
            os.symlink(sealed / "B.lean.real", src)
            refused(f"error: module A.B: its source {src} is not a regular file")
            os.unlink(src)
            os.rename(sealed / "B.lean.real", src)
        with self.subTest("link on an entry"):
            os.rename(dep, sealed / "dep.real")
            os.symlink(sealed / "dep.real", dep)
            refused(f"error: {dep}: a source directory with a ':' or a link on its path, or no directory")
            os.unlink(dep)
            os.rename(sealed / "dep.real", dep)
        other = pathlib.Path(os.path.dirname(work), "other")
        cases = {
            "outside the workspace": ([(other, "E")], f"a compile whose source directory {other} is outside {work}"),
            "two directories": ([(pathlib.Path(work, "vendor", "dep"), "A.B")], f"error: module A.B: compiled from both {sealed} and {dep}"),
        }
        for name, (mods, want) in cases.items():
            with self.subTest(name):
                bad = pathlib.Path(self.root, "bad.log")
                bad.write_text(self.compiles(work, mods))
                refused(want, (log, str(bad)))
        with self.subTest("source not its olean's module"):
            bad = pathlib.Path(self.root, "bad.log")
            bad.write_text(self.compiles(work, [(work, "A.B")]).replace("A/B.lean -o", "A/C.lean -o"))
            refused("is not its olean", (str(bad),))
        self.assertEqual(self.script("--src-path", work, str(sealed), tc, log).returncode, 0)

    def test_relink_include(self):
        tc, ws, so, obj = self.relink_ws()
        base = os.path.dirname(tc)
        inc = pathlib.Path(base, "inc.ld")
        inc.write_text("extra = 0x42;\n")
        # A sealed ir object that is a linker script, whose INCLUDE names a file outside the seal.
        script = pathlib.Path(os.path.dirname(obj), "S.c.o.export")
        script.write_text(f'INCLUDE "{inc}"\n')
        self.link(tc, so, [obj, "-nostdlib", str(script)])
        then = lcc.snapshot(str(ws))
        n, problems = lcc.relink_problems(then, str(ws), str(ws), tc, tc)
        self.assertEqual(n, 0)
        self.assertTrue(any(p.startswith("lib/libR.so: linking it again failed (1): ld.lld: error: ") and str(inc) in p for p in problems), problems)
        # Round 22's relink reads the file outside the seal, which --trace does not report, and
        # takes the bytes.
        if OLD25:
            old = self.old25()
            self.assertEqual(old.relink_problems(old.snapshot(str(ws)), str(ws), str(ws), tc, tc), (1, []))
        # Without the INCLUDE the script links again inside the seal.
        script.write_text("other = 0x43;\n")
        self.link(tc, so, [obj, "-nostdlib", str(script)])
        self.assertEqual(lcc.relink_problems(lcc.snapshot(str(ws)), str(ws), str(ws), tc, tc), (1, []))

    def test_relink_no_bwrap(self):
        tc, ws, so, obj = self.relink_ws()
        self.link(tc, so, [obj, "-nostdlib"])
        then = lcc.snapshot(str(ws))
        saved = lcc.BWRAP
        lcc.BWRAP = os.path.join(self.root, "no-bwrap")
        try:
            self.assertEqual(lcc.relink_problems(then, str(ws), str(ws), tc, tc), (0, [f"{lcc.BWRAP}: no bwrap to link again in, with nothing outside the seal visible"]))
        finally:
            lcc.BWRAP = saved


if __name__ == "__main__":
    unittest.main(verbosity=2)

