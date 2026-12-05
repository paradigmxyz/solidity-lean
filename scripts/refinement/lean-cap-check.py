#!/usr/bin/env python3
"""Checks that every Lean module of the root package in a `lake -v build` log was compiled under the
memory cap (`lean ... -M CAP`), whether it compiled in this build or was reused from an earlier one,
and that nothing else put a root artifact in place.

Usage: lean-cap-check.py [--may-be-empty] [--compiled MODULE]... [--lean BIN] [--out DIR]
                         [--snapshot FILE] --execve CAPTURE [--execve CAPTURE]... LOG CAP
       lean-cap-check.py --verify-snapshot FILE
       lean-cap-check.py --verify-sealed FILE DIR
       lean-cap-check.py --toolchain-digest TOOLCHAIN
       lean-cap-check.py --verify-toolchain PIN TOOLCHAIN
       lean-cap-check.py --replay-plan PIN TOOLCHAIN OUT (--root DIR | --ws WS --snapshot FILE)
       lean-cap-check.py --redact IN OUT

What ran is read from CAPTURE, the strace of the whole build (receipt.sh: `strace -f -q
--seccomp-bpf -e signal=none -xx -y -v -s 268435456 -e trace=TRACE_SET -e raw=RAW_SET lake ...`,
piped through `--redact`), not from the log. Lake's log and traces join a process's arguments with separators an
argument may itself contain: `-Dweak.x=y, -R` then `-M0` reads as `-R -M0` there, while Lean gets
`-M0` and runs with no limit. The capture holds every exec (execve and execveat, with its exact argv
and environment), every open that can write (with the kernel's path of the descriptor it returns,
-y), every write-family call with its whole buffer (-s is larger than any artifact), every rename,
link, mkdir, truncate, chdir and clone, and the calls that could write without a path this check
follows. From it:

- Lean is the toolchain's lean (--lean, default `lean --print-prefix`/bin/lean): any exec of that
  file, a copy of it (same size and sha256) under any name, or a program named `lean`, whether run
  by path or by file descriptor (execveat, fexecve). A script is followed through its `#!`
  interpreters as Linux follows them, and Lean run that way is Lean. An exec of a memfd, a deleted
  file, a /proc path or the dynamic loader (which runs a program no exec shows) fails: what ran
  cannot be known. The dynamic loader is any file named like one, or a copy (same size and
  sha256) of any loader the system has, the toolchain lean's interpreter among them: ld.so under
  another name is one. A program can still load another without an exec (a loader of its own
  making): what bounds Lean's memory there is the kernel's, receipt.sh's RLIMIT_DATA on every
  traced process, which no process can raise and which this check does not read.
- Every Lean process must run a mode this check reads: a compile of one `.lean` file with compile
  options only, `--run`, or options that only print (`--version`, `--print-prefix`). `--stdin`,
  `--server`, `--worker`, `--deps`, `--plugin`, `--load-dynlib` and any other fail.
- Every captured root compile must pass on its exact argv and environment, its `--setup` file must
  name no memory limit, and its `-o` must be absolute. Every captured `lean -M CAP --run FILE ARGS`
  (Certify.Tests.LeanRun), by any Lean as above, must run under the cap: Lean reads options only up
  to `--run`, so only `-M` options may come before it and FILE right after; it writes no olean.
- Every file in the zones (`.lake/build/lib/lean`, `.lake/build/ir` and `.lake/build/bin`) is bound to
  one writer by its kind (zone_kind). A root artifact (oleans, ileans, IR, C and bitcode) is
  written only by a capped root compile run by the toolchain's own lean (its real path, since Lean
  finds its library from where its executable is; a copy elsewhere is Lean for the mode checks but
  writes nothing), with no LD_PRELOAD or LD_AUDIT, and only its own outputs (its `-o`, `-i`, `-c`,
  `-b` and the files Lean writes beside the olean). An object (`ir/X.c.o.export`) is written only by
  the toolchain's clang that the root lake ran with that `-o`; a binary (`bin/X`) only by the
  toolchain's ld.lld that such a clang ran with `-o bin/X`, and the root's shared library
  (`.lake/build/lib/X.so`, a `target` the root lakefile links) likewise; Lake's own files (traces, hashes,
  response files, setup files) only by the root lake. The first process to write, create, rename
  onto or remove a file (or its temporary file) claims it, and no other process may touch it
  afterwards, so no second compile can replace an output. A file there is put in place only by a
  rename from its own temporary file, made by the same process; no process but the root lake makes
  a directory in or above the zones, and none removes one. An object in the `ir` of a package the
  root's lake-manifest.json names (dep_builds: `.lake/packages/NAME/.lake/build` for a git package,
  `DIR/.lake/build` for a path one) is bound the same way: only the toolchain's clang the root
  lake ran with that `-o` writes, renames onto or removes it. A symbolic link in or to the outputs, the receipts'
  directory or a directory above them, a `RENAME_EXCHANGE`, a node or directory made near the
  outputs, a rename of a directory that holds them (at any depth), a write to another process's
  memory, and any successful namespace, mount, io_uring, ptrace, process_vm_writev,
  open_by_handle_at or pidfd_getfd call fail the capture. With `--out DIR`, no traced process may
  write in DIR (the receipts').
- Paths are resolved as the process that used them saw them: each process's working directory is
  followed through chdir, fchdir and clone, and an open's file is the path the kernel gave for its
  descriptor. A path through procfs or /dev/fd (`/proc/self/cwd`, `/proc/PID/root`, `/dev/fd/N`),
  as a program, a working directory or the target of a write, rename or link, fails: this check, a
  process of its own, cannot resolve it as the build's process did.
- Each credited artifact is bound to its bytes. The check records what every write-family call of
  a capped root compile put in its output (offset, length and sha256 of each buffer, the offset
  followed through lseek and through the reads, raw in the capture, that move it); the file on
disk when the check runs must be exactly those bytes, each
  byte the last write that covered it, by the compile that put it in place. A write over bytes an
  earlier write put there (clang's ELF writer seeks back to fill in the header's section-table
  offset and count) is credited only when the earlier write had zeros there, as those placeholders
  are: the earlier buffer's sha256 is checked with zeros in the overwritten range, so any other
  overwrite fails. A write the trace shows only in part (short, unfinished, appended, cut by
  strace), a seek or read the trace does not show succeed, or a write through a descriptor the check did
  not see the compile open as its own output leaves that output with no credit. Calls that write without a write-family record (sendfile,
  copy_file_range, mmap, ftruncate) are not traced, so the bytes they leave do not match and fail.
- Every root compile the log says ran must be a captured compile of this build (the first CAPTURE)
  with the same command text, and every root module the log or its traces name must have its olean
  (and the .server and .private beside it, when present) credited this way by a captured capped
  root compile of one of the CAPTUREs (the later ones a receipt's earlier builds, for the modules
  this build replays).
- Every captured root compile of this build must be one the log shows ran, no two compiles of a
  capture may have one output, and each credited olean's compiles must compile the root's own
  source of its module (an absolute path under the root, outside `.lake`, ending in the module's
  path) and be the ones whose writes are credited. Every object and binary in `ir` and `bin` must
  have been put in place by its writer in one of the CAPTUREs.
- Every package object a root binary links (an argument of a root `bin/X.rsp` in a package's
  `ir`, linked_deps) must likewise be, byte for byte, what such a clang wrote and put in place in
  one of the CAPTUREs (receipt.sh removes them before its build, so each compiles there). The C it
  compiles is the package's own, from the package's compile, trusted as the pinned packages'
  elaboration code is. A package's static library a root binary links (`lib/X.a`
  outside lib/lean, an extern_lib) must be, byte for byte, what the toolchain's llvm-ar, run by the
  root lake with that archive as its own, wrote and put in place in one of the CAPTUREs, and each of
  its members, byte for byte, what a writer this check names wrote (its credit, not the file on
  disk, which a process could change between that write and llvm-ar's read) to a file of the
  same package's build directory with the member's name, put in place in one of them: an object in
  ir (the toolchain's clang), or an extern object (`X.o` outside ir and lib) that the system's
  assembler wrote as run by the system's cc, which the root lake ran with `-o` it (or the
  toolchain's clang so run).
  receipt.sh removes both before its build. The cc and the assembler are the system's (/usr/bin),
  trusted as the toolchain is; the cc may name no other program (-B, -wrapper, -specs, plugins,
  response files, GCC_EXEC_PREFIX, COMPILER_PATH) and none of the three may run with a loader
  variable (LD_PRELOAD, LD_AUDIT, LD_LIBRARY_PATH). The C an extern object compiles is the
  package's (its lakefile clones it at a pinned revision), trusted as the pinned packages'
  elaboration code is. The assembler opens its output with O_TRUNC and moves its offset with
  seeks and with reads of what it wrote; it seeks past bytes it never writes, which read as
  zeros. An extern object's credit so allows gaps of zeros (writes_match's holes), and a read of
  it by another process, or one the trace does not show finish, leaves it with none.
- Every file in a package's lib or ir (dep_files) must have been put in place in one of the
  CAPTUREs by its one writer (dep_artifact; receipt.sh removes them all before its build, which
  runs with --no-cache, so none comes from Lake's cache or Reservoir). A package's Lean artifact
  (lib/lean, an .ilean, .olean, .olean.server, .olean.private, .c or .hash in ir, ...) is, byte
  for byte, what the toolchain's lean the root lake ran wrote as one of that compile's outputs
  (dep_outputs: the -o, -i, -c and other artifact flags, all inside that package's build), the
  compile reading its module's source from the package's directory outside its .lake and loading,
  through --setup, only the toolchain's libraries (dep_setup_ok; a root compile likewise); any
  other file there (Lake's .trace, .log.json, .hash, .setup.json, .rsp), the root lake's. A
  package shared library (lib/X.so, which a package that sets precompileModules links from its
  objects and loads into its later compiles) is written, renamed and removed only by the
  toolchain's ld.lld under a clang the root lake ran as `clang -shared -o X.so @X.so.rsp`, and its
  response file only by the root lake. ld.lld writes a shared library through mmap, which no trace
  shows, so the check cannot bind its bytes from the capture: `--relink` links each package's and
  the root's shared library again from the sealed response file and the sealed objects the check
  bound, and requires the snapshot's bytes, as it does each binary. A --setup may load (plugins,
  dynlibs) only the toolchain's lib/lean, such a package shared library and the root's
  (setup_loads_ok). Lean code those compiles ran (the packages' elaboration code, and so the
  native code of their shared libraries) is trusted.
- A capture must be complete: it starts with `lake`'s execve under `-KleanMemory=CAP`, with no
  environment variable but ROOT_ENV's (receipt.sh runs it under `env -i`), every process
  in it was started by a clone this check saw, and the first process exits 0. A CAPTURE ending in
  `.gz` is read gzip-compressed.

`--redact IN OUT` (IN may be `-`) writes a capture fit to keep: every environment value but those
the check reads (KEPT_ENV; no LAKE* variable, which may hold a cache key) becomes `*redacted*`,
opens that cannot write are dropped, and each written buffer becomes its sha256 and length.
`--snapshot FILE`, once every check passed, requires each credited olean to be a regular file with
one link and no symbolic link on its path, and records every entry under `.lake/build/lib/lean`,
`ir` and `bin` and every other entry of `.lake/build/lib` (type, size, links, inode, sha256), and
as `dep:PATH` (PATH from the root) every package object and library a link's response file names,
every package Lean artifact and shared library and the response file beside it, each one the check
bound; `--verify-snapshot FILE`, run later in the same
directory, fails if any of them changed, so later steps of a receipt (tests, the axiom audit) read
exactly what this check credited. `--verify-sealed FILE DIR` checks DIR, a copy of the build's
`lib/lean`, `ir`, `bin` and the other entries of `lib` that receipt.sh binds read-only over them for the consumers, against
the snapshot (each entry's type, and a file's size and sha256), and that DIR and everything in it
is owned by root and writable by no one else: a consumer runs as an unprivileged user, so neither
the read-only bind nor a path through `/proc/PID/root` lets it change them. `--relink FILE WS
ORIG_ROOT ORIG_TOOLCHAIN TOOLCHAIN` links each binary and shared library FILE records again from
WS, a sealed copy of the workspace, and TOOLCHAIN (relink_problems) and fails unless each has the
bytes FILE and the sealed copy have.

`--toolchain-digest TOOLCHAIN` prints the sha256 of TOOLCHAIN's manifest (toolchain_manifest: every
entry's type, executable bit, path and sha256 or link target) and its number of entries, the line
a pin (toolchain-v4.35.0.sha256) holds; `--verify-toolchain PIN TOOLCHAIN` fails unless TOOLCHAIN
is, entry for entry, the one PIN pins. `--replay-plan PIN TOOLCHAIN OUT` checks the search path of
the kernel replay and writes it (OUT/lean-path) and the modules to replay (OUT/modules): with
`--ws WS --snapshot FILE`, WS's lib/lean, then each package's and the toolchain's, every olean in
the workspace's and packages' the snapshot's file and root's, writable by no one else; with
`--root DIR`, DIR and the toolchain's. No entry may hold a link or a ':', and no module may be in
two entries, so no package's file stands in for a root module. Only the first entry's modules are
replayed; a package's are bound to their captured compiles instead.

What this check cannot see: a process the trace did not follow (one started outside the build, or
a write made after the capture ended, which --verify-snapshot covers for the build's outputs); a
program run through binfmt_misc rather than an exec or `#!` line; a Lean library loaded without an
exec of lean (by dlopen); a script whose bytes changed between its exec and this check, which reads
it later; procfs mounted somewhere other than /proc; and the code a credited Lean process loaded
besides the lean binary (shared libraries found through LD_LIBRARY_PATH or the toolchain's own lib
directory are not hashed).

The log and trace checks below run as well, and each must pass too.

Run it in the root package's directory (the one with `.lake/build/`), right after the build: it reads
the build traces Lake recorded there.

Lake's verbose mode logs each process it runs as `CWD> ENV... CMD ARGS...` (Lake's mkCmdLog: the
environment's assignments, then the command and its arguments, space-separated), after its job's
header `[N/M] Built X`. For a module that is up to date it replays the log saved when the module
was built, under `[N/M] Replayed X`: that compile ran in an earlier build, perhaps under another cap.
Each command line is decoded into a Command; a Lean compile is a command whose program is `lean` and
whose arguments name a `.lean` source. It is the root package's unless its `-o` output is outside the
root's build directory, `.lake/build/` of the current directory (a dependency, under
`.lake/packages/` or a vendored package's own `.lake/`, which Lake builds with that package's
arguments); one without `-o` counts as the root's.

Each compile's arguments, and the arguments a trace records, are read the way Lean 4.35 reads them
(parse_lean_args: glibc's getopt_long with Lean's options), and a memory limit is any spelling Lean
honors: `-M X`, `-MX`, `-qMX`, `--memory=X`, `--memory X`, any unambiguous prefix of `--memory`,
and `-D max_memory=X`. Arguments Lean would refuse (an unknown, ambiguous or valueless option,
`--run`, more than one file) or POSIXLY_CORRECT in the logged environment fail the compile rather
than being skipped. The log and Module.leanArgs join arguments with separators an argument may
itself contain, so an argument with a space or `, ` in it reads as several; Lean refuses each of the
memory values such a split could hide (not numerals), and the trace check reads the arguments a
second, independent way.

A module's caps pass when they include CAP and none is above it: `lake build -KleanMemory=CAP` adds
`-M CAP` (lakefile.lean: the package's moreLeanArgs), and a library's own moreLeanArgs cap follows
it (`-M 6000 -M 3000`; Lean keeps the last). The check reads them from two places, and each must
pass:

- every root compile in the log, run in this build or replayed (a module reused from a build under
  another cap shows that cap here);
- the recorded trace of every root module the log names (a root compile's `-o` olean, or a job
  header `Built X` / `Replayed X` whose module X has a trace in `.lake/build/lib/lean/`): the trace
  file Lake wrote beside the olean (`X.trace`, JSON), whose `inputs` record the arguments Lake hashed
  into the module's trace as `Module.leanArgs: #[-M, CAP, ...]`, and whose saved `log` holds the
  compile's command line. The package's moreLeanArgs are part of that hash, so a module whose trace
  records another cap was built under it; a trace without the record, or a missing trace, fails.

The check also fails when no root compile ran at all: a log of nothing proves nothing (a build that
was up to date, or a log format this parser does not read). Callers make sure at least one root
module compiles. --may-be-empty accepts a log without one, for a build of modules that may all be
built already; it is never the only check. --compiled MODULE fails it unless the root module MODULE
compiled in this build (its olean is a run compile's -o), for a receipt that names what it checked.
"""

from __future__ import annotations

import bisect
import gzip
import hashlib
import json
import os
import re
import stat
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace

# An environment assignment as mkCmdLog writes it: NAME=VALUE, before the command.
ENV = re.compile(r"[A-Za-z_][A-Za-z0-9_]*=")
# A job's header: its status mark, [N/M], what the job did (Built, Replayed, Building, Ran, ...) and
# its target, then an optional duration.
HEADER = re.compile(r"^\S+ \[\d+/\d+\] (\w+) (\S+)(?: \(\S+\))?$")
# Where mkCmdLog's text starts: the working directory and "> ", after whatever prefix Lake's
# logger puts before the message ("trace: ", "info: ", an indent).
CMD = re.compile(r"(?:^|\s)(\S*)> ")
# A module name as a job header names it: dot-separated identifiers, no facet (`X:c.o`).
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
# The input a module's trace records its arguments under (Lake 4.35, Build/Module.lean:
# `addPureTrace mod.leanArgs "Module.leanArgs"`, captioned `Module.leanArgs: <toString args>`).
LEAN_ARGS = "Module.leanArgs"

# Lean 4.35's command line (src/util/shell.cpp, a multithreaded release build): its getopt_long
# optstring and long options. On Linux they go to glibc's getopt_long, which permutes the
# arguments (options may follow the file), accepts any unambiguous prefix of a long option
# (`--mem=0` is `--memory=0`), takes a short option's value from the rest of its word or the next
# word (`-M0`, `-M 0`), bundles short options without values (`-qM0`), takes a long option's
# required value after `=` or as the next word, and stops at `--`.
LEAN_OPTSTRING = "PdD:o:i:b:c:C:qgvVht:012j:012rR:M:012T:012ap:eE:Y:Z:H:s:012"
NO_ARG, REQUIRED, OPTIONAL = 0, 1, 2
LEAN_LONG = {
    "version": (NO_ARG, "v"), "help": (NO_ARG, "h"), "githash": (NO_ARG, "g"),
    "short-version": (NO_ARG, "V"), "run": (NO_ARG, "r"), "o": (OPTIONAL, "o"), "i": (OPTIONAL, "i"),
    "stdin": (NO_ARG, "I"), "root": (REQUIRED, "R"), "memory": (REQUIRED, "M"), "trust": (REQUIRED, "t"),
    "profile": (NO_ARG, "P"), "stats": (NO_ARG, "a"), "quiet": (NO_ARG, "q"), "deps": (NO_ARG, "d"),
    "src-deps": (NO_ARG, "O"), "deps-json": (NO_ARG, "N"), "timeout": (OPTIONAL, "T"),
    "c": (OPTIONAL, "c"), "bc": (OPTIONAL, "b"), "features": (NO_ARG, "f"), "exitOnPanic": (NO_ARG, "e"),
    "threads": (REQUIRED, "j"), "tstack": (REQUIRED, "s"), "server": (NO_ARG, "S"), "worker": (NO_ARG, "W"),
    "plugin": (REQUIRED, "p"), "load-dynlib": (REQUIRED, "l"), "setup": (REQUIRED, "u"),
    "error": (REQUIRED, "E"), "json": (NO_ARG, "J"), "print-prefix": (NO_ARG, "x"),
    "print-libdir": (NO_ARG, "L"), "incr-save": (REQUIRED, "Y"), "incr-load": (REQUIRED, "Z"),
    "incr-header-save": (REQUIRED, "H"),
}
# The options Lean's ShellOptions.process (src/Lean/Shell.lean) handles; any other (`-0`, `-C`,
# `--debug` in a release build) is "Unknown command line option" and exit 1.
LEAN_HANDLED = set("ejvVgfhcbsIroiRMTtqdONJaxLDSWPpluEYZH")
# The Lean option -M and --memory set (Shell.lean: `maxMemory.set`), which `-D max_memory=N` sets
# too (setConfigOption); shellMain reads it once, before elaboration, and 0 is no limit.
MAX_MEMORY = "max_memory"


@dataclass(frozen=True)
class LeanArgs:
    """Lean's reading of its arguments: its options in order as (option, value, spelling), its other
    arguments, and what in them Lean would refuse or this check cannot read."""

    options: tuple[tuple[str, str | None, str], ...]
    operands: tuple[str, ...]
    problems: tuple[str, ...]
    run_args: tuple[str, ...] | None = None
    """With `--run`, the arguments after it, which Lean does not read as options: the file, then its
    `main`'s arguments (shell.cpp stops calling getopt_long at `--run`; Shell.lean's shellMain)."""


RUNS = "`--run` runs the file rather than compiling it"


def parse_lean_args(args) -> LeanArgs:
    """ARGS (without the program) as glibc's getopt_long reads them for Lean."""
    options, operands, problems, run_args = [], [], [], None
    args = list(args)
    i = 0
    while i < len(args):
        a = args[i]
        i += 1
        if a == "--":
            operands += args[i:]
            break
        if a.startswith("--"):
            name, eq, value = a[2:].partition("=")
            exact = [n for n in LEAN_LONG if n == name]
            found = exact or [n for n in LEAN_LONG if n.startswith(name)]
            if not found:
                problems.append(f"unrecognized option `{a}`")
                continue
            if len({LEAN_LONG[n] for n in found}) > 1:
                problems.append(f"ambiguous option `{a}` ({', '.join('--' + n for n in found)})")
                continue
            has_arg, opt = LEAN_LONG[found[0]]
            spelling = f"--{name}{eq}"
            if has_arg == NO_ARG:
                if eq:
                    problems.append(f"option `{a}` takes no value")
                    continue
                options.append((opt, None, a))
            elif eq:
                options.append((opt, value, spelling))
            elif has_arg == OPTIONAL:
                # Every optional-value option of Lean's needs its value (Shell.lean: checkOptArg).
                problems.append(f"option `{a}` needs `=value`")
                continue
            elif i < len(args):
                options.append((opt, args[i], spelling + " "))
                i += 1
            else:
                problems.append(f"option `{a}` needs a value")
                continue
        elif a.startswith("-") and a != "-":
            j = 1
            while j < len(a):
                c = a[j]
                j += 1
                k = LEAN_OPTSTRING.find(c)
                if c == ":" or k < 0:
                    problems.append(f"unrecognized option `-{c}` in `{a}`")
                    continue
                if LEAN_OPTSTRING[k + 1 : k + 2] != ":":
                    options.append((c, None, f"-{c}"))
                    if c == "r" and j < len(a):
                        # Lean stops at `-r` in the middle of the word, and getopt_long leaves the
                        # whole word at optind, so Lean takes it for the file.
                        problems.append(f"`-r` is not the last option in `{a}`")
                        run_args = (a,)
                        break
                    continue
                if j < len(a):
                    options.append((c, a[j:], f"-{c}"))
                elif i < len(args):
                    options.append((c, args[i], f"-{c} "))
                    i += 1
                else:
                    problems.append(f"option `-{c}` needs a value")
                break
        else:
            operands.append(a)
            continue
        if options and options[-1][0] == "r":
            problems.append(RUNS)
            run_args = (*(run_args or ()), *args[i:])
            operands += run_args
            break
    for opt, _, spelling in options:
        if opt not in LEAN_HANDLED:
            problems.append(f"option `{spelling.strip()}` is unknown to Lean")
    return LeanArgs(tuple(options), tuple(operands), tuple(problems), run_args)


def memory_settings(parsed: LeanArgs) -> tuple[tuple[str, str], ...]:
    """The memory limits PARSED sets, in order, as (shown, value): every -M and --memory spelling, and
    every -D that names max_memory (also as `weak.max_memory` or with `«»`, which Lean's names
    accept)."""
    out = []
    for opt, value, spelling in parsed.options:
        if opt == "M":
            out.append((f"{spelling}{value}", value))
        elif opt == "D" and value is not None:
            name, eq, v = value.partition("=")
            bare = re.sub(r"[«»\s]", "", name)
            while bare.startswith("weak."):
                bare = bare.removeprefix("weak.")
            if eq and bare == MAX_MEMORY:
                out.append((f"{spelling}{value}", v))
    return tuple(out)


@dataclass(frozen=True)
class Command:
    """One process of the log: its working directory, environment, program and arguments."""

    cwd: str
    env: tuple[tuple[str, str], ...]
    program: str
    args: tuple[str, ...]


@dataclass(frozen=True)
class LeanCompile:
    """A Lean compile: its source, its olean (None without -o), the memory limits its arguments set
    (none, one or several, in order: caps their values, shown their spellings), whether it is the
    root package's, whether it ran in this build (not replayed from an earlier one), and what in its
    arguments Lean refuses or this check cannot read."""

    source: str
    output: str | None
    caps: tuple[str, ...]
    root: bool
    ran: bool
    shown: tuple[str, ...] = ()
    arg_problems: tuple[str, ...] = ()
    text: str = ""
    # The captured exec it was read from (None for one read from a log or trace).
    exec: object = field(default=None, compare=False)


@dataclass(frozen=True)
class Header:
    """A job's header: what the job did and its target."""

    action: str
    target: str


@dataclass(frozen=True)
class RecordedTrace:
    """A root module's trace file: the arguments it records as Module.leanArgs (None when it has no
    such record) and the Lean compiles of its saved log."""

    path: str
    lean_args: tuple[str, ...] | None
    compiles: tuple[LeanCompile, ...]


def decode_command(line: str) -> Command | None:
    """LINE's command, or None when LINE is not a command line of Lake's."""
    m = CMD.search(line)
    if m is None:
        return None
    words = line[m.end() :].split()
    env = []
    while words and ENV.match(words[0]):
        name, _, value = words.pop(0).partition("=")
        env.append((name, value))
    if not words:
        return None
    return Command(cwd=m.group(1), env=tuple(env), program=words[0], args=tuple(words[1:]))


def decode_header(line: str) -> Header | None:
    """LINE as a job's header, or None."""
    m = HEADER.match(line.rstrip("\n"))
    return None if m is None else Header(action=m.group(1), target=m.group(2))


def build_dir(root_dir: str) -> str:
    """The root package's build directory, with a trailing separator."""
    return os.path.join(os.path.normpath(root_dir), ".lake", "build") + os.sep


def decode_compile(cmd: Command, root_dir: str, ran: bool = True) -> LeanCompile | None:
    """CMD as a Lean compile, or None when it runs another program (leanc, the C compiler, git)."""
    if os.path.basename(cmd.program) != "lean":
        return None
    named = [a for a in cmd.args if a.endswith(".lean")]
    if not named:
        return None
    parsed = parse_lean_args(cmd.args)
    problems = list(parsed.problems)
    sources = [a for a in parsed.operands if a.endswith(".lean")]
    if len(parsed.operands) != 1 or len(sources) != 1:
        problems.append(f"Lean takes one file, not {' '.join(parsed.operands) or 'none'}")
    if any(name == "POSIXLY_CORRECT" for name, _ in cmd.env):
        problems.append("POSIXLY_CORRECT changes how Lean reads its options")
    # Lean keeps the last -o.
    outputs = [v for opt, v, _ in parsed.options if opt == "o" and v is not None]
    base = os.path.join(root_dir, cmd.cwd)
    output = os.path.normpath(os.path.join(base, outputs[-1])) if outputs else None
    settings = memory_settings(parsed)
    return LeanCompile(
        source=(sources or named)[0],
        output=output,
        caps=tuple(v for _, v in settings),
        root=output is None or output.startswith(build_dir(root_dir)),
        ran=ran,
        shown=tuple(x for x, _ in settings),
        arg_problems=tuple(problems),
        text=" ".join([cmd.program, *cmd.args]),
    )


@dataclass(frozen=True)
class LeanRun:
    """A `lean --run FILE ARGS` process, which runs FILE's `main` and writes no olean (a test module
    starts one with Certify.Tests.LeanRun.leanRun): FILE, the memory limits its options set, and what
    in its arguments Lean refuses or this check does not accept."""

    source: str
    caps: tuple[str, ...]
    shown: tuple[str, ...]
    arg_problems: tuple[str, ...]


def decode_run(args, env) -> LeanRun | None:
    """ARGS (without the program) and ENV of a `lean` process as a LeanRun, or None without `--run`.
    Lean reads options only up to `--run` and keeps the arguments after it as they are: the first is
    the file, the rest its `main`'s, so a `-M0` there is no option. Accepted only in the form leanRun
    starts it: `-M` options, `--run`, a `.lean` file, then anything."""
    parsed = parse_lean_args(args)
    if parsed.run_args is None:
        return None
    problems = [p for p in parsed.problems if p != RUNS]
    before = parsed.operands[: len(parsed.operands) - len(parsed.run_args)]
    if before:
        problems.append(f"`{' '.join(before)}` before `--run`, which Lean drops")
    source = parsed.run_args[0] if parsed.run_args else ""
    if not source.endswith(".lean"):
        problems.append(f"`--run` takes a `.lean` file first, not {source or 'nothing'}")
    others = [spelling.strip() for opt, _, spelling in parsed.options if opt not in ("M", "r")]
    if others:
        problems.append(f"options other than `-M` before `--run`: {' '.join(others)}")
    if any(name == "POSIXLY_CORRECT" for name, _ in env):
        problems.append("POSIXLY_CORRECT changes how Lean reads its options")
    settings = memory_settings(parsed)
    return LeanRun(source, tuple(v for _, v in settings), tuple(x for x, _ in settings), tuple(problems))


def decode_lean_args(text: str) -> tuple[str, ...]:
    """Lean's `toString` of an `Array String` (`#[-M, 6000]`, `#[]`) as its elements."""
    if not (text.startswith("#[") and text.endswith("]")):
        raise ValueError(f"{text!r} is not an array")
    inner = text[2:-1]
    return () if inner == "" else tuple(inner.split(", "))


def decode_trace(path: str, root_dir: str) -> RecordedTrace:
    """The trace file at PATH (Lake's BuildMetadata JSON). Raises ValueError when it is not one."""
    with open(path, encoding="utf-8") as f:
        doc = json.load(f)
    if not isinstance(doc, dict):
        raise ValueError("not a JSON object")
    inputs, log = doc.get("inputs"), doc.get("log")
    if not isinstance(inputs, list) or not isinstance(log, list):
        raise ValueError("no inputs or log list")
    lean_args = None
    for entry in inputs:
        if not (isinstance(entry, list) and len(entry) == 2 and isinstance(entry[0], str)):
            raise ValueError(f"input {entry!r} is not a [caption, value] pair")
        key, sep, value = entry[0].partition(": ")
        if key == LEAN_ARGS and sep:
            if lean_args is not None:
                raise ValueError(f"two {LEAN_ARGS} records")
            lean_args = decode_lean_args(value)
    compiles = []
    for entry in log:
        if not (isinstance(entry, dict) and isinstance(entry.get("message"), str)):
            raise ValueError(f"log entry {entry!r} has no message")
        cmd = decode_command(entry["message"])
        c = None if cmd is None else decode_compile(cmd, root_dir, ran=False)
        if c is not None:
            compiles.append(c)
    return RecordedTrace(path=path, lean_args=lean_args, compiles=tuple(compiles))


def cap_problem(caps: tuple[str, ...], cap: str, shown: tuple[str, ...] | None = None) -> str | None:
    """What is wrong with the memory limits CAPS (spelled SHOWN, `-M X` by default) under CAP, or
    None: they must include CAP, and every one must be a limit no higher than it. Lean keeps the
    last, and 0 is no limit at all, so a 0 anywhere (the last one, or one a later limit could leave
    in force) fails, as does a value that is not an ASCII numeral."""
    have = " ".join(shown if shown is not None else (f"-M {x}" for x in caps)) or "no -M"
    if cap not in caps:
        return f"{have}, not -M {cap}"
    numerals = [x for x in caps if x.isascii() and x.isdigit()]
    if len(numerals) != len(caps):
        return f"{have}, not all numerals"
    if any(int(x) == 0 for x in caps):
        return f"{have}: -M 0 is no limit"
    if any(int(x) > int(cap) for x in caps):
        return f"{have}, above -M {cap}"
    return None


def trace_of_module(module: str, root_dir: str) -> str:
    """Where Lake keeps a root module's trace."""
    return os.path.join(build_dir(root_dir), "lib", "lean", *module.split(".")) + ".trace"


def check(lines, cap: str, root_dir: str, may_be_empty: bool = False):
    """The root compiles of LINES (those that ran, then those replayed), the recorded traces of the
    root modules they name, and the problems with any of them. A command line before any header
    counts as run."""
    ran, replayed = [], []
    problems = []
    replaying = False
    traces: dict[str, None] = {}
    for line in lines:
        h = decode_header(line)
        if h is not None:
            replaying = h.action == "Replayed"
            if h.action in ("Built", "Replayed") and MODULE.fullmatch(h.target):
                path = trace_of_module(h.target, root_dir)
                if os.path.exists(path):
                    traces.setdefault(path)
            continue
        cmd = decode_command(line)
        c = None if cmd is None else decode_compile(cmd, root_dir, ran=not replaying)
        if c is None or not c.root:
            continue
        (ran if c.ran else replayed).append(c)
        how = "compiled" if c.ran else "replayed: compiled in an earlier build"
        problems += [f"{c.source}: {how} with arguments Lean refuses or this check cannot read: {a}" for a in c.arg_problems]
        p = cap_problem(c.caps, cap, c.shown)
        if p is not None:
            problems.append(f"{c.source}: {how} with {p}")
        if c.output is not None and c.output.endswith(".olean"):
            traces.setdefault(c.output.removesuffix(".olean") + ".trace")
    recorded = []
    for path in traces:
        try:
            t = decode_trace(path, root_dir)
        except (OSError, ValueError) as e:
            problems.append(f"{path}: no readable recorded trace ({e})")
            continue
        recorded.append(t)
        if t.lean_args is None:
            problems.append(f"{path}: the trace records no {LEAN_ARGS}, so not the cap it was built under")
        else:
            parsed = parse_lean_args(t.lean_args)
            problems += [f"{path}: the trace records {LEAN_ARGS} that Lean refuses or this check cannot read: {a}" for a in parsed.problems]
            settings = memory_settings(parsed)
            p = cap_problem(tuple(v for _, v in settings), cap, tuple(x for x, _ in settings))
            if p is not None:
                problems.append(f"{path}: the trace records {LEAN_ARGS} with {p}")
        for c in t.compiles:
            if not c.root:
                continue
            problems += [f"{path}: the trace's saved compile of {c.source} has arguments Lean refuses or this check cannot read: {a}" for a in c.arg_problems]
            if (p := cap_problem(c.caps, cap, c.shown)) is not None:
                problems.append(f"{path}: the trace's saved compile of {c.source} has {p}")
    if not ran and not may_be_empty:
        problems.append("no root-package Lean compile ran in the log: nothing was checked")
    return ran + replayed, recorded, problems


def not_compiled(roots: list[LeanCompile], modules: list[str], root_dir: str) -> list[str]:
    """The problems of MODULES that no root compile of ROOTS that ran wrote the olean of."""
    built = {c.output for c in roots if c.ran}
    return [
        f"{m}: did not compile in this build"
        for m in modules
        if trace_of_module(m, root_dir).removesuffix(".trace") + ".olean" not in built
    ]


# A capture: strace output of one lake build (receipt.sh's trace set, with -f -q --seccomp-bpf
# -e signal=none -xx -y -v -s 268435456). Each line starts with the pid. A call that blocks is split:
# `name(args <unfinished ...>`, then `<... name resumed>rest`, which this joins per pid; an exec,
# rename, link or open that never resumes fails the capture, but for an open that can only create
# (O_CREAT|O_EXCL) whose thread exits next (its group's exit ended it in the call). Strings are
# \xHH bytes (-xx), and file descriptors carry their path (-y): `AT_FDCWD<\x2f...>`, `3<\x2f...>`,
# `4<\x2f\x6d\x65\x6d\x66\x64...>(deleted)`, `5<pipe:[123]>` (no file); a call that opens a file returns
# `= N<path>`, the kernel's path of what it opened. A thread that runs execve takes over its thread
# group's leader: `T execve(... <pid changed to L ...>`, `L +++ superseded by execve in pid T +++`, then
# L's own `<... execve resumed>` with a meaningless result. The data of the write calls (write, writev,
# pwrite64, pwritev, pwritev2) is in the capture --redact keeps only as its sha256 and length
# (`@sha256:HEX:N`), or `@trunc` for a string strace cut at -s.
TRACE_SET = (
    "execve", "execveat", "open", "openat", "openat2", "creat", "truncate", "rename", "renameat",
    "renameat2", "link", "linkat", "symlink", "symlinkat", "mknod", "mknodat", "unlink", "unlinkat",
    "rmdir", "mkdir", "mkdirat", "chdir", "fchdir", "clone", "clone3", "fork", "vfork", "write",
    "writev", "pwrite64", "pwritev", "pwritev2", "unshare", "setns", "mount", "move_mount",
    "open_tree", "fsopen", "fsmount", "pivot_root", "chroot", "io_uring_setup", "process_vm_writev",
    "open_by_handle_at", "ptrace", "pidfd_getfd", "memfd_create", "lseek", "read", "readv", "preadv2",
)
# The calls strace prints raw (receipt.sh: -e raw=RAW_SET): the reads that move a descriptor's offset,
# whose buffers the check does not need. Their descriptor is a bare number then (no -y path), so a
# read the check cannot read as raw fails the capture.
RAW_SET = ("read", "readv", "preadv2")
# Calls that could change what the build writes without a path this check sees: namespaces and
# mounts, io_uring (its file operations are not syscalls), writes into other processes, opening a
# file by handle, and taking another process's descriptor. Any that succeeds fails the capture.
REFUSED_CALLS = frozenset({
    "unshare", "setns", "mount", "move_mount", "open_tree", "fsopen", "fsmount", "pivot_root", "chroot",
    "io_uring_setup", "process_vm_writev", "open_by_handle_at", "ptrace", "pidfd_getfd",
})
# The calls that write data through a descriptor: the check follows what a capped root compile
# writes to its own outputs, byte range by byte range; lseek moves where the next write starts.
WRITES = frozenset({"write", "writev", "pwrite64", "pwritev", "pwritev2"})
RECORD = re.compile(r"^(\d+) +(.*)$")
CALL = re.compile(r"(\w+)\(")
RESUMED = re.compile(r"<\.\.\. (\w+) resumed>")
# strace's resumption of a call the process left by exiting: the call never returned.
NO_RETURN = re.compile(r"\)\s*= \?")
EXITED = re.compile(r"\+\+\+ (exited with (\d+)|killed by .*|superseded by execve in pid (\d+)) \+\+\+")
SIGNAL = re.compile(r"--- .* ---")
UNFINISHED = " <unfinished ...>"
PID_CHANGED = re.compile(r" <pid changed to (\d+) \.\.\.>$")
# A string as -xx prints it, and the tokens that delimit arguments.
HEX_STRING = re.compile(r'"((?:\\x[0-9a-f]{2})*)"')
TOKEN = re.compile(r'"(?:\\x[0-9a-f]{2})*"|"|[()\[\]{}]|, ')
FD = re.compile(r"(AT_FDCWD|-?\d+)(?:<(.*)>)?(\(deleted\))?")
RESULT = re.compile(r"\s*= (-?\d+|\?|0x[0-9a-f]+)(?:<(.*?)>(\(deleted\))?)?(?: .*)?")
# The kernel's internal restart codes: a call interrupted by a signal before it did anything, which
# the kernel runs again (strace 6.8 shows "= ? ERESTARTNOINTR (To be restarted)").
RESTARTED = re.compile(r"\s*= \? (ERESTARTSYS|ERESTARTNOINTR|ERESTARTNOHAND|ERESTART_RESTARTBLOCK) ")
# Written data as --redact keeps it.
DIGEST = re.compile(r"@sha256:([0-9a-f]{64}):(\d+)")
TRUNCATED = "@trunc"
OPENS = ("open(", "openat(", "openat2(")
WRITE_FLAGS = ("O_WRONLY", "O_RDWR", "O_CREAT", "O_TRUNC", "O_APPEND")
# What a root Lean compile writes: its -o olean (with .server and .private beside it), the IR
# beside it, and its -i, -c and -b outputs; Lean writes some through a temporary file it renames
# (X.olean.tmp.PID, X.c.tmpPID). Lake's own files there (.hash, .trace, .setup.json) are not
# artifacts.
ARTIFACT = re.compile(r".*\.(olean|olean\.server|olean\.private|ilean|ir|ir\.sig|c|bc|ltar)")
TMP = re.compile(r"(.*?)\.tmp\.?\d+")
# Every file in the zones (lib/lean, ir and bin of the root's build) is one of four kinds, each
# written by one program only (what review round 14 found every writer of a receipt build to be):
# - an artifact (ARTIFACT, or its TMP file): by a capped root compile of the toolchain's lean whose
#   outputs it is;
# - an object, ir/X.c.o.export or .noexport, or clang's temporary `X.c.o-HEX.export.tmp` for it: by
#   the toolchain's clang, run by the root lake with `-o` that object;
# - a binary, any file in bin that is not Lake's, or ld.lld's temporary `X.tmpHEX` for it: by the
#   toolchain's ld.lld, run by the toolchain's clang that the root lake ran with `-o` that binary;
# - Lake's own file (any other: .hash, .trace, .rsp, .setup.json): by the root lake itself.
# Lake runs the root's lakefile in its own process, so the lakefile is reviewed source: what it
# writes counts as Lake's.
OBJECT = re.compile(r".*\.c\.o\.(?:export|noexport)")
OBJECT_TMP = re.compile(r"(.*\.c\.o)-[0-9a-f]+\.(export|noexport)\.tmp")
BIN_TMP = re.compile(r"(.*)\.tmp[0-9a-f]+")
LAKE_BIN_FILE = re.compile(r".*\.(?:hash|rsp|trace|json|log)")
# In a package's build directory, outside the zones: a static library (lib/X.a outside lib/lean)
# or llvm-ar's temporary file for it (X.a.temp-archive-ANY.a), and an extern object (X.o outside
# ir and lib), each written by one program only (Tracker.unauthorized).
LIBRARY_TMP = re.compile(r"(.*\.a)\.temp-archive-[^/]*\.a")
# What the system's cc may not be run with: options and variables that make it run, load or read
# programs and settings other than its own.
CC_REFUSED_ARGS = ("-B", "-wrapper", "-specs", "--specs", "-fplugin", "-iplugindir", "@", "--param=plugin")
CC_REFUSED_ENV = frozenset({"GCC_EXEC_PREFIX", "COMPILER_PATH"})
LOADER_ENV = frozenset({"LD_PRELOAD", "LD_AUDIT", "LD_LIBRARY_PATH"})
# ar's format: the magic, then each member's 60-byte header (name, mtime, uid, gid, mode, size,
# the terminator) and its data, padded to an even offset.
AR_MAGIC = b"!<arch>\n"
# The response file Lake writes for each binary's link (bin/X.rsp for bin/X): one double-quoted
# argument per line.
RSP = re.compile(r".*\.rsp")
RSP_LINE = re.compile(r'"((?:[^"\\]|\\.)*)"')
# Paths whose meaning depends on the process that uses them (procfs, /dev/fd and the links to it):
# the check, a process of its own, cannot resolve them as the build's process did.
PROCESS_PATH = re.compile(r"/proc(?:/.*)?|/dev/fd(?:/.*)?|/dev/std(?:in|out|err)")
# The dynamic loader by name: it runs the program it is given, which no exec shows.
LOADER = re.compile(r"ld-linux.*|ld\.so.*|ld-.*\.so.*")
LOADER_DIRS = ("/lib64", "/lib", "/usr/lib", "/usr/lib64", "/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu", "/lib/aarch64-linux-gnu", "/usr/lib/aarch64-linux-gnu")
# Lean's modes this check reads: a compile of one file with these options, `--run`, or options that
# only print. Any other (--stdin, --server, --worker, --deps, --plugin, --load-dynlib, the
# incremental ones) fails.
COMPILE_OPTIONS = frozenset("MoicbuJRDEjtTsqPae")
INFO_OPTIONS = frozenset("vVgxLhf")
# Environment variables whose values a redacted capture keeps (the ones the check reads); every
# other value is dropped.
KEPT_ENV = frozenset({
    "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_NUM_THREADS", "LEAN_SYSROOT", "ELAN_TOOLCHAIN", "PATH",
    "LD_LIBRARY_PATH", "POSIXLY_CORRECT", "UV_USE_IO_URING",
})
REDACTED = "*redacted*"
# The environment receipt.sh's traced builds start with (`env -i` and these): the first exec of a
# capture must have no other variable, so nothing the caller's shell holds reaches the build or its log.
ROOT_ENV = frozenset({"PATH", "HOME", "ELAN_HOME", "LEAN_NUM_THREADS", "UV_USE_IO_URING", "LANG"})


def kept_env(name: str) -> bool:
    return name in KEPT_ENV


@dataclass(frozen=True)
class Exec:
    """A successful exec of a capture: its thread group, the program it ran (a script's interpreter),
    its argv (as that program got it), its envp, and whether the program is the toolchain's lean or
    a copy of it."""

    pid: int
    path: str
    argv: tuple[str, ...]
    envp: tuple[str, ...]
    identical: bool = False


@dataclass(frozen=True)
class Credit:
    """What a capped root compile wrote to one of its outputs, through the descriptor it put in
    place: each write's (offset, length, sha256), whether where its bytes went is unknown, the
    exec of the compile that wrote it, and whether bytes no write covered are zeros (an extern
    object the assembler wrote to a file it truncated, seeking past what it had not written yet)."""

    tainted: bool
    chunks: tuple[tuple[int, int, str], ...]
    owner: Exec | None = None
    holes: bool = False


@dataclass(frozen=True)
class Capture:
    """A strace capture: its successful execs in order, what the writer of each root artifact,
    object and response file the capture put in place wrote to it (wrote directly, or renamed its
    temporary file to), by path, what in it cannot be read or is refused, the exec that put each
    object and binary in place, and for each binary the exec of the clang that linked it."""

    path: str
    execs: tuple[Exec, ...]
    problems: tuple[str, ...]
    credits: dict = field(default_factory=dict)
    placed: dict = field(default_factory=dict)
    linkers: dict = field(default_factory=dict)


def file_sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


class FileIdentity:
    """A program file: a path is it when it is the same file, or a copy (same size and sha256)."""

    def __init__(self, path: str):
        self.real = os.path.realpath(path)
        self.size = os.stat(self.real).st_size
        self._sha = None
        self._seen: dict[str, bool] = {}

    def matches(self, path: str) -> bool:
        real = os.path.realpath(path)
        if real == self.real:
            return True
        if real not in self._seen:
            try:
                same = os.stat(real).st_size == self.size
                if same:
                    if self._sha is None:
                        self._sha = file_sha256(self.real)
                    same = file_sha256(real) == self._sha
            except OSError:
                same = False
            self._seen[real] = same
        return self._seen[real]


LeanIdentity = FileIdentity


def elf_interp(path: str) -> str | None:
    """The program interpreter (PT_INTERP) of the ELF file at PATH, or None."""
    try:
        with open(path, "rb") as f:
            head = f.read(64)
            if head[:4] != b"\x7fELF" or head[5] not in (1, 2):
                return None
            end = "<" if head[5] == 1 else ">"
            if head[4] == 2:
                (phoff,) = struct.unpack_from(end + "Q", head, 0x20)
                entsize, num = struct.unpack_from(end + "HH", head, 0x36)
                fmt, at = end + "IIQQQQ", (2, 5)
            elif head[4] == 1:
                (phoff,) = struct.unpack_from(end + "I", head, 0x1C)
                entsize, num = struct.unpack_from(end + "HH", head, 0x2A)
                fmt, at = end + "IIIII", (1, 4)
            else:
                return None
            f.seek(phoff)
            table = f.read(entsize * num)
            for k in range(num):
                fields = struct.unpack_from(fmt, table, k * entsize)
                if fields[0] == 3:
                    f.seek(fields[at[0]])
                    return f.read(fields[at[1]]).split(b"\0")[0].decode("utf-8", "surrogateescape")
    except (OSError, struct.error, IndexError):
        return None
    return None


def zone_kind(p: str, build: str) -> tuple[str, str] | None:
    """What the file at P is, if in a zone of the build directory BUILD: its kind (artifact, object,
    binary, which a shared library in its lib is too, or lake) and the file it is or is a temporary
    file of."""
    bin_dir, ir = os.path.join(build, "bin"), os.path.join(build, "ir")
    lib = os.path.join(build, "lib", "lean")
    if p.startswith(bin_dir + os.sep):
        tmp = BIN_TMP.fullmatch(p)
        final = tmp.group(1) if tmp else p
        return ("lake", p) if LAKE_BIN_FILE.fullmatch(final) and tmp is None else ("binary", final)
    if os.path.dirname(p) == os.path.join(build, "lib") and os.path.basename(p) != "lean":
        # The root's shared library (lib/X.so, a Dynlib target's), linked as a binary is, or
        # Lake's own file beside it.
        tmp = BIN_TMP.fullmatch(p)
        final = tmp.group(1) if tmp else p
        return ("binary", final) if final.endswith(".so") else ("lake", p)
    if not (p.startswith(lib + os.sep) or p.startswith(ir + os.sep)):
        return None
    tmp = TMP.fullmatch(p)
    final = tmp.group(1) if tmp else p
    if ARTIFACT.fullmatch(final):
        return "artifact", final
    if p.startswith(ir + os.sep):
        if (m := OBJECT_TMP.fullmatch(p)) is not None:
            return "object", f"{m.group(1)}.{m.group(2)}"
        if OBJECT.fullmatch(p):
            return "object", p
    return "lake", p


def dep_builds(root_dir: str) -> tuple[str, ...]:
    """The build directory of each package the root's lake-manifest.json names, by the path Lake
    names it (the root's, joined with PACKAGES_DIR/NAME/.lake/build for a git package and
    DIR/.lake/build for a path package; either may be a link, as a workspace that shares another's
    packages has); none without a manifest. A directory that is absolute, climbs out with .., or
    resolves into the root's own build is refused."""
    root = os.path.realpath(root_dir)
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            manifest = json.load(f)
    except FileNotFoundError:
        return ()
    packages_dir = manifest.get("packagesDir") or os.path.join(".lake", "packages")
    out = []
    for pkg in manifest.get("packages", []):
        rel = pkg.get("dir") if pkg.get("type") == "path" else os.path.join(packages_dir, str(pkg.get("name")))
        if not isinstance(rel, str) or os.path.isabs(rel) or ".." in rel.split("/") or os.path.normpath(rel) in (".", ".lake"):
            raise ValueError(f"lake-manifest.json: package {pkg.get('name')!r} has the directory {rel!r}, not one inside the root")
        d = os.path.normpath(os.path.join(root, rel))
        real, build = os.path.realpath(d), os.path.join(root, ".lake", "build")
        if real == root or real == build or real.startswith(build + os.sep):
            raise ValueError(f"lake-manifest.json: package {pkg.get('name')!r} resolves to {real}, the root or its build")
        out.append(os.path.join(d, ".lake", "build"))
    return tuple(out)


def dep_object(p: str, deps: tuple[str, ...]) -> tuple[str, str] | None:
    """("object", the object it is or is a temporary file of) for P an object in the ir of one of
    the package build directories DEPS, else None."""
    for d in deps:
        if p.startswith(os.path.join(d, "ir") + os.sep):
            if (m := OBJECT_TMP.fullmatch(p)) is not None:
                return "object", f"{m.group(1)}.{m.group(2)}"
            if OBJECT.fullmatch(p):
                return "object", p
    return None


def dep_input(p: str, deps: tuple[str, ...]) -> str | None:
    """What P is as a link input from a package build directory of DEPS: "object" (in its ir),
    "library" (a static library in its lib, outside lib/lean), or None."""
    if os.path.normpath(p) != p:
        return None
    for d in deps:
        if p.startswith(os.path.join(d, "ir") + os.sep) and OBJECT.fullmatch(p):
            return "object"
        lib = os.path.join(d, "lib") + os.sep
        if p.startswith(lib) and not p.startswith(lib + "lean" + os.sep) and p.endswith(".a"):
            return "library"
    return None


def dep_extern(p: str, deps: tuple[str, ...]) -> tuple[str, str] | None:
    """("library", the archive) for P a static library in the lib of one of the package build
    directories DEPS (outside lib/lean) or llvm-ar's temporary file for one; ("extobj", P) for P an
    extern object there (X.o outside ir and lib); else None."""
    for d in deps:
        if not p.startswith(d + os.sep):
            continue
        rel = os.path.relpath(p, d)
        top = rel.split(os.sep)[0]
        if top == "lib" and not rel.startswith(os.path.join("lib", "lean") + os.sep):
            if (m := LIBRARY_TMP.fullmatch(p)) is not None:
                return "library", m.group(1)
            if p.endswith(".a"):
                return "library", p
        elif top != "ir" and top != "lib" and p.endswith(".o"):
            return "extobj", p
    return None


def dep_artifact(p: str, deps: tuple[str, ...]) -> tuple[str, str] | None:
    """What P is in the lib or ir of one of the package build directories DEPS, past what dep_object
    and dep_extern find there: ("departifact", the file it is or is a temporary file of) for a Lean
    artifact in its lib/lean or ir (ARTIFACT, or its TMP file); ("depshared", the library) for a
    shared library in its lib (X.so, or ld.lld's temporary file for it), which a package that
    precompiles its modules loads into its own compiles; else ("deplake", P), Lake's own file
    (.hash, .trace, .rsp, .setup.json); None outside them."""
    for d in deps:
        lib, ir = os.path.join(d, "lib"), os.path.join(d, "ir")
        if not (p.startswith(lib + os.sep) or p.startswith(ir + os.sep)):
            continue
        tmp = TMP.fullmatch(p)
        final = tmp.group(1) if tmp else p
        if (p.startswith(ir + os.sep) or p.startswith(os.path.join(lib, "lean") + os.sep)) and ARTIFACT.fullmatch(final):
            return "departifact", final
        if p.startswith(lib + os.sep):
            m = BIN_TMP.fullmatch(p)
            shared = m.group(1) if m else p
            if shared.endswith(".so"):
                return "depshared", shared
        return "deplake", p
    return None


def ar_members(data: bytes) -> list[tuple[str, bytes]] | None:
    """The (name, bytes) of each member of DATA, an ar archive (GNU or BSD names; the symbol tables
    and the long-name table skipped), or None when DATA is not one this reads (a thin archive among
    them)."""
    if not data.startswith(AR_MAGIC):
        return None
    pos, names, out = len(AR_MAGIC), b"", []
    while pos < len(data):
        head = data[pos : pos + 60]
        if len(head) != 60 or head[58:60] != b"`\n":
            return None
        try:
            size = int(head[48:58].decode("ascii").strip() or "x")
        except ValueError:
            return None
        body = data[pos + 60 : pos + 60 + size]
        if size < 0 or len(body) != size:
            return None
        pos += 60 + size + (size & 1)
        name = head[:16].decode("utf-8", "surrogateescape").rstrip(" ")
        if name in ("/", "/SYM64/", "__.SYMDEF", "__.SYMDEF SORTED"):
            continue
        if name == "//":
            names = body
            continue
        if name.startswith("#1/"):
            try:
                n = int(name[3:])
            except ValueError:
                return None
            name, body = body[:n].rstrip(b"\0").decode("utf-8", "surrogateescape"), body[n:]
        elif name.startswith("/") and name[1:].isdigit():
            off = int(name[1:])
            end = names.find(b"\n", off)
            if end < 0:
                return None
            name = names[off:end].decode("utf-8", "surrogateescape")
        name = name.removesuffix("/")
        if not name or "/" in name:
            return None
        out.append((name, body))
    return out


def rsp_args(path: str) -> list[str] | None:
    """The arguments of a response file Lake wrote (one double-quoted, backslash-escaped argument a
    line), or None when a line is not one."""
    with open(path, encoding="utf-8") as f:
        lines = f.read().splitlines()
    out = []
    for line in lines:
        m = RSP_LINE.fullmatch(line)
        if m is None:
            return None
        out.append(re.sub(r"\\(.)", r"\1", m.group(1)))
    return out


def linked_deps(root_dir: str) -> list[str]:
    """Every argument of a link's response file that is a package object or static library
    (dep_input), sorted: a root binary's (.lake/build/bin/X.rsp), the root's shared library's
    (.lake/build/lib/X.so.rsp) and each package shared library's (beside it, link_rsps)."""
    root = os.path.realpath(root_dir)
    deps = dep_builds(root)
    out = set()
    for p in link_rsps(root):
        if not RSP.fullmatch(p) or os.path.islink(p) or not os.path.isfile(p):
            continue
        out |= {a for a in rsp_args(p) or () if dep_input(a, deps) is not None}
    return sorted(out)


def link_rsps(root: str) -> list[str]:
    """The response file of every link the build made under ROOT (a real path): each file in
    .lake/build/bin, each X.so.rsp in .lake/build/lib, and X.so.rsp beside each package shared
    library."""
    out = []
    for d, _, files in os.walk(os.path.join(root, ".lake", "build", "bin")):
        out += [os.path.join(d, name) for name in files]
    lib = os.path.join(root, ".lake", "build", "lib")
    if os.path.isdir(lib):
        out += [os.path.join(lib, name) for name in sorted(os.listdir(lib)) if name.endswith(".so.rsp")]
    out += [p + ".rsp" for p, kind in dep_files(tuple(os.path.realpath(d) for d in dep_builds(root))) if kind == "depshared"]
    return out


def shebang(path: str) -> tuple[str, str | None] | None:
    """The interpreter and optional argument a script's `#!` line names (Linux reads its first 256
    bytes), or None for a file that is no script."""
    try:
        with open(path, "rb") as f:
            head = f.read(256)
    except OSError:
        return None
    if not head.startswith(b"#!"):
        return None
    line = head[2:].split(b"\n")[0].strip(b" \t")
    interp, _, rest = line.replace(b"\t", b" ").partition(b" ")
    if not interp:
        return None
    rest = line[len(interp):].strip(b" \t")
    decode = lambda b: b.decode("utf-8", "surrogateescape")
    return decode(interp), (decode(rest) if rest else None)


@dataclass
class Context:
    """What a capture is checked against: the cap, the root package's directory, the toolchain's
    lean (and its dynamic loader, and its lake, clang and ld.lld beside it), and a directory no
    traced process may write (the receipts')."""

    cap: str
    root_dir: str
    lean: FileIdentity
    out_dir: str | None = None

    def __post_init__(self):
        self.build = os.path.join(os.path.realpath(self.root_dir), ".lake", "build")
        self.zones = tuple(os.path.join(self.build, *z) for z in (("lib", "lean"), ("ir",), ("bin",), ("lib",)))
        self.out_real = os.path.realpath(self.out_dir) if self.out_dir else None
        interp = elf_interp(self.lean.real)
        self.loader = FileIdentity(interp) if interp and os.path.isfile(interp) else None
        # Every dynamic loader the system has, by content: a copy under any name is still one.
        found = {os.path.realpath(interp)} if self.loader is not None else set()
        for d in LOADER_DIRS:
            try:
                names = os.listdir(d)
            except OSError:
                continue
            found |= {os.path.realpath(os.path.join(d, n)) for n in names if LOADER.fullmatch(n)}
        self.loaders = [FileIdentity(p) for p in sorted(found) if os.path.isfile(p)]
        tools = os.path.dirname(self.lean.real)
        self.programs = {os.path.realpath(os.path.join(tools, name)): name for name in ("ld.lld", "clang", "lake", "llvm-ar")}
        # The system's C compiler driver and assembler, by the file: an extern_lib's objects.
        for name, path in (("cc", "/usr/bin/cc"), ("as", "/usr/bin/as")):
            if os.path.isfile(path):
                self.programs.setdefault(os.path.realpath(path), name)
        # By the kernel's path, which is what strace -y shows.
        self.deps = tuple(os.path.realpath(d) for d in dep_builds(self.root_dir))
        # Each package's lib and ir, where only its own compiles and the root lake write
        # (dep_artifact), and the toolchain's library, whose files a package compile may load.
        self.dep_zones = tuple(os.path.join(d, z) for d in self.deps for z in ("lib", "ir"))
        self.tc_lib = os.path.join(os.path.dirname(os.path.dirname(self.lean.real)), "lib", "lean")

    def kind(self, p: str) -> tuple[str, str] | None:
        """What P is, if bound to one writer: a file of the zones (zone_kind), a package object, a
        package's static library or extern object (dep_extern), or a package's Lean artifact, shared
        library or Lake file (dep_artifact)."""
        return zone_kind(p, self.build) or dep_object(p, self.deps) or dep_extern(p, self.deps) or dep_artifact(p, self.deps)


def default_lean(cwd: str) -> str:
    """The lean of the toolchain CWD selects (`lean --print-prefix`/bin/lean)."""
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=cwd, capture_output=True, text=True, check=True).stdout.strip()
    return os.path.join(prefix, "bin", "lean")


def readonly_open(text: str) -> bool:
    """Whether TEXT (a record without its pid) is an open that cannot write: the check skips them,
    and a redacted capture drops them."""
    return text.startswith(OPENS) and "O_RDONLY" in text and not any(f in text for f in WRITE_FLAGS)


def split_args(text: str, i: int) -> tuple[list[tuple[int, int]], int | None]:
    """The spans of the top-level arguments of TEXT from I (just after a call's `(`), and the index
    after its closing paren (None when the text ends first)."""
    spans, depth, start = [], 0, i
    for m in TOKEN.finditer(text, i):
        t = m.group()
        if t == '"':
            raise ValueError(f"a string that is not -xx at {text[m.start():m.start() + 40]!r}")
        if t[0] == '"':
            continue
        if t in "([{":
            depth += 1
        elif t in ")]}":
            if depth == 0:
                if t != ")":
                    raise ValueError("unbalanced arguments")
                if text[start:m.start()].strip() or spans:
                    spans.append((start, m.start()))
                return spans, m.end()
            depth -= 1
        elif depth == 0:
            spans.append((start, m.start()))
            start = m.end()
    spans.append((start, len(text)))
    return spans, None


def hex_string(arg: str) -> str:
    """A -xx string argument's text."""
    m = HEX_STRING.fullmatch(arg.strip())
    if m is None:
        if HEX_STRING.match(arg.strip()) and arg.strip().endswith("..."):
            raise ValueError("a truncated string (strace's -s is too small)")
        raise ValueError(f"not a -xx string: {arg[:40]!r}")
    return bytes.fromhex(m.group(1).replace("\\x", "")).decode("utf-8", "surrogateescape")


def string_array(arg: str) -> tuple[str, ...]:
    """A -xx string array argument (argv, envp)."""
    arg = arg.strip()
    if not (arg.startswith("[") and arg.endswith("]")):
        raise ValueError(f"not an array: {arg[:40]!r} (strace needs -v for the environment)")
    inner = arg[1:-1]
    if inner == "":
        return ()
    spans, _ = split_args(inner + ")", 0)
    return tuple(hex_string(inner[a:b]) for a, b in spans)


def hex_bytes(h: str) -> bytes:
    """The bytes of a -xx string's text H (between its quotes)."""
    if len(h) % 4 or h[0::4].strip("\\") or h[1::4].strip("x"):
        raise ValueError(f"not a -xx string: {h[:40]!r}")
    return bytes.fromhex(h.replace("\\x", ""))


def data_token(arg: str) -> tuple[str, int] | None:
    """Written data, as --redact keeps it or as strace prints it: its sha256 and length, or None
    for data strace truncated."""
    arg = arg.strip()
    if arg == TRUNCATED or (arg.startswith('"') and arg.endswith('"...')):
        return None
    if (m := DIGEST.fullmatch(arg)) is not None:
        return m.group(1), int(m.group(2))
    if len(arg) >= 2 and arg[0] == arg[-1] == '"':
        data = hex_bytes(arg[1:-1])
        return hashlib.sha256(data).hexdigest(), len(data)
    raise ValueError(f"no data this check reads: {arg[:40]!r}")


def iov_array(arg: str) -> list[tuple[tuple[str, int] | None, int]]:
    """A writev iovec array: each element's data (as data_token reads it) and its iov_len."""
    arg = arg.strip()
    if not (arg.startswith("[") and arg.endswith("]")):
        raise ValueError(f"not an iovec array: {arg[:40]!r}")
    inner = arg[1:-1]
    if inner == "":
        return []
    spans, _ = split_args(inner + ")", 0)
    out = []
    for a, b in spans:
        el = inner[a:b].strip()
        if not (el.startswith("{") and el.endswith("}")):
            raise ValueError(f"not an iovec: {el[:40]!r}")
        body = el[1:-1]
        fs, _ = split_args(body + ")", 0)
        fields = dict(body[x:y].strip().partition("=")[::2] for x, y in fs)
        out.append((data_token(fields["iov_base"]), int(fields["iov_len"])))
    return out


def decode_hex_path(text: str | None) -> str | None:
    if not text or not re.fullmatch(r"(?:\\x[0-9a-f]{2})+", text):
        return None
    return bytes.fromhex(text.replace("\\x", "")).decode("utf-8", "surrogateescape")


@dataclass(frozen=True)
class Fd:
    """A file descriptor argument: AT_FDCWD or a number, the path -y shows for it (None for a pipe,
    socket or other non-path), and whether that file is deleted (a memfd's always is)."""

    cwd: bool
    path: str | None
    deleted: bool
    num: int | None = None


def decode_fd(arg: str) -> Fd:
    m = FD.fullmatch(arg.strip())
    if m is None:
        raise ValueError(f"not a file descriptor: {arg[:40]!r}")
    cwd = m.group(1) == "AT_FDCWD"
    return Fd(cwd, decode_hex_path(m.group(2)), m.group(3) is not None, None if cwd else int(m.group(1)))


@dataclass(frozen=True)
class Result:
    """A call's result: its value (None for `?`, a call whose end was not seen, which the check
    counts as done), the path -y shows for a returned descriptor, whether -y showed anything (a
    pipe or socket shows no path), and whether it is `? ERESTART...`: the kernel will restart the
    call, which strace then shows as a call of its own."""

    value: int | None
    path: str | None
    deleted: bool
    shown: bool = False
    restarted: bool = False

    @property
    def ok(self) -> bool:
        return self.value is None or self.value >= 0


def decode_result(text: str) -> Result:
    m = RESULT.fullmatch(text)
    if m is None:
        raise ValueError(f"no result this check reads: {text[:60]!r}")
    v = m.group(1)
    value = None if v == "?" else int(v, 16) if v.startswith("0x") else int(v)
    restarted = value is None and RESTARTED.match(text) is not None
    return Result(value, decode_hex_path(m.group(2)), m.group(3) is not None, m.group(2) is not None, restarted)


@dataclass(eq=False)
class Image:
    """What a thread group runs: the exec that started it; for a capped root compile of the
    toolchain's lean, the files it may write (None for any other); what the group ran before this
    exec (the image a fork shared with its parent); which of the toolchain's lake, clang and ld.lld
    it is, if any; and for clang, the file its last `-o` names."""

    exec: Exec | None
    outputs: frozenset[str] | None = None
    parent: Image | None = None
    kind: str | None = None
    target: str | None = None
    dep_outputs: frozenset[str] | None = None
    """For a compile of a package's module by the toolchain's lean, the package artifacts it may
    write (dep_outputs); None for any other."""


@dataclass(eq=False)
class Stream:
    """What a capped root compile wrote through one descriptor it opened on its own output or its
    temporary file: the path, the image, the offset the next write starts at, each write's
    (offset, length, sha256), and whether where some bytes went is unknown (O_APPEND, a short or
    unfinished write, data strace truncated, a read or seek the trace does not bind), and whether
    the file was empty when opened (O_TRUNC) and is an extern object, whose bytes no write covered
    are then zeros."""

    path: str
    owner: Image
    pos: int = 0
    chunks: list = field(default_factory=list)
    tainted: bool = False
    holes: bool = False


@dataclass
class Proc:
    """A traced task: its thread group, a one-element list holding its working directory (shared by
    tasks cloned with CLONE_FS; None when the check cannot follow it), and its descriptor table
    (shared by tasks cloned with CLONE_FILES): each descriptor a write-capable open returned, with
    the Stream it writes (None for any other file) and whether it closes on exec. Descriptors the
    capture never opened (inherited from outside it, dup'd) are not in it."""

    tg: int
    fs: list
    files: dict = field(default_factory=dict)


def lean_mode_problem(args) -> str | None:
    """None when Lean's ARGS (without the program) are a mode this check reads; else what is wrong."""
    parsed = parse_lean_args(args)
    if parsed.run_args is not None:
        return None
    letters = {opt for opt, _, _ in parsed.options}
    if not parsed.operands and letters and letters <= INFO_OPTIONS:
        return None
    if len(parsed.operands) == 1 and parsed.operands[0].endswith(".lean") and letters <= COMPILE_OPTIONS:
        return None
    others = sorted({spelling.strip() for opt, _, spelling in parsed.options if opt not in COMPILE_OPTIONS})
    if others:
        return f"with {' '.join(others)}, a mode this check does not accept"
    return f"on {' '.join(parsed.operands) or 'no file'}, not one .lean file"


def real_path(path: str) -> str:
    """PATH with its directory resolved (the file itself may be a temporary one, gone now)."""
    path = os.path.normpath(path)
    d, base = os.path.split(path)
    return os.path.join(os.path.realpath(d), base)


def lean_program(e: Exec) -> str:
    """The program name a compile of E reads as Lean's: its path when it is named lean, else `lean`
    for a copy of the toolchain's lean under another name."""
    return e.path if os.path.basename(e.path) == "lean" or not e.identical else "lean"


def authorized_outputs(e: Exec, ctx: Context, cwd: str | None) -> frozenset[str] | None:
    """The root artifacts E may write, or None: E must be a root compile with an absolute -o, -M CAP,
    arguments Lean reads as this check does, a --setup that sets no memory limit, and no preloaded
    code."""
    env = tuple((name, value) for name, _, value in (v.partition("=") for v in e.envp))
    if cwd is None or any(name in ("LD_PRELOAD", "LD_AUDIT") for name, _ in env):
        return None
    c = decode_compile(Command(cwd=".", env=env, program=lean_program(e), args=e.argv[1:]), ctx.root_dir)
    if c is None or not c.root or c.output is None or c.arg_problems or cap_problem(c.caps, ctx.cap, c.shown) is not None:
        return None
    parsed = parse_lean_args(e.argv[1:])
    if any(setup_problems(v) for opt, v, _ in parsed.options if opt == "u" and v is not None):
        return None
    for opt, v, _ in parsed.options:
        if opt == "u" and v is not None:
            try:
                with open(v, encoding="utf-8") as f:
                    doc = json.load(f)
            except (OSError, ValueError):
                return None
            if not setup_loads_ok(doc, ctx):
                return None
    last = {}
    for opt, v, _ in parsed.options:
        if opt in "oicb" and v is not None:
            last[opt] = v
    if not os.path.isabs(last["o"]):
        return None
    out = {real_path(os.path.join(cwd, v)) for v in last.values()}
    o = real_path(last["o"])
    stem = o.removesuffix(".olean")
    out |= {o + ".server", o + ".private", stem + ".ir", stem + ".ir.sig"}
    return frozenset(out)


def setup_paths(x) -> list:
    """Every path a --setup file's plugins, dynlibs or importArts name (a string, or an object's
    "path"), and None for any entry that is neither."""
    if isinstance(x, str):
        return [x]
    if isinstance(x, dict) and set(x) == {"path"} and isinstance(x["path"], str):
        return [x["path"]]
    if isinstance(x, list):
        return [p for v in x for p in setup_paths(v)]
    return [None]


def dep_setup_ok(setup: str, ctx: Context) -> bool:
    """Whether a package compile's --setup file loads only the toolchain's libraries (plugins,
    dynlibs; setup_loads_ok) and imports only artifacts of a package's lib/lean or ir or the
    toolchain's lib/lean (importArts, by the exact file Lean then reads)."""
    try:
        with open(setup, encoding="utf-8") as f:
            doc = json.load(f)
    except (OSError, ValueError):
        return False
    if not isinstance(doc, dict) or not isinstance(doc.get("importArts", {}), dict):
        return False
    zones = tuple(z + os.sep for z in ctx.dep_zones) + (ctx.tc_lib + os.sep,)
    if not setup_loads_ok(doc, ctx):
        return False
    for p in setup_paths(list(doc.get("importArts", {}).values())):
        if p is None or not os.path.realpath(p).startswith(zones):
            return False
    return True


def setup_loads_ok(doc, ctx: Context) -> bool:
    """Whether DOC, a compile's --setup file, loads only libraries whose bytes are bound: every
    plugins and dynlibs entry a regular file under the toolchain's lib/lean (the sealed toolchain's
    pin binds it), a package's shared library (lib/X.so, dep_artifact) or the root's
    (.lake/build/lib/X.so, zone_kind), each by its own path. ld.lld writes a shared library through
    mmap, which no trace shows, so --relink binds its bytes: it links the library again from its
    sealed response file and the objects the check bound, and requires the snapshot's bytes; and
    only that ld.lld may write, rename or remove it (Tracker.unauthorized)."""
    if not isinstance(doc, dict):
        return False
    for key in ("plugins", "dynlibs"):
        for p in setup_paths(doc.get(key, [])):
            real = os.path.realpath(p) if p is not None else None
            if real is None or not os.path.isfile(real):
                return False
            if real.startswith(ctx.tc_lib + os.sep):
                continue
            if dep_artifact(real, ctx.deps) == ("depshared", real) and real.endswith(".so"):
                continue
            if os.path.dirname(real) == os.path.join(ctx.build, "lib") and zone_kind(real, ctx.build) == ("binary", real):
                continue
            return False
    return True


def dep_outputs(e: Exec, ctx: Context, cwd: str | None) -> frozenset[str] | None:
    """The package artifacts E may write, or None: E must compile a package's module (no preloaded
    code, no --plugin or --load-dynlib, arguments Lean reads as this check does) with an absolute -o
    in that package's lib/lean, its source that package's file of the module the -o names (outside
    its .lake), every output in that package's build directory, and each --setup dep_setup_ok."""
    env = tuple((name, value) for name, _, value in (v.partition("=") for v in e.envp))
    if cwd is None or any(name in ("LD_PRELOAD", "LD_AUDIT") for name, _ in env):
        return None
    c = decode_compile(Command(cwd=".", env=env, program=lean_program(e), args=e.argv[1:]), ctx.root_dir)
    if c is None or c.root or c.output is None or c.arg_problems:
        return None
    last, setups = {}, []
    for opt, v, _ in parse_lean_args(e.argv[1:]).options:
        if opt in "pl":
            return None
        if opt in "oicb" and v is not None:
            last[opt] = v
        if opt == "u":
            setups.append(v)
    if "o" not in last or not os.path.isabs(last["o"]):
        return None
    o = real_path(last["o"])
    d = next((d for d in ctx.deps if o.startswith(os.path.join(d, "lib", "lean") + os.sep)), None)
    if d is None or not o.endswith(".olean"):
        return None
    module = os.path.relpath(o, os.path.join(d, "lib", "lean")).removesuffix(".olean")
    pkg = os.path.dirname(os.path.dirname(d))
    src = os.path.realpath(os.path.join(cwd, c.source))
    if not src.startswith(pkg + os.sep) or src.startswith(os.path.join(pkg, ".lake") + os.sep) or not src.endswith(os.sep + module + ".lean"):
        return None
    out = {real_path(os.path.join(cwd, v)) for v in last.values()}
    if any(not p.startswith(d + os.sep) for p in out):
        return None
    if any(v is None or not dep_setup_ok(os.path.join(cwd, v), ctx) for v in setups):
        return None
    stem = o.removesuffix(".olean")
    out |= {o + ".server", o + ".private", stem + ".ir", stem + ".ir.sig"}
    return frozenset(out)


class Tracker:
    """The process model and the checks of one capture, fed one joined record at a time."""

    def __init__(self, path: str, ctx: Context):
        self.path, self.ctx = path, ctx
        self.procs: dict[int, Proc] = {}
        self.images: dict[int, Image] = {}
        self.buffered: dict[int, list] = {}
        self.execs: list[Exec] = []
        self.problems: list[str] = []
        # The regular files the capture created (an open with O_CREAT) that are still at their path.
        self.created: set[str] = set()
        # The latest Stream opened on each path, and each output's credited Streams.
        self.streams: dict[str, Stream] = {}
        self.credits: dict[str, list[Stream]] = {}
        self.root: int | None = None
        self.root_exit: str | None = None
        # The image that created each file in self.created; the image that first wrote, created or
        # put in place each file of the zones (by the file it is or is a temporary file of), which
        # alone may touch it afterwards; and the exec that put each object and binary in place.
        self.creator: dict[str, Image | None] = {}
        self.claims: dict[str, Image | None] = {}
        self.placed: dict[str, Exec] = {}
        self.linkers: dict[str, Exec] = {}
        self._walked: dict[tuple[str, str], str | None] = {}
        self._scripts: dict[str, tuple[str, str | None] | None] = {}

    def walk(self, base: str, rel: str) -> str | None:
        """REL from the directory BASE with every component resolved as the kernel would now
        (symbolic links followed, `..` after them, a component that is gone kept as written), or
        None when it reaches a process-dependent path (procfs, /dev/fd) or loops."""
        key = (base, rel)
        if key in self._walked:
            return self._walked[key]
        cur = "/" if rel.startswith("/") else base
        parts = [p for p in reversed(rel.split("/")) if p not in ("", ".")]
        hops, out = 0, None
        while not PROCESS_PATH.fullmatch(cur):
            if not parts:
                out = cur
                break
            c = parts.pop()
            if c == "..":
                cur = os.path.dirname(cur)
                continue
            nxt = os.path.join(cur, c)
            try:
                st = os.lstat(nxt)
            except OSError:
                cur = nxt
                continue
            if not stat.S_ISLNK(st.st_mode):
                cur = nxt
                continue
            hops += 1
            if hops > 40:
                break
            try:
                target = os.readlink(nxt)
            except OSError:
                cur = nxt
                continue
            if target.startswith("/"):
                cur = "/"
            parts.extend(p for p in reversed(target.split("/")) if p not in ("", "."))
        self._walked[key] = out
        return out

    def resolve(self, proc: Proc, dirfd: Fd | None, path: str, follow: bool = False) -> str | None:
        """PATH as a call with DIRFD (None: the working directory) names it, its directories
        resolved (and the file itself when FOLLOW), or None when this check cannot know it: an
        unknown base, or a process-dependent path anywhere on the way."""
        if os.path.isabs(path):
            base = "/"
        elif dirfd is None or dirfd.cwd:
            base = dirfd.path if dirfd is not None and dirfd.path is not None else proc.fs[0]
        else:
            base = None if dirfd.deleted else dirfd.path
        if base is None or PROCESS_PATH.fullmatch(os.path.normpath(base)):
            return None
        base = os.path.normpath(base)
        head, _, tail = path.rpartition("/")
        if follow or tail in ("", ".", ".."):
            return self.walk(base, path)
        d = self.walk(base, head if head else ("/" if path.startswith("/") else "."))
        if d is None:
            return None
        p = os.path.join(d, tail)
        return None if PROCESS_PATH.fullmatch(p) else p

    def in_zone(self, p: str) -> bool:
        """Whether P is in a zone of the root's build or a package's lib or ir."""
        return any(p == z or p.startswith(z + os.sep) for z in self.ctx.zones + self.ctx.dep_zones)

    def guards_zone(self, p: str) -> bool:
        """Whether P is a zone or a directory above one: moving it moves what the zone holds."""
        return any(z == p or z.startswith(p.rstrip(os.sep) + os.sep) for z in self.ctx.zones + self.ctx.dep_zones)

    def in_out(self, p: str) -> bool:
        o = self.ctx.out_real
        return o is not None and (p == o or p.startswith(o + os.sep))

    def near_outputs(self, p: str) -> bool:
        """Whether P is in a zone or the receipts' directory, or is a directory above one."""
        o = self.ctx.out_real
        return self.in_zone(p) or self.guards_zone(p) or self.in_out(p) or (o is not None and o.startswith(p.rstrip(os.sep) + os.sep))

    def guarded(self, p: str | None) -> bool:
        """Whether P is a file in a zone: every one is written by one program only."""
        return p is not None and self.ctx.kind(p) is not None

    def is_loader(self, real: str) -> bool:
        """Whether REAL is a dynamic loader: by name, or by content any loader the system has (the
        toolchain lean's among them), under any name."""
        return LOADER.fullmatch(os.path.basename(real)) is not None or any(ld.matches(real) for ld in self.ctx.loaders)

    def is_root_lake(self, image: Image | None) -> bool:
        return image is not None and image.kind == "lake" and image.exec is not None and image.exec.pid == self.root

    def unauthorized(self, image: Image | None, kind: str, final: str) -> str | None:
        """None when IMAGE may write FINAL, a file of KIND in the zones; else why it may not."""
        if kind == "artifact":
            outputs = image.outputs if image else None
            if outputs is None:
                return "a root artifact only a capped root compile of the toolchain's lean may write"
            return None if final in outputs else "which is not one of its outputs"
        if kind == "lake":
            return None if self.is_root_lake(image) else "Lake's own file, which only the root lake may write"
        if kind == "object":
            ok = image is not None and image.kind == "clang" and self.is_root_lake(image.parent) and image.target == final
            return None if ok else f"an object only the toolchain's clang, run by the root lake with -o {final}, may write"
        if kind == "library":
            ok = image is not None and image.kind == "llvm-ar" and self.is_root_lake(image.parent) and image.target == final
            return None if ok else f"a package's static library only the toolchain's llvm-ar, run by the root lake with {final} as its archive, may write"
        if kind == "extobj":
            ok = image is not None and image.target == final and (
                (image.kind == "clang" and self.is_root_lake(image.parent))
                or (image.kind == "as" and image.parent is not None and image.parent.kind == "cc"
                    and image.parent.target == final and self.is_root_lake(image.parent.parent))
            )
            return None if ok else (
                f"an extern object only the system's assembler, run by the system's cc that the root lake ran with -o {final}"
                " (or the toolchain's clang so run), may write"
            )
        if kind == "departifact":
            ok = image is not None and image.dep_outputs is not None and final in image.dep_outputs and self.is_root_lake(image.parent)
            return None if ok else (
                "a package's Lean artifact only the toolchain's lean, run by the root lake to compile that package's module"
                " from its source to it, may write"
            )
        if kind == "deplake":
            return None if self.is_root_lake(image) else "Lake's own file in a package's build, which only the root lake may write"
        clang = image.parent if image is not None and image.kind == "ld.lld" else None
        ok = clang is not None and clang.kind == "clang" and clang.target == final and self.is_root_lake(clang.parent)
        what = "a package's shared library" if kind == "depshared" else "a binary"
        return None if ok else f"{what} only the toolchain's ld.lld, run by a clang the root lake ran with -o {final}, may write"

    def claim(self, where, pid, image, how, target, final) -> bool:
        """Whether IMAGE may touch TARGET, the file FINAL or a temporary file of it: the first image
        to touch FINAL claims it, and no other image may write, rename or remove it afterwards."""
        owner = self.claims.setdefault(final, image)
        if owner is image:
            return True
        self.problems.append(f"{where}: process {pid} ({self.describe(image)}) {how} {target}, but {final} is the output of another process ({self.describe(owner)})")
        return False

    def feed(self, n: int, pid: int, text: str):
        if self.root is None:
            self.root = pid
            self.procs[pid] = Proc(pid, [os.path.realpath(self.ctx.root_dir)])
            self.images[pid] = Image(None)
        self.apply(n, pid, text)

    def apply(self, n: int, pid: int, text: str):
        proc = self.procs.get(pid)
        if proc is None:
            # A task's records can come before its parent's clone returns.
            self.buffered.setdefault(pid, []).append((n, text))
            return
        if (m := EXITED.fullmatch(text)) is not None:
            if pid == self.root and m.group(3) is None:
                self.root_exit = m.group(1)
            return
        if SIGNAL.fullmatch(text):
            return
        m = CALL.match(text)
        if m is None:
            self.problems.append(f"{self.path}:{n}: a record this check cannot read: {text[:80]!r}")
            return
        name = m.group(1)
        try:
            spans, end = split_args(text, m.end())
            changed = None
            if end is None:
                c = PID_CHANGED.search(text)
                if name not in ("execve", "execveat") or c is None:
                    raise ValueError("no closing paren")
                changed = int(c.group(1))
                spans, _ = split_args(text[: c.start()] + ")", m.end())
                result = Result(0, None, False)
            else:
                result = decode_result(text[end:])
            self.call(f"{self.path}:{n}", pid, proc, name, [text[a:b].strip() for a, b in spans], result, changed)
        except (ValueError, IndexError, KeyError) as e:
            self.problems.append(f"{self.path}:{n}: a {name} this check cannot read: {e}")

    def call(self, where, pid, proc, name, args, result, changed):
        if name not in TRACE_SET:
            self.problems.append(f"{where}: {name}, a call this check does not read")
            return
        if name in REFUSED_CALLS:
            if result.ok:
                self.problems.append(f"{where}: process {pid} ran {name}, which this check refuses")
            return
        if name in WRITES:
            self.write_call(where, pid, proc, name, args, result)
            return
        if name == "lseek":
            self.seek_call(pid, proc, args, result)
            return
        if name in RAW_SET:
            self.read_call(pid, proc, name, args, result)
            return
        if name in ("clone", "clone3", "fork", "vfork"):
            if result.value is None or result.value <= 0:
                # A clone the kernel restarts made no child (copy_process frees it before
                # returning ERESTARTNOINTR); its restart is the next clone record.
                if result.value is None and not result.restarted:
                    self.problems.append(f"{where}: process {pid}'s {name} has no child this check can follow")
                return
            flags = " ".join(args)
            if "CLONE_NEW" in flags:
                self.problems.append(f"{where}: process {pid} cloned into a new namespace")
            child = result.value
            thread = "CLONE_THREAD" in flags
            self.procs[child] = Proc(
                proc.tg if thread else child,
                proc.fs if "CLONE_FS" in flags else [proc.fs[0]],
                proc.files if "CLONE_FILES" in flags else dict(proc.files),
            )
            if not thread:
                self.images[child] = self.images.get(proc.tg) or Image(None)
            for k, t in self.buffered.pop(child, []):
                self.apply(k, child, t)
            return
        if name in ("execve", "execveat"):
            self.exec_call(where, pid, proc, name, args, result, changed)
            return
        if name == "chdir":
            if result.ok:
                path = hex_string(args[0])
                p = self.resolve(proc, None, path, follow=True)
                if p is None:
                    self.problems.append(f"{where}: process {pid} changed to {path}, a directory this check cannot follow")
                proc.fs[0] = p
            return
        if name == "fchdir":
            if result.ok:
                fd = decode_fd(args[0])
                if fd.path is None or fd.deleted or PROCESS_PATH.fullmatch(os.path.normpath(fd.path)):
                    self.problems.append(f"{where}: process {pid} changed to a directory this check cannot follow")
                    proc.fs[0] = None
                else:
                    proc.fs[0] = os.path.normpath(fd.path)
            return
        if name in ("open", "openat", "openat2", "creat"):
            if not result.ok:
                return
            if name in ("open", "creat"):
                dirfd, path = None, hex_string(args[0])
                flags = args[1] if name == "open" else "O_WRONLY|O_CREAT|O_TRUNC"
            else:
                dirfd, path, flags = decode_fd(args[0]), hex_string(args[1]), args[2]
            if not any(f in flags for f in WRITE_FLAGS):
                return
            cloexec = "O_CLOEXEC" in flags
            if result.shown and result.path is None:
                # A pipe, socket or other descriptor with no file.
                if result.value is not None:
                    proc.files[result.value] = (None, cloexec)
                return
            target = os.path.normpath(result.path) if result.path is not None else self.resolve(proc, dirfd, path)
            stream = self.write(where, pid, proc, target, "opened to write", flags)
            if result.value is not None:
                proc.files[result.value] = (stream, cloexec)
            if target is not None and "O_CREAT" in flags and not result.deleted:
                self.created.add(target)
            return
        if name == "truncate":
            if result.ok:
                self.write(where, pid, proc, self.resolve(proc, None, hex_string(args[0]), follow=True), "truncated")
            return
        if name in ("rename", "renameat", "renameat2", "link", "linkat"):
            if not result.ok:
                return
            if name in ("rename", "link"):
                src, dst = (self.resolve(proc, None, hex_string(a)) for a in args[:2])
            else:
                src = self.resolve(proc, decode_fd(args[0]), hex_string(args[1]))
                dst = self.resolve(proc, decode_fd(args[2]), hex_string(args[3]))
            if name == "renameat2" and "RENAME_EXCHANGE" in " ".join(args[4:]):
                self.problems.append(f"{where}: process {pid} exchanged two files, which this check refuses")
                return
            self.move(where, pid, proc, name, src, dst)
            return
        if name in ("unlink", "unlinkat", "rmdir", "mkdir", "mkdirat"):
            if not result.ok:
                return
            if name in ("unlink", "rmdir", "mkdir"):
                path, target = hex_string(args[0]), self.resolve(proc, None, hex_string(args[0]))
            else:
                path = hex_string(args[1])
                target = self.resolve(proc, decode_fd(args[0]), path)
            if target is None:
                self.problems.append(f"{where}: process {pid} ran {name} on {path}, a path this check cannot follow")
                return
            removes_dir = name == "rmdir" or (name == "unlinkat" and "AT_REMOVEDIR" in " ".join(args[2:]))
            self.dir_call(where, pid, proc, name, target, removes_dir)
            # What is at the path now is no file the capture created.
            self.created.discard(target)
            self.creator.pop(target, None)
            if removes_dir:
                self.created = {p for p in self.created if not p.startswith(target + os.sep)}
            return
        if name in ("mknod", "mknodat"):
            if result.ok:
                target = self.resolve(proc, None, hex_string(args[0])) if name == "mknod" else self.resolve(proc, decode_fd(args[0]), hex_string(args[1]))
                if target is None or self.guards_zone(target) or self.in_zone(target) or self.in_out(target):
                    self.problems.append(f"{where}: process {pid} made a node at {target}, which this check refuses")
            return
        if name in ("symlink", "symlinkat"):
            if not result.ok:
                return
            # A NULL path makes nothing: the kernel faults on it (EFAULT) before it looks at the file
            # system, whatever result strace shows (ld.lld's workers, ended by its exit in a call
            # strace read only as NULL, resume with no return, = ?). A pointer strace could not
            # read is not NULL, and still fails the capture.
            if "NULL" in ((args[0], args[1]) if name == "symlink" else (args[0], args[2])):
                return
            # A link the build makes for itself (git's probe of the file system, a test's fixture)
            # is harmless while neither it nor what it names reaches the outputs or a
            # process-dependent path: the check resolves each call's directory when it runs, so a
            # link that led there and was gone by then would hide where a later call wrote.
            pointer = hex_string(args[0])
            if name == "symlink":
                link = self.resolve(proc, None, hex_string(args[1]))
            else:
                link = self.resolve(proc, decode_fd(args[1]), hex_string(args[2]))
            pointee = None if link is None else self.walk(os.path.dirname(link), pointer)
            if link is None or pointee is None or any(self.near_outputs(q) for q in (link, pointee)):
                self.problems.append(
                    f"{where}: process {pid} made a symbolic link {link} to {pointer} near the outputs, which this check refuses"
                )
            return
        # memfd_create is followed only to its exec.

    def exec_call(self, where, pid, proc, name, args, result, changed):
        if name == "execve":
            dirfd, path, argv, envp, empty = None, hex_string(args[0]), string_array(args[1]), string_array(args[2]), False
        else:
            dirfd, path, argv, envp = decode_fd(args[0]), hex_string(args[1]), string_array(args[2]), string_array(args[3])
            empty = path == "" and "AT_EMPTY_PATH" in " ".join(args[4:])
        if not result.ok:
            return
        what = f"{where}: process {pid}"
        # The name the kernel gives a script's interpreter: the path, or /dev/fd/N[/PATH] for a
        # descriptor.
        filename = path
        if dirfd is not None and not dirfd.cwd and not os.path.isabs(path):
            filename = f"/dev/fd/{dirfd.num}" + (f"/{path}" if path else "")
        if empty:
            real = dirfd.path
            if real is None or dirfd.deleted or real.startswith("/memfd:"):
                self.problems.append(f"{what} ran a file descriptor with no file this check can read (a memfd or a deleted file)")
                real = None
            else:
                real = os.path.normpath(real)
                if PROCESS_PATH.fullmatch(real):
                    self.problems.append(f"{what} ran {real}, a path this check cannot follow")
                    real = None
        else:
            real = self.resolve(proc, dirfd, path, follow=True)
            if real is None:
                self.problems.append(f"{what} ran {path}, a path this check cannot follow")
        if real is not None and not os.path.isfile(real):
            self.problems.append(f"{what} ran {real}, which is not a file now, so this check cannot tell what it ran")
            real = None
        # A script runs its interpreter (up to four levels, as Linux allows) with
        # [INTERP, ARG?, FILENAME, ARGV[1:]...].
        program, run_argv = real, list(argv)
        for level in range(5):
            if program is None:
                break
            if self.is_loader(program):
                self.problems.append(f"{what} ran the dynamic loader {program}, which runs a program no exec shows")
                program = None
                break
            if self.ctx.lean.matches(program):
                break
            if program not in self._scripts:
                self._scripts[program] = shebang(program)
            script = self._scripts[program]
            if script is None:
                break
            if level == 4:
                self.problems.append(f"{what} ran {real} through more interpreters than Linux follows")
                program = None
                break
            interp, arg = script
            run_argv = [interp, *([arg] if arg is not None else []), filename, *run_argv[1:]]
            filename = interp
            nxt = self.resolve(proc, None, interp, follow=True)
            if nxt is None or not os.path.isfile(nxt):
                self.problems.append(f"{what} ran {real}, whose interpreter {interp} this check cannot follow")
                program = None
                break
            program = nxt
        tg = proc.tg
        files = {k: v for k, v in proc.files.items() if not v[1]}
        if changed is not None:
            # The thread took over its group's leader.
            if pid != changed:
                self.procs.pop(pid, None)
            self.procs[changed] = Proc(changed, proc.fs, files)
            tg = changed
        else:
            proc.files = files
        identical = program is not None and self.ctx.lean.matches(program)
        e = Exec(tg, program or real or path, tuple(run_argv), envp, identical)
        self.execs.append(e)
        # Only the toolchain's own lake, clang and ld.lld (by the file, not a copy) may write the
        # zones' files that are not Lean's; clang's is the file its last -o names.
        kind = self.ctx.programs.get(os.path.realpath(program)) if program is not None else None
        target = None
        if kind in ("clang", "cc", "as"):
            for k, a in enumerate(run_argv[1:], 1):
                if a == "-o" and k + 1 < len(run_argv):
                    target = run_argv[k + 1]
                elif a.startswith("-o") and a != "-o":
                    target = a[2:]
        elif kind == "llvm-ar":
            # llvm-ar OPERATION ARCHIVE MEMBER... (Lake: llvm-ar rcs ARCHIVE @RSP).
            target = next((a for a in run_argv[2:] if not a.startswith(("-", "@"))), None)
        # The system's cc and assembler and the toolchain's llvm-ar run as themselves only: no
        # loader variable, and no cc option or variable that names another program.
        names = {v.partition("=")[0] for v in envp}
        if kind in ("cc", "as", "llvm-ar") and names & LOADER_ENV:
            target = None
        if kind == "cc" and (names & CC_REFUSED_ENV or any(a.startswith(CC_REFUSED_ARGS) for a in run_argv[1:])):
            target = None
        if target is not None:
            cwd = proc.fs[0]
            target = None if cwd is None and not os.path.isabs(target) else real_path(os.path.join(cwd or "/", target))
        image = Image(e, parent=self.images.get(proc.tg), kind=kind, target=target)
        named = "lean" in (os.path.basename(e.path), os.path.basename(path))
        if named or identical:
            mode = lean_mode_problem(run_argv[1:])
            if mode is not None:
                self.problems.append(f"{what} ran Lean {mode}: {' '.join(run_argv[1:])[:200]}")
            elif identical and os.path.realpath(program) == self.ctx.lean.real:
                # Only the toolchain's own file: Lean finds its library from where its executable
                # is, so a copy elsewhere may compile against another one.
                image.outputs = authorized_outputs(e, self.ctx, proc.fs[0])
                image.dep_outputs = dep_outputs(e, self.ctx, proc.fs[0])
        self.images[tg] = image

    def dir_call(self, where, pid, proc, name, target, removes_dir):
        """Checks an unlink, rmdir or mkdir of TARGET: in or above the zones only the root lake makes
        directories, no process removes one, and a file there is removed only by its writer, or by
        the root lake before any process in this capture has touched it."""
        image = self.images.get(proc.tg)
        who = f"{where}: process {pid} ({self.describe(image)})"
        if self.in_out(target):
            self.problems.append(f"{who} ran {name} on {target}, in the receipts' directory")
            return
        if not (self.in_zone(target) or self.guards_zone(target) or self.ctx.kind(target) is not None):
            return
        if name in ("mkdir", "mkdirat"):
            if not (self.in_zone(target) or self.guards_zone(target)):
                return
            if not self.is_root_lake(image):
                self.problems.append(f"{who} made the directory {target} in or above the zones, which only the root lake may do")
            return
        if removes_dir:
            self.problems.append(f"{who} removed the directory {target} in or above the zones, which this check refuses")
            return
        zk = self.ctx.kind(target)
        if zk is None:
            # A zone itself, or a file above one: no file there is the build's to remove.
            self.problems.append(f"{who} removed {target}, which holds the zones")
            return
        kind, final = zk
        # The root lake removes a stale output of an earlier build before it compiles the module
        # again (Lake 4.35 does, for a module whose trace changed); a removal writes no bytes, and
        # what is there at the end must still be a capped compile's, so it needs no claim. A file
        # another process claimed in this capture stays its own.
        if self.is_root_lake(image) and final not in self.claims:
            return
        reason = self.unauthorized(image, kind, final)
        if reason is not None:
            self.problems.append(f"{who} removed {target}, {reason}")
            return
        self.claim(where, pid, image, "removed", target, final)

    def describe(self, image: Image | None) -> str:
        if image is None or image.exec is None:
            return "before any exec"
        e = image.exec
        return f"{os.path.basename(e.path)} {' '.join(e.argv[1:])[:160]}"

    def write(self, where, pid, proc, target, how, flags="") -> Stream | None:
        """Checks that the process may write TARGET; returns the Stream a capped root compile's
        open of its own output starts."""
        if target is None:
            self.problems.append(f"{where}: process {pid} {how} a file whose path this check cannot follow")
            return None
        if re.fullmatch(r"/proc/[^/]+(/task/[^/]+)?/mem", target):
            self.problems.append(f"{where}: process {pid} {how} {target}, another process's memory")
            return None
        if self.in_out(target):
            self.problems.append(f"{where}: process {pid} {how} {target}, in the receipts' directory")
            return None
        zk = self.ctx.kind(target)
        if zk is None:
            return None
        kind, final = zk
        image = self.images.get(proc.tg)
        reason = self.unauthorized(image, kind, final)
        if reason is not None:
            self.problems.append(f"{where}: process {pid} ({self.describe(image)}) {how} {target}, {reason}")
            return None
        if not self.claim(where, pid, image, how, target, final):
            return None
        if how != "opened to write":
            return None
        if "O_CREAT" in flags:
            self.creator[target] = image
        # Every authorized writer writes through the Stream its open starts, so a write through any
        # other descriptor fails. An artifact's and an object's writes are credited (to the file
        # itself, or to its temporary file and then the file it is renamed to), and so are the
        # response files the root lake writes in bin and beside each shared library (each link's
        # arguments); a binary's and a shared library's bytes, which ld.lld writes through a
        # mapping, are bound by relinking it (--relink).
        stream = Stream(target, image, tainted="O_APPEND" in flags, holes=kind == "extobj" and "O_TRUNC" in flags)
        link_rsp = kind in ("lake", "deplake") and RSP.fullmatch(final) and (final.startswith(self.ctx.zones[2] + os.sep) or final.endswith(".so.rsp"))
        if kind in ("artifact", "departifact", "object", "library", "extobj") or link_rsp:
            self.streams[target] = stream
            if target == final:
                self.credits.setdefault(target, []).append(stream)
        if kind in ("object", "binary", "depshared", "library", "extobj") and target == final:
            self.placed[final] = image.exec
            if kind in ("binary", "depshared"):
                self.linkers[final] = image.parent.exec
        return stream

    def write_call(self, where, pid, proc, name, args, result):
        """A write-family call: data a capped root compile writes to its own output is recorded on
        its Stream; a write of a root artifact through any other descriptor fails."""
        if result.value is not None and result.value < 0:
            return
        fd = decode_fd(args[0])
        target = None if fd.path is None else os.path.normpath(fd.path)
        entry = proc.files.get(fd.num) if fd.num is not None else None
        stream = entry[0] if entry is not None else None
        if stream is None and not self.guarded(target):
            return
        image = self.images.get(proc.tg)
        if stream is None or stream.path != target or fd.deleted or stream.owner is not image:
            if stream is not None:
                stream.tainted = True
            if self.guarded(target):
                self.problems.append(
                    f"{where}: process {pid} ({self.describe(image)}) wrote {target} through a descriptor this check did not see it open as its own output"
                )
            return
        if name in ("write", "pwrite64"):
            pieces = [(data_token(args[1]), int(args[2]))]
        else:
            pieces = iov_array(args[1])
        if name in ("write", "writev"):
            off, advance = stream.pos, True
        else:
            off = int(args[3])
            advance = name == "pwritev2" and off == -1
            if advance:
                off = stream.pos
            if name == "pwritev2" and "RWF_APPEND" in " ".join(args[4:]):
                stream.tainted = True
        total = sum(n for _, n in pieces)
        if result.value is None or result.value != total or any(t is None or t[1] != n for t, n in pieces):
            # An unfinished or short write, or data strace cut: where its bytes went is unknown.
            stream.tainted = True
            return
        for (sha, n), _ in pieces:
            if n:
                stream.chunks.append((off, n, sha))
            off += n
        if advance:
            stream.pos = off

    def seek_call(self, pid, proc, args, result):
        """An lseek on a descriptor of a root compile's own output: the next write there starts at
        the offset the kernel returned. One whose result the trace does not show, or by a process
        other than the stream's, leaves the stream with no credit."""
        fd = decode_fd(args[0])
        entry = proc.files.get(fd.num) if fd.num is not None else None
        stream = entry[0] if entry is not None else None
        if stream is None:
            return
        image = self.images.get(proc.tg)
        target = None if fd.path is None else os.path.normpath(fd.path)
        if result.value is None or result.value < 0 or stream.path != target or fd.deleted or stream.owner is not image:
            stream.tainted = True
            return
        stream.pos = result.value

    def read_call(self, pid, proc, name, args, result):
        """A read (strace's raw form: the descriptor a bare number) on a descriptor of a stream: it
        moves the offset the next write starts at by what it read, as the assembler's reads of its
        own output do between seeks. One that failed (a negative result, or one the kernel
        restarts) moves nothing: the kernel moves a descriptor's offset only by what a read
        returned, so it leaves the credit as it was, which also covers a stale descriptor (one
        whose close the check does not trace) that another of the process's threads reads as the
        pipe the number now names. One whose result the trace does not show, a preadv2 (which may
        move it or not), or a read of an extern object by a process other than its writer leaves
        the stream with no credit. A read by another process through a descriptor of any
        other stream is not followed: the descriptor may be a stale one the check saw no close of,
        and a write it misplaced only fails the bytes' match."""
        if not re.fullmatch(r"\d+|0x[0-9a-f]+", args[0]):
            raise ValueError(f"descriptor {args[0][:40]!r}, not strace's raw form (-e raw=read,readv,preadv2)")
        entry = proc.files.get(int(args[0], 0))
        stream = entry[0] if entry is not None else None
        if stream is None:
            return
        image = self.images.get(proc.tg)
        if stream.owner is not image:
            if (self.ctx.kind(stream.path) or ("",))[0] == "extobj":
                stream.tainted = True
            return
        if result.value is not None and result.value < 0 or result.value is None and result.restarted:
            return
        if name == "preadv2" or result.value is None:
            stream.tainted = True
            return
        stream.pos += result.value

    def move(self, where, pid, proc, name, src, dst):
        verb = "renamed" if name.startswith("rename") else "linked"
        if src is None or dst is None:
            self.problems.append(f"{where}: process {pid} {verb} a file whose path this check cannot follow")
            return
        if self.in_out(dst) or self.in_out(src):
            self.problems.append(f"{where}: process {pid} {verb} {src} to {dst}, in the receipts' directory")
            return
        if self.guards_zone(src) or self.guards_zone(dst):
            self.problems.append(f"{where}: process {pid} {verb} {src} to {dst}, a directory that holds the root's outputs")
            return
        created = src in self.created
        creator = self.creator.pop(src, None) if verb == "renamed" else self.creator.get(src)
        if verb == "renamed":
            self.created.discard(src)
            (self.created.add if created else self.created.discard)(dst)
            if created:
                self.creator[dst] = creator
            else:
                self.creator.pop(dst, None)
        if not (self.in_zone(src) or self.in_zone(dst) or self.ctx.kind(src) is not None or self.ctx.kind(dst) is not None):
            return
        image = self.images.get(proc.tg)
        who = f"{where}: process {pid} ({self.describe(image)})"
        if verb == "linked":
            self.problems.append(f"{who} linked {src} to {dst} in the root's outputs, which this check refuses")
            return
        # In the zones a file is put in place only from its own temporary file, which the same
        # process made, by a process that may write that file and has not lost it to another.
        sk, dk = self.ctx.kind(src), self.ctx.kind(dst)
        if sk is None or dk is None or sk[0] != dk[0] or sk[1] != dst or src == dst or not created or creator is not image:
            self.problems.append(
                f"{who} renamed {src} to {dst}; in the zones a process may only put in place, from a temporary file"
                " it made itself, the file that temporary file is for"
            )
            return
        kind = dk[0]
        reason = self.unauthorized(image, kind, dst)
        if reason is not None:
            self.problems.append(f"{who} renamed {src} to {dst}, {reason}")
            return
        if not self.claim(where, pid, image, "renamed to", dst, dst):
            return
        if kind in ("artifact", "departifact", "object", "library", "extobj"):
            stream = self.streams.pop(src, None)
            if stream is not None and stream.owner is image:
                self.credits.setdefault(dst, []).append(stream)
        if kind in ("object", "binary", "depshared", "library", "extobj"):
            self.placed[dst] = image.exec
            if kind in ("binary", "depshared"):
                self.linkers[dst] = image.parent.exec

    def finish(self) -> Capture:
        for pid, buffered in self.buffered.items():
            self.problems.append(f"{self.path}:{buffered[0][0]}: process {pid} has records but no clone that started it")
        if self.root_exit != "exited with 0":
            self.problems.append(f"{self.path}: its first process did not exit 0, so the capture is incomplete")
        credits = {p: tuple(Credit(s.tainted, tuple(s.chunks), s.owner.exec, s.holes) for s in ss) for p, ss in self.credits.items()}
        return Capture(self.path, tuple(self.execs), tuple(self.problems), credits, dict(self.placed), dict(self.linkers))


def records(path: str, lines, problems: list[str]):
    """LINES of a capture as (line number, pid, joined record), skipping opens that cannot write."""
    pending: dict[int, tuple[str, str]] = {}
    skipped: set[int] = set()
    superseded: set[int] = set()
    busy: set[int] = set()
    for n, line in enumerate(lines, 1):
        line = line.rstrip("\n")
        if line == "":
            continue
        m = RECORD.match(line)
        if m is None:
            problems.append(f"{path}:{n}: a line with no pid: {line[:80]!r}")
            continue
        pid, text = int(m.group(1)), m.group(2)
        if pid in pending:
            if EXITED.fullmatch(text) is not None and pid not in busy and exclusive_create(pending[pid][1]):
                # A thread killed in an open that only creates (O_CREAT|O_EXCL): its thread group
                # exited (exit_group) while it was in the call, as ld.lld's idle workers are, and it
                # made no other call. It could not open a file that was there, and no call used
                # what it made: at most it left a new empty file, whose path the trace may not
                # show (strace could not read it).
                pending.pop(pid)
            elif RESUMED.match(text) is None:
                busy.add(pid)
        if (r := RESUMED.match(text)) is not None:
            if pid in pending and pending[pid][0] == r.group(1) and NO_RETURN.fullmatch(text, r.end()) and exclusive_create(pending[pid][1]):
                # strace saw the thread leave its exclusive create without a return (= ?, no
                # restart): the same killed call as one strace never resumes, so it stays pending
                # until the thread's exit, and any other call of the thread fails the capture.
                continue
            if pid in skipped:
                skipped.discard(pid)
                continue
            if pid in pending and pending[pid][0] == r.group(1):
                _, head = pending.pop(pid)
                busy.discard(pid)
                if pid in superseded and r.group(1) in ("execve", "execveat"):
                    # The leader's own exec, which a thread's exec replaced: its result means nothing.
                    superseded.discard(pid)
                    continue
                text = head + text[r.end():]
            elif pid in superseded and r.group(1) in ("execve", "execveat"):
                superseded.discard(pid)
                continue
            else:
                problems.append(f"{path}:{n}: process {pid}'s {r.group(1)} resumed, but it did not start")
                continue
        elif text.endswith(UNFINISHED):
            if readonly_open(text):
                skipped.add(pid)
            else:
                c = CALL.match(text)
                pending[pid] = (c.group(1) if c else "", text[: -len(UNFINISHED)])
            continue
        elif readonly_open(text):
            continue
        if (c := PID_CHANGED.search(text)) is not None:
            superseded.add(int(c.group(1)))
        yield n, pid, text
    for pid, (name, _) in pending.items():
        if name in ("execve", "execveat", "rename", "renameat", "renameat2", "link", "linkat", "open", "openat", "openat2", "creat"):
            problems.append(f"{path}: process {pid}'s {name} never finished")


def exclusive_create(head: str) -> bool:
    """Whether HEAD, an unfinished call without its pid, is an open (open, openat) whose flags have
    O_CREAT and O_EXCL: it can only make a new file, never open one that is there."""
    c = CALL.match(head)
    if c is None or c.group(1) not in ("open", "openat"):
        return False
    try:
        spans, end = split_args(head + ")", c.end())
    except ValueError:
        return False
    i = 1 if c.group(1) == "open" else 2
    if end is None or len(spans) <= i:
        return False
    flags = set(head[spans[i][0] : spans[i][1]].strip().split("|"))
    return {"O_CREAT", "O_EXCL"} <= flags


def decode_capture(path: str, lines, ctx: Context) -> Capture:
    """LINES, a capture read from PATH, checked against CTX."""
    t = Tracker(path, ctx)
    for n, pid, text in records(path, lines, t.problems):
        t.feed(n, pid, text)
    return t.finish()


def read_capture(path: str, ctx: Context) -> Capture:
    """The capture at PATH, gzip-compressed when it ends in `.gz`."""
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt", encoding="ascii") as f:
        return decode_capture(path, f, ctx)


def hex_text(s: str) -> str:
    return '"' + "".join(f"\\x{b:02x}" for b in s.encode("utf-8", "surrogateescape")) + '"'


def redact_env(arg: str) -> str:
    """An envp argument with every value dropped but those of KEPT_ENV."""
    inner = arg[1:-1]
    out = []
    if inner:
        spans, _ = split_args(inner + ")", 0)
        for a, b in spans:
            try:
                s = hex_string(inner[a:b])
            except ValueError:
                out.append(hex_text(REDACTED))
                continue
            name, eq, _ = s.partition("=")
            out.append(hex_text(s if eq and kept_env(name) else (name + "=" + REDACTED if eq else REDACTED)))
    return "[" + ", ".join(out) + "]"


def redact_line(line: str) -> str:
    """LINE (an exec record) with its environment redacted; an exec this cannot read loses all of it."""
    m = RECORD.match(line)
    text = m.group(2)
    c = CALL.match(text)
    if c is None or c.group(1) not in ("execve", "execveat"):
        return line
    index = 2 if c.group(1) == "execve" else 3
    try:
        spans, _ = split_args(text, c.end())
        a, b = spans[index]
        arg = text[a:b]
        tail = ""
        if (p := PID_CHANGED.search(arg)) is not None or arg.endswith(UNFINISHED):
            cut = p.start() if p is not None else len(arg) - len(UNFINISHED)
            arg, tail = arg[:cut], arg[cut:]
        if not (arg.startswith("[") and arg.endswith("]")):
            raise ValueError("no array")
        return f"{m.group(1)} {text[:a]}{redact_env(arg)}{tail}{text[b:]}"
    except (ValueError, IndexError):
        return f"{m.group(1)} {c.group(1)}(<an exec this check cannot read, redacted>)"


def hash_data(text: str) -> str:
    """TEXT (a write-family record) with each -xx string replaced by its sha256 and length
    (`@sha256:HEX:N`), and one strace truncated by `@trunc`."""
    out, i = [], 0
    while (a := text.find('"', i)) >= 0:
        b = text.find('"', a + 1)
        if b < 0:
            raise ValueError("an unterminated string")
        out.append(text[i:a])
        if text.startswith("...", b + 1):
            out.append(TRUNCATED)
            i = b + 4
        else:
            data = hex_bytes(text[a + 1 : b])
            out.append(f"@sha256:{hashlib.sha256(data).hexdigest()}:{len(data)}")
            i = b + 1
    out.append(text[i:])
    return "".join(out)


def redact(src: str, dst: str) -> None:
    """Copy the capture SRC (`-` for stdin) to DST (gzip-compressed when it ends in `.gz`) with
    environment values redacted, written data replaced by its digest, and opens that cannot write
    dropped: what the check reads stays."""
    fin = sys.stdin if src == "-" else (gzip.open(src, "rt", encoding="ascii") if src.endswith(".gz") else open(src, encoding="ascii"))
    fout = gzip.open(dst, "wt", encoding="ascii", compresslevel=6) if dst.endswith(".gz") else open(dst, "w", encoding="ascii")
    skipped: set[int] = set()
    with fout:
        for line in fin:
            m = RECORD.match(line)
            if m is not None:
                pid, text = int(m.group(1)), m.group(2).rstrip("\n")
                if RESUMED.match(text) is not None and pid in skipped:
                    skipped.discard(pid)
                    continue
                if text.endswith(UNFINISHED) and readonly_open(text):
                    skipped.add(pid)
                    continue
                if readonly_open(text):
                    continue
                if text.startswith(("execve(", "execveat(")):
                    line = redact_line(line.rstrip("\n")) + "\n"
                elif (c := CALL.match(text)) is not None and c.group(1) in WRITES:
                    try:
                        line = f"{m.group(1)} {hash_data(text)}\n"
                    except ValueError:
                        line = f"{m.group(1)} {c.group(1)}(<a write this check cannot read, redacted>)\n"
            fout.write(line)


def snapshot_entry(p: str) -> dict:
    try:
        st = os.lstat(p)
    except FileNotFoundError:
        return {"type": "missing"}
    kind = "link" if stat.S_ISLNK(st.st_mode) else "dir" if stat.S_ISDIR(st.st_mode) else "file" if stat.S_ISREG(st.st_mode) else "other"
    entry = {"type": kind, "size": st.st_size, "nlink": st.st_nlink, "ino": st.st_ino}
    if kind == "file":
        entry["sha256"] = file_sha256(p)
    return entry


def snapshot(root_dir: str) -> dict:
    """Every entry under the root's .lake/build/{lib/lean,ir,bin} (by its path there), every
    package object and library a root binary links (linked_deps) and every package's Lean artifact
    and shared library (dep_files, and the response file beside each shared library), these as
    dep:PATH, PATH from the root, and every entry of .lake/build/lib but lean (lib_files): type,
    size, links, inode, sha256."""
    root = os.path.realpath(root_dir)
    build = os.path.join(root, ".lake", "build")
    out = {}
    for sub in ("lib/lean", "ir", "bin"):
        for d, dirs, files in os.walk(os.path.join(build, sub)):
            for name in sorted(dirs + files):
                p = os.path.join(d, name)
                out[os.path.relpath(p, build)] = snapshot_entry(p)
    for p in lib_files(build):
        out[os.path.relpath(p, build)] = snapshot_entry(p)
    for p in linked_deps(root):
        out[snapshot_key(p, root)] = snapshot_entry(p)
    for p, kind in dep_files(tuple(os.path.realpath(d) for d in dep_builds(root))):
        if kind in ("departifact", "depshared"):
            out[snapshot_key(p, root)] = snapshot_entry(p)
        if kind == "depshared" and os.path.lexists(p + ".rsp"):
            out[snapshot_key(p + ".rsp", root)] = snapshot_entry(p + ".rsp")
    return out


def lib_files(build: str) -> list[str]:
    """Every entry of BUILD's lib but its lean directory (the root's shared library and Lake's files
    beside it), sorted."""
    lib = os.path.join(build, "lib")
    return [os.path.join(lib, name) for name in sorted(os.listdir(lib)) if name != "lean"] if os.path.isdir(lib) else []


def snapshot_key(p: str, root_dir: str) -> str:
    """The snapshot's key of P: its path in the root's build directory, or dep:PATH from the root (P
    a package input as a response file names it, dep_input, or a package's Lean artifact)."""
    root = os.path.realpath(root_dir)
    build = os.path.join(root, ".lake", "build")
    rp = real_path(p)
    return os.path.relpath(rp, build) if rp.startswith(build + os.sep) else "dep:" + os.path.relpath(os.path.normpath(p), root)


def snapshot_problems(taken: dict, bound: dict, root_dir: str) -> list[str]:
    """What is wrong with TAKEN, a snapshot taken after the check, against BOUND, the files whose
    bytes the check bound (None for a binary, which --relink binds): every bound file must be in it
    with the sha256 the check read, and every object, binary and response file in it must be one
    the check bound, so nothing changed or added between the check and the snapshot reaches it.
    Every package input and Lean artifact it records (dep:PATH) must be a regular file the check
    bound."""
    build = os.path.join(os.path.realpath(root_dir), ".lake", "build")
    out = []
    for p, sha in sorted(bound.items()):
        entry = taken.get(snapshot_key(p, root_dir))
        if entry is None or entry.get("type") != "file" or (sha is not None and entry.get("sha256") != sha):
            out.append(f"{p}: the snapshot has {entry}, not the bytes the check bound (sha256 {sha})")
    have = {snapshot_key(p, root_dir) for p in bound}
    for rel, entry in sorted(taken.items()):
        if rel.startswith("dep:"):
            if entry.get("type") != "file":
                out.append(f"{rel[4:]}: a package input or Lean artifact, but the snapshot has {entry}, not a regular file")
            elif rel not in have:
                out.append(f"{rel[4:]}: a package input or Lean artifact, in the snapshot but not a file the check bound")
            continue
        zk = zone_kind(os.path.join(build, rel), build)
        if entry.get("type") != "file" or zk is None or rel in have:
            continue
        if zk[0] in ("object", "binary") or (RSP.fullmatch(rel) and (rel.startswith("bin" + os.sep) or rel.endswith(".so.rsp"))):
            out.append(f".lake/build/{rel}: in the snapshot but not a file the check bound")
    return out


def ancestor_problems(path: str) -> list[str]:
    """What is wrong with the directories above PATH: each must be owned by root and writable by no
    one else, or sticky (as /tmp is, where no one else may rename or remove root's entries), so no
    other user can move PATH aside and put a substitute where it was."""
    out = []
    d = os.path.dirname(os.path.abspath(path))
    while True:
        try:
            st = os.lstat(d)
        except OSError as e:
            out.append(f"{d}: not there ({e})")
            break
        if not stat.S_ISDIR(st.st_mode) or st.st_uid != 0 or (st.st_mode & 0o022 and not st.st_mode & stat.S_ISVTX):
            out.append(f"{d}, above {path}: not a directory owned by root and writable by no one else (or sticky)")
        if d == os.path.dirname(d):
            break
        d = os.path.dirname(d)
    return out


def walk_all(root: str):
    """ROOT and every entry under it, in order, without following links."""
    yield root
    for d, dirs, names in os.walk(root):
        dirs.sort()
        for name in sorted(dirs + names):
            yield os.path.join(d, name)


def tree(root: str) -> tuple[list[str], list[str]]:
    """Every entry under ROOT, as a line: path, type, mode, owner, size and the sha256 of a file or
    the target of a link; and what is wrong with it as a sealed tree: ROOT and its ancestors must be
    root's and writable by no one else (ancestor_problems), every entry owned by root and writable
    by no one else, every link must resolve inside ROOT, and nothing else but files and directories."""
    root = os.path.realpath(root)
    problems = ancestor_problems(root)
    entries, files = [], []
    for p in walk_all(root):
        st = os.lstat(p)
        rel = os.path.relpath(p, root)
        kind = "l" if stat.S_ISLNK(st.st_mode) else "d" if stat.S_ISDIR(st.st_mode) else "f" if stat.S_ISREG(st.st_mode) else "?"
        extra = ""
        if kind == "l":
            extra = os.readlink(p)
            real = os.path.realpath(p)
            if real != root and not real.startswith(root + os.sep):
                problems.append(f"{p}: a link to {real}, outside {root}")
        elif kind == "?":
            problems.append(f"{p}: neither a file, a directory nor a link")
        elif st.st_uid != 0 or st.st_mode & 0o022:
            problems.append(f"{p}: not owned by root and writable by no one else")
        if kind == "f":
            files.append((len(entries), p))
        entries.append([rel, kind, f"{stat.S_IMODE(st.st_mode):04o}", str(st.st_uid), str(st.st_size if kind == "f" else 0), extra])
    with ThreadPoolExecutor(8) as pool:
        for (k, _), sha in zip(files, pool.map(file_sha256, [p for _, p in files])):
            entries[k][5] = sha
    return ["\t".join(e) for e in entries], problems


def toolchain_manifest(root: str) -> tuple[list[str], list[str]]:
    """Every entry under ROOT (a toolchain), sorted, as a line of its type (f, d, l or ?), x for a
    file anyone may execute (else -), its path from ROOT, and a file's sha256 or a link's target;
    what a copy keeps of a toolchain whatever its owner, modes or place. And what is wrong with ROOT
    as a toolchain: anything but files, directories and links, or a link resolving outside it."""
    root = os.path.realpath(root)
    lines, files, problems = [], [], []
    if not os.path.isdir(root):
        return [], [f"{root}: not a directory"]
    for p in list(walk_all(root))[1:]:
        st = os.lstat(p)
        kind = "l" if stat.S_ISLNK(st.st_mode) else "d" if stat.S_ISDIR(st.st_mode) else "f" if stat.S_ISREG(st.st_mode) else "?"
        extra = os.readlink(p) if kind == "l" else ""
        if kind == "?":
            problems.append(f"{p}: neither a file, a directory nor a link")
        elif kind == "l" and (real := os.path.realpath(p)) != root and not real.startswith(root + os.sep):
            problems.append(f"{p}: a link to {real}, outside {root}")
        if kind == "f":
            files.append((len(lines), p))
        lines.append([kind, "x" if kind == "f" and st.st_mode & 0o111 else "-", os.path.relpath(p, root), extra])
    with ThreadPoolExecutor(8) as pool:
        for (k, _), sha in zip(files, pool.map(file_sha256, [p for _, p in files])):
            lines[k][3] = sha
    return sorted("\t".join(e) for e in lines), problems


def manifest_digest(lines: list[str]) -> str:
    return hashlib.sha256("".join(line + "\n" for line in lines).encode()).hexdigest()


def toolchain_problems(pin: str, root: str) -> list[str]:
    """What is wrong with ROOT against PIN, a file whose first line is the sha256 of a toolchain's
    manifest (toolchain_manifest, one line per entry ending in a newline) and its number of
    entries: ROOT must be that toolchain, byte for byte, with nothing added, removed or moved."""
    try:
        with open(pin, encoding="utf-8") as f:
            want = f.readline().split()
    except OSError as e:
        return [f"{pin}: no toolchain pin ({e})"]
    if len(want) < 2 or not re.fullmatch(r"[0-9a-f]{64}", want[0]) or not want[1].isdigit():
        return [f"{pin}: not a toolchain pin (a sha256 and a number of entries)"]
    lines, problems = toolchain_manifest(root)
    if (manifest_digest(lines), len(lines)) != (want[0], int(want[1])):
        problems.append(f"{root}: {len(lines)} entries with the manifest sha256 {manifest_digest(lines)}, not the {want[1]} with {want[0]} that {pin} pins")
    return problems


OLEAN_PARTS = (".olean", ".olean.server", ".olean.private")
# A module name component, as the kernel replay passes it: a letter or '_' (never '-', so no
# component reads as an option of leanchecker's: --silent.olean is no module), then letters, digits,
# '_', "'", '!' and '?'. Every olean of the pinned toolchain and of round 21's build is one.
MODULE_COMPONENT = re.compile(r"[^\W\d][\w'!?]*")


def olean_module(p: str, lib: str) -> str | None:
    """The module whose olean part P (a .olean, .olean.server or .olean.private under LIB) is, or
    None when P is not that module's canonical path: every component of its path in LIB, the last
    without its part's suffix, must be an identifier (MODULE_COMPONENT): no '.', so Tiny.Sub.olean
    beside Tiny/Sub.olean is no second Tiny.Sub; no whitespace or quote, so the module name reads
    back as one argument; and no leading '-', so leanchecker never takes it for an option (it skips
    --silent and still exits 0)."""
    ext = next((e for e in OLEAN_PARTS[::-1] if p.endswith(e)), None)
    if ext is None:
        return None
    parts = os.path.relpath(p, lib)[: -len(ext)].split(os.sep)
    if not all(MODULE_COMPONENT.fullmatch(c) for c in parts):
        return None
    mod = ".".join(parts)
    return mod if os.path.join(lib, *mod.split(".")) + ext == p else None


def olean_modules(lib: str) -> tuple[dict[str, str], list[str]]:
    """The modules of LIB, a Lean library directory (lib/lean), each to its .olean; and what is wrong
    with it as a search-path entry: a symbolic link in it, anything but files and directories, or
    an olean part that is not at its module's canonical path (olean_module)."""
    mods, problems = {}, []
    for p in walk_all(lib):
        st = os.lstat(p)
        if stat.S_ISLNK(st.st_mode) or not (stat.S_ISDIR(st.st_mode) or stat.S_ISREG(st.st_mode)):
            problems.append(f"{p}: in a library the kernel replay reads, and not a file or a directory")
        elif p.endswith(OLEAN_PARTS):
            mod = olean_module(p, lib)
            if mod is None:
                problems.append(f"{p}: an olean part not at its module's canonical path (a component that is no identifier: empty, with a '.', a space or a guillemet, or a leading digit or '-')")
            elif not stat.S_ISREG(st.st_mode):
                problems.append(f"{p}: an olean part that is not a regular file")
            elif p.endswith(".olean"):
                mods[mod] = p
    return mods, problems


def replay_plan(pin: str, tc: str, ws: str | None, then: dict | None, root: str | None) -> tuple[list[str], list[str], list[str]]:
    """The search path and modules of the kernel replay, and what is wrong with them. TC must be the
    toolchain PIN pins (toolchain_problems). With WS (a sealed workspace) and THEN (its snapshot),
    the path is WS's lib/lean, then each package's (dep_builds) and the toolchain's, and every
    .olean, .olean.server and .olean.private in the workspace's and packages' must be the file the
    snapshot records (its sha256), owned by root and writable by no one else, below directories no
    one else may change (ancestor_problems); with ROOT, the path is ROOT and the toolchain's. No
    entry may hold a link, a ':' (which LEAN_PATH splits on) or a module another entry has: Lean
    reads the first entry with a module, so one package's file cannot stand in for another's. The
    modules are the first entry's."""
    problems = toolchain_problems(pin, tc)
    tc_lib = os.path.join(os.path.realpath(tc), "lib", "lean")
    if ws is not None:
        ws = os.path.realpath(ws)
        build = os.path.join(ws, ".lake", "build")
        try:
            deps = dep_builds(ws)
        except (OSError, ValueError) as e:
            return [], [], [*problems, str(e)]
        libs = [os.path.join(build, "lib", "lean")] + [os.path.join(d, "lib", "lean") for d in deps if os.path.isdir(os.path.join(d, "lib", "lean"))]
    else:
        libs = [os.path.realpath(root)]
    seen: dict[str, str] = {}
    modules: list[str] = []
    for k, lib in enumerate([*libs, tc_lib]):
        if ":" in lib or os.path.realpath(lib) != os.path.normpath(lib):
            problems.append(f"{lib}: a search-path entry with a ':' or a link on its path")
        mods, ps = olean_modules(lib)
        problems += ps
        for m, p in sorted(mods.items()):
            if m in seen:
                problems.append(f"module {m}: in both {seen[m]} and {p}")
            else:
                seen[m] = p
        if k == 0:
            modules = sorted(mods)
        if ws is None or lib == tc_lib:
            continue
        for p in walk_all(lib):
            if not p.endswith((".olean", ".olean.server", ".olean.private")) or os.path.islink(p):
                continue
            key = snapshot_key(p, ws)
            entry = then.get(key) or {}
            st = os.lstat(p)
            if entry.get("type") != "file" or entry.get("sha256") != file_sha256(p):
                problems.append(f"{p}: not the file the snapshot records ({key}: {entry or 'none'})")
            if st.st_uid != 0 or st.st_mode & 0o022:
                problems.append(f"{p}: not owned by root and writable by no one else")
            problems += ancestor_problems(p)
    if ws is not None:
        here = {snapshot_key(p, ws) for lib in libs for p in walk_all(lib)}
        for key, entry in sorted(then.items()):
            if key.endswith((".olean", ".olean.server", ".olean.private")) and (key.startswith("lib/lean/") or key.startswith("dep:")) and key not in here:
                problems.append(f"{key}: in the snapshot but in no library the kernel replay reads")
        # Every root olean part the snapshot records is one replayed module's, and the modules are
        # exactly the snapshot's root .olean files: one module per root .olean, no more, no fewer.
        root_lib = libs[0]
        replayed = set(modules)
        roots = 0
        for key in sorted(then):
            if not (key.startswith("lib/lean/") and key.endswith(OLEAN_PARTS)):
                continue
            mod = olean_module(os.path.join(build, key), root_lib)
            if mod is None:
                problems.append(f"{key}: a root olean part in the snapshot not at its module's canonical path")
            elif mod not in replayed:
                problems.append(f"{key}: a root olean part in the snapshot whose module {mod} the replay does not check")
            elif key.endswith(".olean"):
                roots += 1
        if roots != len(modules):
            problems.append(f"the replay checks {len(modules)} root modules, but the snapshot records {roots} root .olean files")
    if not modules:
        problems.append(f"{libs[0]}: no module to replay")
    return [*libs, tc_lib], modules, sorted(set(problems), key=problems.index)


BWRAP = "/usr/bin/bwrap"
# The host files the sealed toolchain's clang and ld.lld load before they read anything of the seal:
# the loader, its cache and the C libraries they need (ldd: libc, libm, libpthread, librt, libdl;
# the rest are the toolchain's lib), at the paths the loader and its cache name.
HOST_LIBS = ("/lib64/ld-linux-x86-64.so.2", "/etc/ld.so.cache") + tuple(
    os.path.join(d, n)
    for d in ("/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu")
    for n in ("libc.so.6", "libm.so.6", "libpthread.so.0", "librt.so.1", "libdl.so.2")
)


def sandboxed(argv: list[str], tmp: str, roots: tuple[str, ...], path: str) -> list[str] | None:
    """ARGV run in TMP under bwrap with no file but ROOTS (each at its path and its real path), the
    host's HOST_LIBS, /dev, a new /proc and TMP (writable) visible, every namespace new (no network),
    and an environment of PATH and TMPDIR only; None without bwrap. What ARGV may read is the
    filesystem's boundary, not what it says it read: a linker script's INCLUDE, which ld.lld's
    --trace does not report, finds nothing outside them."""
    if not os.access(BWRAP, os.X_OK):
        return None
    cmd = [BWRAP, "--unshare-all", "--die-with-parent", "--new-session", "--clearenv", "--setenv", "PATH", path, "--setenv", "TMPDIR", tmp]
    seen = set()
    for p in (*roots, *HOST_LIBS):
        if not os.path.lexists(p):
            continue
        for q in (p, os.path.realpath(p)):
            if q not in seen:
                seen.add(q)
                cmd += ["--ro-bind", os.path.realpath(p), q]
    cmd += ["--dev", "/dev", "--proc", "/proc"]
    for q in dict.fromkeys((tmp, os.path.realpath(tmp))):
        cmd += ["--bind", os.path.realpath(tmp), q]
    return cmd + ["--chdir", tmp, "--", *argv]


def relink_problems(then: dict, ws: str, orig_root: str, orig_tc: str, tc: str) -> tuple[int, list[str]]:
    """Links each binary and shared library of THEN (a snapshot) again from the sealed workspace WS
    and the sealed toolchain TC, as Lake linked it: `TC/bin/clang -o OUT @RSP` for a root binary
    (bin/X, RSP the sealed bin/X.rsp) and `TC/bin/clang -shared -o OUT @RSP` for the root's shared
    library (lib/X.so) and each package's (dep:PATH/X.so), RSP the sealed X.so.rsp beside it, which
    must be the snapshot's. RSP's paths in ORIG_ROOT's build directory and ORIG_TOOLCHAIN (the paths
    the build ran with) are rewritten to WS's and TC; every argument with a path must name one of
    those two, in normal form (no '.', '..' or doubled '/') and, rewritten, still WS or TC or
    inside one by its real path, but `-Wl,-rpath,DIR` with DIR in ORIG_TOOLCHAIN, which is kept as it is (it
    is the library's run path, so the bytes have it), and no argument may name a response file.
    Each link also runs with -Wl,--trace, which does not change its bytes: every input ld.lld
    reports (an object, an archive's member, a shared library or a linker script, found by any
    -l, default search path or sysroot) must be an absolute path whose real path is inside WS or
    TC, so nothing outside the seal reaches the bytes. Each link
    runs under bwrap (sandboxed) with an environment of PATH (TC/bin) and TMPDIR only, in a new empty
    directory, with nothing of the filesystem visible but WS, TC (and the real path of each link at
    TC's top, which the sealed tree's check keeps inside the seal), the host's loader and C libraries
    and that directory: an input --trace misses (an INCLUDE in a linker script) cannot be read from
    outside the seal either. Without bwrap nothing is relinked. A package object or
    library (dep_input, against WS's lake-manifest.json) under ORIG_ROOT is rewritten to WS's copy,
    which must be the snapshot's (dep:PATH) byte for byte. The new file must have the bytes the
    snapshot and the sealed copy have. Returns the files relinked and the problems."""
    build = os.path.join(ws, ".lake", "build")
    deps = dep_builds(ws)
    old_ir = os.path.join(orig_root, ".lake", "build", "ir") + os.sep
    new_ir = os.path.join(build, "ir") + os.sep
    seal = tuple(os.path.realpath(d) + os.sep for d in (ws, tc))
    visible = (ws, tc) + tuple(sorted(os.path.realpath(e.path) for e in os.scandir(tc) if e.is_symlink())) if os.path.isdir(tc) else (ws, tc)

    def sealed_path(p):
        r = os.path.realpath(p)
        return os.path.isabs(p) and os.path.normpath(p) == p and (r.startswith(seal) or r + os.sep in seal)

    rpath = "-Wl,-rpath,"
    shas = {}

    def sha(p):
        if p not in shas:
            shas[p] = file_sha256(p)
        return shas[p]

    jobs = []
    for rel, entry in sorted(then.items()):
        if entry.get("type") != "file":
            continue
        if rel.startswith("bin" + os.sep):
            target = os.path.join(build, rel)
            zk = zone_kind(target, build)
            if zk is None or zk[0] != "binary":
                continue
            jobs.append((rel, target, False))
        elif rel.startswith("lib" + os.sep) and os.sep not in rel[4:] and rel.endswith(".so"):
            target = os.path.join(build, rel)
            if zone_kind(target, build) != ("binary", target):
                continue
            jobs.append((rel, target, True))
        elif rel.startswith("dep:") and rel.endswith(".so"):
            target = os.path.join(ws, rel[4:])
            if dep_artifact(target, deps) != ("depshared", target):
                jobs.append((rel, None, f"{rel}: no package's shared library"))
                continue
            jobs.append((rel, target, True))
    n, out = 0, []
    if jobs and not os.access(BWRAP, os.X_OK):
        return 0, [f"{BWRAP}: no bwrap to link again in, with nothing outside the seal visible"]
    for rel, target, shared in jobs:
        if target is None:
            out.append(shared)
            continue
        rsp = target + ".rsp"
        if then.get(rel + ".rsp", {}).get("sha256") is None or os.path.islink(rsp) or not os.path.isfile(rsp) or sha(rsp) != then[rel + ".rsp"]["sha256"]:
            out.append(f"{rel}: its response file is not the snapshot's")
            continue
        with open(rsp, encoding="utf-8") as f:
            lines = f.read().splitlines()
        args, bad = [], False
        for line in lines:
            m = RSP_LINE.fullmatch(line)
            if m is None:
                out.append(f"{rel}.rsp: a line this check cannot read: {line[:80]!r}")
                bad = True
                break
            a = re.sub(r"\\(.)", r"\1", m.group(1))
            problem = None
            if a.startswith("@") or "@" in a.partition(",")[2]:
                problem = f"{rel}.rsp: {a} names a response file"
            elif a.startswith(rpath) and "," not in a[len(rpath):] and (a[len(rpath):] == orig_tc or a[len(rpath):].startswith(orig_tc + os.sep)) and os.path.normpath(a[len(rpath):]) == a[len(rpath):]:
                pass
            elif a.startswith(old_ir):
                a = new_ir + a[len(old_ir):]
                if not OBJECT.fullmatch(a) or os.path.normpath(a) != a or not os.path.isfile(a) or not sealed_path(a):
                    problem = f"{rel}.rsp: {a} is no sealed object"
            elif a == orig_tc or a.startswith(orig_tc + os.sep):
                a = tc + a[len(orig_tc):]
                if not sealed_path(a):
                    problem = f"{rel}.rsp: {a} is not in normal form inside the sealed toolchain"
            elif a.startswith(orig_root + os.sep) and "dep:" + a[len(orig_root) + 1 :] in then:
                key = "dep:" + a[len(orig_root) + 1 :]
                a = os.path.join(ws, key[4:])
                if not sealed_path(a):
                    problem = f"{rel}.rsp: {a} is not in normal form inside the sealed workspace"
                elif dep_input(a, deps) is None:
                    problem = f"{rel}.rsp: {a} is no package object or library"
                elif then[key].get("type") != "file" or not os.path.isfile(a) or os.path.islink(a) or sha(a) != then[key].get("sha256"):
                    problem = f"{rel}.rsp: {a} is not the snapshot's {key}"
            elif "/" in a:
                problem = f"{rel}.rsp: {a} names a path in neither the build's ir nor the toolchain"
            if problem is not None:
                out.append(problem)
                bad = True
            args.append(a)
        if bad:
            continue
        with tempfile.TemporaryDirectory(prefix="relink.") as tmp:
            os.chmod(tmp, 0o700)
            new_rsp, new_bin = os.path.join(tmp, "link.rsp"), os.path.join(tmp, "out")
            with open(new_rsp, "w", encoding="utf-8") as f:
                f.write("".join('"' + a.replace("\\", "\\\\").replace('"', '\\"') + '"\n' for a in args))
            link = [os.path.join(tc, "bin", "clang")] + (["-shared"] if shared else []) + ["-o", new_bin, "@" + new_rsp, "-Wl,--trace"]
            r = subprocess.run(
                sandboxed(link, tmp, visible, os.path.join(tc, "bin")),
                cwd=tmp, env={"PATH": os.path.join(tc, "bin")}, capture_output=True, text=True,
            )
            if r.returncode != 0:
                out.append(f"{rel}: linking it again failed ({r.returncode}): {(r.stderr or r.stdout)[-400:]}")
                continue
            inputs = [re.sub(r"\([^()/]*\)$", "", line) for line in r.stdout.splitlines() if line]
            outside = [p for p in inputs if not sealed_path(p)]
            if not inputs or outside:
                out.append(f"{rel}: linking it again read {outside[0] if outside else 'no input'}, " + ("not a path in normal form inside the seal" if outside else "by ld.lld's --trace"))
                continue
            got = file_sha256(new_bin)
        sealed = file_sha256(target) if os.path.isfile(target) and not os.path.islink(target) else None
        if not (got == then[rel].get("sha256") == sealed):
            out.append(f"{rel}: linked again from its sealed objects it is {got}, but the snapshot has {then[rel].get('sha256')} and the sealed copy {sealed}")
            continue
        n += 1
    return n, out


def sealed_problems(then: dict, sealed: str) -> list[str]:
    """What is wrong with SEALED, a copy of a build's lib/lean, ir, bin and the other entries of its
    lib (lib_files), against THEN, the build's snapshot: each entry must have the snapshot's type
    (and a file its size and sha256), and SEALED,
    every directory in it and every entry must be owned by root and writable by no one else, so no
    process of the build's user can change what the consumers read through it."""
    out = ancestor_problems(sealed)
    now = {}
    for d in [sealed] + [os.path.join(sealed, s) for s in ("lib", "lib/lean", "ir", "bin")]:
        try:
            st = os.lstat(d)
        except OSError as e:
            out.append(f"{d}: not there ({e})")
            continue
        if not stat.S_ISDIR(st.st_mode) or st.st_uid != 0 or st.st_mode & 0o022:
            out.append(f"{d}: not a directory owned by root and writable by no one else")
    entries = []
    for sub in ("lib/lean", "ir", "bin"):
        for d, dirs, files in os.walk(os.path.join(sealed, sub)):
            entries += [os.path.join(d, name) for name in sorted(dirs + files)]
    for p in entries + lib_files(sealed):
        st = os.lstat(p)
        rel = os.path.relpath(p, sealed)
        if stat.S_ISDIR(st.st_mode):
            now[rel] = {"type": "dir"}
        elif stat.S_ISREG(st.st_mode):
            now[rel] = {"type": "file", "size": st.st_size, "sha256": file_sha256(p)}
        else:
            out.append(f"{p}: neither a file nor a directory")
            continue
        if st.st_uid != 0 or st.st_mode & 0o022:
            out.append(f"{p}: not owned by root and writable by no one else")
    # Package inputs (dep:PATH) are outside the build directory; --relink checks the sealed copy's.
    want = {k: {f: v[f] for f in ("type", "size", "sha256") if f in v and (v["type"] == "file" or f == "type")} for k, v in then.items() if not k.startswith("dep:")}
    for k in sorted(want.keys() | now.keys()):
        if want.get(k) != now.get(k):
            out.append(f"{k}: the sealed copy has {now.get(k)}, the snapshot {want.get(k)}")
    return out


def olean_problems(oleans) -> list[str]:
    """What is wrong with the credited oleans as files: each must be a regular file with one link
    and no symbolic link on its path."""
    out = []
    for o in sorted(oleans):
        try:
            st = os.lstat(o)
        except OSError as e:
            out.append(f"{o}: credited but not there ({e})")
            continue
        if not stat.S_ISREG(st.st_mode) or st.st_nlink != 1 or os.path.realpath(o) != os.path.normpath(o):
            out.append(f"{o}: credited but not a regular file with one link and no symbolic link on its path")
    return out


def setup_problems(setup: str) -> list[str]:
    """What is wrong with a compile's `--setup` file: unreadable, or options that name the memory
    limit (Lake writes the module's leanOptions there)."""
    try:
        with open(setup, encoding="utf-8") as f:
            doc = json.load(f)
    except (OSError, ValueError) as e:
        return [f"its --setup file {setup} cannot be read ({e})"]
    names: list[str] = []

    def walk(x):
        if isinstance(x, dict):
            for k, v in x.items():
                names.append(k)
                walk(v)
        elif isinstance(x, list):
            for v in x:
                if isinstance(v, str):
                    names.append(v.partition("=")[0])
                walk(v)

    walk(doc.get("options") if isinstance(doc, dict) else doc)
    out = []
    for name in names:
        bare = re.sub(r"[«»\s]", "", name).removeprefix("-D")
        while bare.startswith("weak."):
            bare = bare.removeprefix("weak.")
        if bare in (MAX_MEMORY, "maxMemory"):
            out.append(f"its --setup file {setup} sets {name}")
    return out


def captured_compiles(capture: Capture, cap: str, root_dir: str) -> tuple[list[LeanCompile], list[str], list[LeanRun]]:
    """The root compiles of CAPTURE, read from each exec's exact argv and environment, the problems
    with any of them or with the capture, and its `lean --run` processes, each of which must run
    under the cap too."""
    problems = list(capture.problems)
    if not capture.execs:
        problems.append(f"{capture.path}: no exec was captured")
    elif os.path.basename(capture.execs[0].path) != "lake" or f"-KleanMemory={cap}" not in capture.execs[0].argv:
        problems.append(f"{capture.path}: does not start with lake under -KleanMemory={cap}")
    if capture.execs:
        names = sorted({v.partition("=")[0] for v in capture.execs[0].envp} - ROOT_ENV)
        if names:
            problems.append(f"{capture.path}: its root lake ran with {', '.join(names)} in its environment, which receipt.sh's env -i does not pass")
    out, runs = [], []
    for e in capture.execs:
        env = tuple((name, value) for name, _, value in (v.partition("=") for v in e.envp))
        lean_like = e.identical or os.path.basename(e.path) == "lean"
        if lean_like and (r := decode_run(e.argv[1:], env)) is not None:
            what = f"{capture.path}: process {e.pid} ran {r.source or 'nothing'} with `lean --run`"
            runs.append(r)
            problems += [f"{what} with arguments Lean refuses or this check cannot read: {a}" for a in r.arg_problems]
            if (p := cap_problem(r.caps, cap, r.shown)) is not None:
                problems.append(f"{what} with {p}")
            continue
        c = decode_compile(Command(cwd=".", env=env, program=lean_program(e), args=e.argv[1:]), root_dir)
        if c is None:
            continue
        what = f"{capture.path}: process {e.pid} compiled {c.source}"
        parsed = parse_lean_args(e.argv[1:])
        outs = [v for opt, v, _ in parsed.options if opt == "o" and v is not None]
        if outs and not os.path.isabs(outs[-1]):
            problems.append(f"{what} to a relative -o {outs[-1]}, which may be the root's")
            continue
        if not c.root:
            continue
        out.append(replace(c, exec=e))
        problems += [f"{what} with arguments Lean refuses or this check cannot read: {a}" for a in c.arg_problems]
        if (p := cap_problem(c.caps, cap, c.shown)) is not None:
            problems.append(f"{what} with {p}")
        for opt, v, _ in parsed.options:
            if opt == "u" and v is not None:
                problems += [f"{what}: {x}" for x in setup_problems(v)]
    return out, problems, runs


def credited_oleans(roots: list[LeanCompile], recorded: list[RecordedTrace]) -> set[str]:
    """The oleans the log's root compiles and the root modules' traces credit."""
    oleans = {c.output for c in roots if c.output is not None and c.output.endswith(".olean")}
    return oleans | {t.path.removesuffix(".trace") + ".olean" for t in recorded}


def check_captured(
    roots: list[LeanCompile],
    recorded: list[RecordedTrace],
    captures: list[Capture],
    cap: str,
    root_dir: str,
    runs: list[LeanRun] | None = None,
    bound: dict | None = None,
):
    """The captured root compiles of CAPTURES (the first this build's, the rest a receipt's earlier
    builds, in any order), and the problems: with any of them or their captures (a root artifact
    something other than a capped root compile of the toolchain's lean wrote, renamed or linked;
    a Lean mode this check does not read); a root compile of ROOTS that ran with no captured
    compile of this build with the same command text; a root module of the log or its traces whose
    olean no captured root compile wrote, or no capped root compile put in place. No capture is a
    problem: the log alone cannot say. The captures' `lean --run` processes, checked with the
    compiles, go in RUNS; none writes an olean. Each object in ir must be, byte for byte, what a
    clang the root lake ran with -o it wrote, each response file in bin what the root lake wrote,
    and each binary linked by such a clang run as `clang -o BIN @BIN.rsp`; BOUND gets the sha256 of
    every file whose bytes the check bound (credited oleans, objects, response files), by path."""
    if not captures:
        return [], ["no --execve capture: the log's and traces' arguments are display text, not the arguments Lean ran with"]
    problems, compiles, this, credits = [], [], set(), {}
    logged = {tuple(c.text.split()) for c in roots if c.ran}
    placed: dict[str, set[Exec]] = {}
    linkers: dict[str, set[Exec]] = {}
    for k, capture in enumerate(captures):
        cs, ps, rs = captured_compiles(capture, cap, root_dir)
        compiles += cs
        problems += ps
        seen: dict[str, LeanCompile] = {}
        for c in cs:
            if c.output is not None and seen.setdefault(c.output, c) is not c:
                problems.append(f"{capture.path}: {c.output} is the output of two compiles, processes {seen[c.output].exec.pid} and {c.exec.pid}")
        # The last credit of each output in a capture is what it left there.
        for p, cr in capture.credits.items():
            if cr:
                credits.setdefault(p, []).append(cr[-1])
        # Every capture's: a later one does not hide what an earlier one put in place.
        for p, e in capture.placed.items():
            placed.setdefault(p, set()).add(e)
        for p, e in capture.linkers.items():
            linkers.setdefault(p, set()).add(e)
        if runs is not None:
            runs += rs
        if k == 0:
            this = {tuple(c.text.split()) for c in cs}
            for c in cs:
                if tuple(c.text.split()) not in logged:
                    problems.append(f"{capture.path}: process {c.exec.pid} compiled {c.source}, a compile the log does not show")
    for c in roots:
        if c.ran and tuple(c.text.split()) not in this:
            problems.append(f"{c.source}: compiled with no captured execve of the same command in {captures[0].path}")
    by_output: dict[str, list[LeanCompile]] = {}
    for c in compiles:
        if c.output is not None:
            by_output.setdefault(c.output, []).append(c)
    root_real = os.path.realpath(root_dir)
    lib = os.path.join(root_real, ".lake", "build", "lib", "lean") + os.sep
    for o in sorted(credited_oleans(roots, recorded)):
        if o not in by_output:
            problems.append(f"{o}: no captured compile wrote it, so the arguments it was built with are unknown")
            continue
        module = os.path.realpath(o).removeprefix(lib).removesuffix(".olean")
        for c in by_output[o]:
            src = os.path.realpath(c.source) if os.path.isabs(c.source) else None
            if (
                src is None
                or not src.startswith(root_real + os.sep)
                or src.startswith(os.path.join(root_real, ".lake") + os.sep)
                or not src.endswith(os.sep + module + ".lean")
            ):
                problems.append(f"{o}: process {c.exec.pid} compiled {c.source} to it, not the root's source of {module.replace(os.sep, '.')}")
        owners = {c.exec for c in by_output[o]}
        for p in (o, o + ".server", o + ".private"):
            if p == o or os.path.lexists(p):
                sha, ps = credited(p, [cr for cr in credits.get(real_path(p), []) if cr.owner in owners])
                problems += ps
                if sha is not None and bound is not None:
                    bound[p] = sha
    build = os.path.join(root_real, ".lake", "build")
    for sub in ("ir", "bin", "lib"):
        for d, dirs, files in os.walk(os.path.join(build, sub)):
            if sub == "lib":
                # Only lib's own files: the root's shared library and Lake's files beside it.
                dirs.clear()
            for name in sorted(files):
                p = os.path.join(d, name)
                zk = zone_kind(p, build)
                if zk is None:
                    continue
                kind, rp = zk[0], real_path(p)
                if kind in ("object", "binary") and rp not in placed:
                    problems.append(f"{p}: no captured clang or ld.lld the root lake ran put it in place")
                    continue
                if kind == "binary":
                    if bound is not None:
                        bound[p] = None
                    # Lake links each binary as `clang -o BIN @BIN.rsp` and a shared library as
                    # `clang -shared -o LIB @LIB.rsp`; --relink links it again from the sealed
                    # objects and response file and requires the same bytes.
                    problems += link_problems(p, rp, sub == "lib", linkers)
                    continue
                if kind == "object" or (kind == "lake" and RSP.fullmatch(p) and (sub == "bin" or p.endswith(".so.rsp"))):
                    writer = "clang the root lake ran with -o it" if kind == "object" else "root lake"
                    sha, ps = credited(p, credits.get(rp, []), writer)
                    problems += ps
                    if sha is not None and bound is not None:
                        bound[p] = sha
    # Each package object a root binary links: what a clang the root lake ran with -o it wrote; each
    # package library, what llvm-ar so run wrote, each member an object of its package put in place.
    deps = dep_builds(root_real)
    real_deps = tuple(os.path.realpath(d) for d in deps)
    for p in linked_deps(root_real):
        if dep_input(p, deps) == "library":
            problems += library_problems(p, real_deps, placed, credits, bound)
            continue
        rp = real_path(p)
        if rp not in placed:
            problems.append(f"{p}: a package object a root binary links, but no captured clang the root lake ran put it in place")
            continue
        sha, ps = credited(p, credits.get(rp, []), "clang the root lake ran with -o it")
        problems += ps
        if sha is not None and bound is not None:
            bound[p] = sha
    # Each package's Lean artifact: byte for byte what the toolchain's lean wrote, run by the root
    # lake to compile that package's module from its source (none from a cache or another process);
    # a package's shared library, what the toolchain's ld.lld, run by a clang the root lake ran as
    # `clang -shared -o LIB @LIB.rsp`, put in place (ld.lld writes it through mmap, so --relink
    # binds its bytes), its response file what the root lake wrote.
    for p, kind in dep_files(real_deps):
        if kind == "depshared":
            rp = real_path(p)
            if rp not in placed:
                problems.append(f"{p}: a package's shared library no captured ld.lld the root lake's clang ran put in place")
                continue
            if bound is not None:
                bound[p] = None
            problems += link_problems(p, rp, True, linkers)
            if os.path.isfile(p + ".rsp"):
                sha, ps = credited(p + ".rsp", credits.get(real_path(p + ".rsp"), []), "root lake")
                problems += ps
                if sha is not None and bound is not None:
                    bound[p + ".rsp"] = sha
            continue
        if os.path.islink(p) or not os.path.isfile(p):
            problems.append(f"{p}: a package's Lean artifact that is not a regular file")
            continue
        sha, ps = credited(p, credits.get(real_path(p), []), "toolchain lean the root lake ran to compile that package's module")
        problems += ps
        if sha is not None and bound is not None:
            bound[p] = sha
    return compiles, problems


def link_problems(p: str, rp: str, shared: bool, linkers: dict) -> list[str]:
    """What is wrong with how the build linked P (real path RP), a binary or (SHARED) a shared
    library: every clang that linked it must have run as `clang -o RP @RP.rsp`, with -shared first
    for a shared library, and the response file --relink links it again from must be there."""
    want = ("-shared",) * shared + ("-o", rp, "@" + rp + ".rsp")
    out = []
    for e in sorted(linkers.get(rp, ()), key=lambda e: e.pid):
        if tuple(e.argv[1:]) != want:
            out.append(f"{p}: process {e.pid} linked it as {' '.join(e.argv)[:200]}, not as clang {' '.join(want)}")
    if not os.path.isfile(p + ".rsp"):
        out.append(f"{p}: no response file {p}.rsp to relink it from")
    return out


def dep_files(deps: tuple[str, ...]) -> list[tuple[str, str]]:
    """Each file of the package build directories DEPS (real paths) that dep_artifact finds a Lean
    artifact or shared library itself (not a temporary file of one), with its kind, in order."""
    out = []
    for d in deps:
        for sub in ("lib", "ir"):
            for top, dirs, files in os.walk(os.path.join(d, sub)):
                dirs.sort()
                for name in sorted(files):
                    p = os.path.join(top, name)
                    if dep_object(p, (d,)) or dep_extern(p, (d,)):
                        continue
                    k = dep_artifact(p, (d,))
                    if k is not None and k[0] in ("departifact", "depshared") and k[1] == p:
                        out.append((p, k[0]))
    return out


def library_problems(p: str, deps: tuple[str, ...], placed: dict, credits: dict, bound: dict | None) -> list[str]:
    """What is wrong with P, a package's static library a root binary links: it must be what the
    toolchain's llvm-ar the root lake ran with it as its archive wrote and put in place (PLACED,
    CREDITS), and each member, byte for byte, a file of the same package's build directory (DEPS,
    real paths) with the member's name that a capture put in place: an object in ir or an extern
    object (dep_extern). BOUND gets its sha256."""
    rp = real_path(p)
    writer = "toolchain's llvm-ar the root lake ran with it as its archive"
    if rp not in placed:
        return [f"{p}: a package library a root binary links, but no captured {writer} put it in place"]
    sha, ps = credited(p, credits.get(rp, []), writer)
    if sha is None:
        return ps
    with open(p, "rb") as f:
        data = f.read()
    if hashlib.sha256(data).hexdigest() != sha:
        return [f"{p}: changed while the check read it"]
    members = ar_members(data)
    if members is None:
        return [f"{p}: not an ar archive this check reads"]
    build = next((d for d in deps if rp.startswith(d + os.sep)), None)
    if build is None:
        return [f"{p}: not in a package's build directory"]
    by_name: dict[str, list[str]] = {}
    for q in placed:
        if dep_object(q, (build,)) is not None or (dep_extern(q, (build,)) or ("",))[0] == "extobj":
            by_name.setdefault(os.path.basename(q), []).append(q)
    # A member is bound to what its writer wrote (its credits), not to the file on disk now: a
    # process could put other bytes there between the assembler's writes and llvm-ar's read, and
    # back after.
    out = []
    for name, body in members:
        ok = any(
            not c.tainted and writes_match(body, c.chunks, c.holes)
            for q in sorted(by_name.get(name, ()))
            for c in credits.get(q, ())
        )
        if not ok:
            out.append(f"{p}: its member {name} is not, byte for byte, what a captured writer of an object of its package with that name wrote")
    if not out and bound is not None:
        bound[p] = sha
    return out


def credit_problems(path: str, credits: list[Credit], writer: str = "capped root compile of the toolchain's lean") -> list[str]:
    """What is wrong with the root file at PATH against what its writers wrote to it (CREDITS): one
    of them, with every write's target known, must have written exactly its bytes (credited)."""
    return credited(path, credits, writer)[1]


def credited(path: str, credits: list[Credit], writer: str = "capped root compile of the toolchain's lean") -> tuple[str | None, list[str]]:
    """The sha256 of the bytes at PATH when one of CREDITS wrote exactly them, read once, so the
    digest is of the bytes the check bound; else None and what is wrong. Each byte must be the one
    the last write over it put there, the writes must cover the file with no gap or byte past its
    end, and a write some later write partly overwrote must hash to its sha256 with zeros in the
    overwritten bytes (the placeholders clang's ELF writer fills in by seeking back)."""
    if not credits:
        return None, [f"{path}: no {writer} wrote it in place"]
    try:
        with open(path, "rb") as f:
            data = f.read()
    except OSError as e:
        return None, [f"{path}: credited but not there ({e})"]
    for c in credits:
        if not c.tainted and writes_match(data, c.chunks, c.holes):
            return hashlib.sha256(data).hexdigest(), []
    return None, [f"{path}: its bytes are not what the {writer} that put it in place wrote"]


def writes_match(data: bytes, chunks: list, holes: bool = False) -> bool:
    """Whether CHUNKS, (offset, length, sha256) in write order, wrote exactly DATA: they cover
    [0, len(DATA)) and nothing past it, and each chunk's sha256 is of DATA's bytes in its range
    with zeros where later chunks overwrote it. With HOLES (a file empty when its writer opened
    it), a byte no chunk covered must be zero instead: the file ends at the last chunk's end, and a
    gap the writer seeked over reads as zeros."""
    if not chunks:
        return not data
    pos = 0
    for off, n, _ in chunks:
        if off != pos:
            break
        pos += n
    else:
        # Sequential, the usual case: no byte written twice.
        return pos == len(data) and all(hashlib.sha256(data[off : off + n]).hexdigest() == sha for off, n, sha in chunks)
    # Some write seeked: walk back from the last write, keeping the disjoint, sorted ranges later
    # writes covered.
    later: list[tuple[int, int]] = []
    for off, n, sha in reversed(chunks):
        end = off + n
        if end > len(data):
            return False
        buf = bytearray(data[off:end])
        i = bisect.bisect_right(later, (off, -1)) - 1
        i = max(i, 0)
        lo_i = i
        while i < len(later) and later[i][0] < end:
            a, b = later[i]
            if b > off:
                buf[max(a, off) - off : min(b, end) - off] = bytes(min(b, end) - max(a, off))
            i += 1
        if hashlib.sha256(buf).hexdigest() != sha:
            return False
        # Merge [off, end) into the ranges.
        merged_lo, merged_hi, j = off, end, lo_i
        while j < len(later) and later[j][1] < off:
            j += 1
        k = j
        while k < len(later) and later[k][0] <= end:
            merged_lo, merged_hi = min(merged_lo, later[k][0]), max(merged_hi, later[k][1])
            k += 1
        later[j:k] = [(merged_lo, merged_hi)]
    if holes:
        if not later or later[-1][1] != len(data):
            return not data and not later
        gaps = zip([0] + [b for _, b in later], [a for a, _ in later] + [len(data)])
        return all(not any(data[a:b]) for a, b in gaps)
    return later == [(0, len(data))] or (not data and not later)


def create_new(path: str, binary: bool = False, dir_fd: int | None = None):
    """PATH (in DIR_FD's directory, with one) opened for writing as a new file, mode 0644: O_EXCL and
    O_NOFOLLOW, so a file or link already at PATH, one another user put there, is refused and never
    written through."""
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o644, dir_fd=dir_fd)
    return os.fdopen(fd, "wb") if binary else os.fdopen(fd, "w", encoding="utf-8")


def module_root_has(d: str, root: str) -> bool:
    """Whether D has ROOT as Lean's source lookup sees it: a directory ROOT or a file ROOT.lean. Lean
    (SearchPath.findWithExt) takes, for a module, the first search-path entry that has its root
    component so, whether or not the module's own file is there."""
    return os.path.lexists(os.path.join(d, root)) or os.path.lexists(os.path.join(d, root + ".lean"))


def src_path(work_ws: str, sealed_ws: str, tc: str, logs: list[str]) -> tuple[list[str], list[str]]:
    """The sources' search path of the sealed workspace SEALED_WS, from the compiles of LOGS (Lake's
    verbose logs of builds in WORK_WS, which the cap check reads), without Lake: no lakefile is
    elaborated and nothing the build made runs. Each Lean compile names its source and its olean
    (-o, in some package's .lake/build/lib/lean); the source without the module's path is the
    compile's source directory, which must be WORK_WS or inside it and becomes the same directory
    of SEALED_WS. The entries are those directories in the order the logs first name them; each must
    be a directory without a ':' or a link on its path, and each compiled module's source a regular
    file there. A compiled module must be compiled from one directory only, and no other entry may
    have its root component (a directory or file Lean's lookup would take first), so the lookup by
    root component and by file find the same source; no entry may have a root component the
    toolchain's sources have (TC/src/lean and TC/src/lean/lake, which Lean searches after the
    entries), so no file of the workspace stands in for the toolchain's. Returns the entries and the
    problems."""
    work_ws, sealed_ws = os.path.normpath(work_ws), os.path.normpath(sealed_ws)
    lib = os.sep + os.path.join(".lake", "build", "lib", "lean") + os.sep
    dirs: list[str] = []
    compiled: dict[str, tuple[str, str]] = {}
    problems: list[str] = []
    for log in logs:
        with open(log, encoding="utf-8", errors="replace") as f:
            for line in f:
                cmd = decode_command(line)
                c = None if cmd is None else decode_compile(cmd, work_ws)
                if c is None:
                    continue
                if c.arg_problems:
                    problems.append(f"{log}: a compile this check cannot read ({'; '.join(c.arg_problems)}): {c.text[:200]}")
                    continue
                source = os.path.normpath(os.path.join(work_ws, cmd.cwd, c.source))
                k = -1 if c.output is None else c.output.rfind(lib)
                rel = c.output[k + len(lib) : -len(".olean")] if k >= 0 and c.output.endswith(".olean") else ""
                parts = rel.split(os.sep)
                if not rel or not all(MODULE_COMPONENT.fullmatch(x) for x in parts) or not source.endswith(os.sep + rel + ".lean"):
                    problems.append(f"{log}: a compile whose source {source} is not its olean {c.output}'s module's file")
                    continue
                d = source[: -len(os.sep + rel + ".lean")]
                if not (d == work_ws or d.startswith(work_ws + os.sep)):
                    problems.append(f"{log}: a compile whose source directory {d} is outside {work_ws}")
                    continue
                d = sealed_ws + d[len(work_ws) :]
                mod = ".".join(parts)
                if compiled.setdefault(mod, (d, rel))[0] != d:
                    problems.append(f"module {mod}: compiled from both {compiled[mod][0]} and {d}")
                if d not in dirs:
                    dirs.append(d)
    if not compiled:
        problems.append(f"no Lean compile in {', '.join(logs)}")
    for d in dirs:
        if ":" in d or os.path.realpath(d) != d or not os.path.isdir(d):
            problems.append(f"{d}: a source directory with a ':' or a link on its path, or no directory")
    if problems:
        return dirs, problems
    for mod, (d, rel) in sorted(compiled.items()):
        p = os.path.join(d, rel + ".lean")
        if not os.path.isfile(p) or os.path.islink(p):
            problems.append(f"module {mod}: its source {p} is not a regular file")
        others = [e for e in dirs if e != d and module_root_has(e, mod.split(".")[0])]
        if others:
            problems.append(f"module {mod}: its root {mod.split('.')[0]} is also in {others[0]}")
    tc_roots = set()
    for top in (os.path.join(tc, "src", "lean"), os.path.join(tc, "src", "lean", "lake")):
        for e in os.scandir(top) if os.path.isdir(top) else ():
            name = e.name[: -len(".lean")] if e.name.endswith(".lean") else e.name
            if MODULE_COMPONENT.fullmatch(name) and (e.is_dir() or e.name.endswith(".lean")):
                tc_roots.add(name)
    if not tc_roots:
        problems.append(f"{tc}: no toolchain sources (src/lean)")
    for d in dirs:
        for r in sorted(tc_roots):
            if module_root_has(d, r):
                problems.append(f"{d}: has {r}, a root of the toolchain's sources")
    return dirs, sorted(set(problems), key=problems.index)


USAGE = """usage: lean-cap-check.py [--may-be-empty] [--compiled MODULE]... [--lean BIN] [--out DIR]
                         [--snapshot FILE] --execve CAPTURE... LOG CAP
       lean-cap-check.py --verify-snapshot FILE
       lean-cap-check.py --verify-sealed FILE DIR
       lean-cap-check.py --tree DIR OUT
       lean-cap-check.py --verify-tree FILE DIR
       lean-cap-check.py --relink FILE WS ORIG_ROOT ORIG_TOOLCHAIN TOOLCHAIN
       lean-cap-check.py --toolchain-digest TOOLCHAIN
       lean-cap-check.py --verify-toolchain PIN TOOLCHAIN
       lean-cap-check.py --replay-plan PIN TOOLCHAIN OUT (--root DIR | --ws WS --snapshot FILE)
       lean-cap-check.py --src-path WORK_WS SEALED_WS TOOLCHAIN LOG...
       lean-cap-check.py --redact IN OUT
OUT, for --tree and --replay-plan, is a path that does not exist yet (a file, or the directory
--replay-plan makes), or - for standard output (--replay-plan: the search path, then one module a
line), the summary then going to standard error."""


def main(argv: list[str]) -> int:
    if argv[:1] == ["--redact"] and len(argv) == 3:
        redact(argv[1], argv[2])
        return 0
    if argv[:1] == ["--verify-snapshot"] and len(argv) == 2:
        with open(argv[1], encoding="utf-8") as f:
            then = json.load(f)
        now = snapshot(os.getcwd())
        changed = sorted(k for k in then.keys() | now.keys() if then.get(k) != now.get(k))
        for k in changed:
            print(f"error: {k[4:] if k.startswith('dep:') else '.lake/build/' + k} changed since {argv[1]}: {then.get(k)} -> {now.get(k)}", file=sys.stderr)
        if changed:
            return 1
        print(f"{len(now)} entries of .lake/build/lib/lean, ir and bin and the linked package inputs match {argv[1]}")
        return 0
    if argv[:1] in (["--tree"], ["--verify-tree"]) and len(argv) == 3:
        lines, problems = tree(argv[1] if argv[0] == "--tree" else argv[2])
        if argv[0] == "--verify-tree":
            with gzip.open(argv[1], "rt", encoding="utf-8") as f:
                then = f.read().splitlines()
            if then != lines:
                diff = sorted(set(then) ^ set(lines))
                problems += [f"{argv[2]} changed since {argv[1]}: {d}" for d in diff[:20]] or [f"{argv[2]} changed order since {argv[1]}"]
        for p in problems:
            print(f"error: {p}", file=sys.stderr)
        if problems:
            return 1
        if argv[0] == "--tree":
            data = "".join(line + "\n" for line in lines).encode("utf-8")
            try:
                f = sys.stdout.buffer if argv[2] == "-" else create_new(argv[2], binary=True)
                with gzip.GzipFile(filename="", fileobj=f, mode="wb", mtime=0) as g:
                    g.write(data)
                f.flush()
                if f is not sys.stdout.buffer:
                    f.close()
            except OSError as e:
                print(f"error: {argv[2]}: not written as a new file ({e})", file=sys.stderr)
                return 1
        verb = "recorded in" if argv[0] == "--tree" else "match"
        print(f"{len(lines)} entries of {argv[1] if argv[0] == '--tree' else argv[2]} {verb} {argv[2] if argv[0] == '--tree' else argv[1]}, all root's and writable by no one else, every link inside it", file=sys.stderr if argv[2] == "-" else sys.stdout)
        return 0
    if argv[:1] == ["--toolchain-digest"] and len(argv) == 2:
        lines, problems = toolchain_manifest(argv[1])
        for p in problems:
            print(f"error: {p}", file=sys.stderr)
        if problems:
            return 1
        print(f"{manifest_digest(lines)} {len(lines)}")
        return 0
    if argv[:1] == ["--verify-toolchain"] and len(argv) == 3:
        problems = toolchain_problems(argv[1], argv[2])
        for p in problems:
            print(f"error: {p}", file=sys.stderr)
        if problems:
            return 1
        print(f"{argv[2]} is the toolchain {argv[1]} pins")
        return 0
    if argv[:1] == ["--replay-plan"] and len(argv) == 6 and argv[4] == "--root" or argv[:1] == ["--replay-plan"] and len(argv) == 8 and argv[4] == "--ws" and argv[6] == "--snapshot":
        then = None
        if argv[4] == "--ws":
            with open(argv[7], encoding="utf-8") as f:
                then = json.load(f)
        path, modules, problems = replay_plan(argv[1], argv[2], argv[5] if then is not None else None, then, argv[5] if then is None else None)
        for p in problems:
            print(f"error: {p}", file=sys.stderr)
        if problems:
            return 1
        if argv[3] == "-":
            sys.stdout.write(":".join(path) + "\n" + "".join(m + "\n" for m in modules))
            sys.stdout.flush()
        else:
            # A new directory and new files in it, never an existing one or a link a user put there.
            try:
                os.mkdir(argv[3], 0o755)
                d = os.open(argv[3], os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC)
                try:
                    with create_new("lean-path", dir_fd=d) as f:
                        f.write(":".join(path))
                    with create_new("modules", dir_fd=d) as f:
                        f.write("".join(m + "\n" for m in modules))
                finally:
                    os.close(d)
            except OSError as e:
                print(f"error: {argv[3]}: the plan not written as a new directory ({e})", file=sys.stderr)
                return 1
        print(f"kernel replay of {len(modules)} modules of {path[0]}, search path of {len(path)} entries, toolchain {argv[2]} as {argv[1]} pins", file=sys.stderr if argv[3] == "-" else sys.stdout)
        return 0
    if argv[:1] == ["--src-path"] and len(argv) >= 5:
        dirs, problems = src_path(argv[1], argv[2], argv[3], argv[4:])
        for p in problems:
            print(f"error: {p}", file=sys.stderr)
        if problems:
            return 1
        print(":".join(dirs))
        print(f"source search path of {len(dirs)} directories of {argv[2]}, from the compiles of {', '.join(argv[4:])}", file=sys.stderr)
        return 0
    if argv[:1] == ["--relink"] and len(argv) == 6:
        with open(argv[1], encoding="utf-8") as f:
            then = json.load(f)
        n, problems = relink_problems(then, *(os.path.realpath(a) for a in argv[2:]))
        for p in problems:
            print(f"error: {p}", file=sys.stderr)
        if problems or n == 0:
            print("error: nothing relinked" if not problems else "", file=sys.stderr)
            return 1
        print(f"{n} binaries and shared libraries linked again from the sealed objects and response files have the snapshot's bytes")
        return 0
    if argv[:1] == ["--verify-sealed"] and len(argv) == 3:
        with open(argv[1], encoding="utf-8") as f:
            then = json.load(f)
        problems = sealed_problems(then, argv[2])
        for p in problems:
            print(f"error: {p}", file=sys.stderr)
        if problems:
            return 1
        print(f"{len(then)} entries of {argv[2]} match {argv[1]}, all owned by root and writable by no one else")
        return 0
    may_be_empty, compiled, execve, lean, out_dir, snap = False, [], [], None, None, None
    while argv[:1] in (["--may-be-empty"], ["--compiled"], ["--execve"], ["--lean"], ["--out"], ["--snapshot"]):
        if argv[0] == "--may-be-empty":
            may_be_empty, argv = True, argv[1:]
        elif argv[0] == "--compiled" and len(argv) > 1 and MODULE.fullmatch(argv[1]):
            compiled, argv = [*compiled, argv[1]], argv[2:]
        elif argv[0] == "--execve" and len(argv) > 1:
            execve, argv = [*execve, argv[1]], argv[2:]
        elif argv[0] == "--lean" and len(argv) > 1:
            lean, argv = argv[1], argv[2:]
        elif argv[0] == "--out" and len(argv) > 1:
            out_dir, argv = argv[1], argv[2:]
        elif argv[0] == "--snapshot" and len(argv) > 1:
            snap, argv = argv[1], argv[2:]
        else:
            print(USAGE, file=sys.stderr)
            return 2
    if len(argv) != 2 or not argv[1].isdigit():
        print(USAGE, file=sys.stderr)
        return 2
    log, cap = argv
    with open(log, encoding="utf-8", errors="replace") as f:
        roots, traces, problems = check(f, cap, os.getcwd(), may_be_empty)
    problems += not_compiled(roots, compiled, os.getcwd())
    captures, runs, ctx = [], [], None
    if execve:
        try:
            ctx = Context(cap, os.getcwd(), LeanIdentity(lean or default_lean(os.getcwd())), out_dir)
        except (OSError, subprocess.CalledProcessError) as e:
            problems.append(f"the toolchain's lean cannot be found ({e})")
        except ValueError as e:
            problems.append(str(e))
    for path in execve if ctx is not None else []:
        try:
            captures.append(read_capture(path, ctx))
        except (OSError, ValueError, EOFError, UnicodeDecodeError) as e:
            problems.append(f"{path}: no readable capture ({e})")
    captured, bound = [], {}
    if len(captures) == len(execve):
        captured, ps = check_captured(roots, traces, captures, cap, os.getcwd(), runs, bound)
        problems += ps
    taken = None
    if snap is not None and not problems:
        problems += olean_problems(credited_oleans(roots, traces))
        taken = snapshot(os.getcwd())
        problems += snapshot_problems(taken, bound, os.getcwd())
    for p in problems:
        print(f"error: {p}", file=sys.stderr)
    if problems:
        return 1
    if taken is not None:
        with open(snap, "w", encoding="utf-8") as f:
            json.dump(taken, f, indent=0, sort_keys=True)
    n = sum(c.ran for c in roots)
    print(
        f"{n} root-package Lean compiles ran in {log} and {len(roots) - n} were replayed, each with -M {cap};"
        f" {len(traces)} root-module traces record -M {cap};"
        f" {len(captured)} captured root compiles ran with -M {cap}, each credited olean put in place by"
        f" one and no other process writing a root artifact;"
        f" {len(runs)} captured `lean --run` processes ran with -M {cap}"
        + "".join(f"; {m} compiled" for m in compiled)
        + (f"; snapshot {snap}" if snap is not None else "")
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
