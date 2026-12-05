#!/usr/bin/env python3
"""The olean pins of a build, in the format plan.py pins prints and plan.py read_pins reads, and the
check that a build is the pinned one.

Usage: olean-pins.py emit WS [--require MODULE]...
       olean-pins.py check PINS WS --workspace PATH [--require MODULE]...

emit prints the pins of the workspace WS a build made: every module file (LOAD_EXTS) under the
root's .lake/build/lib/lean and under the lib/lean of each package's build directory, the libraries
the kernel replay reads (lean-cap-check.py --replay-plan): dep_builds names a package's build
directory from lake-manifest.json, PACKAGES_DIR/NAME/.lake/build for a git package and
DIR/.lake/build for a path package (vendor/evmyul, vendor/evm-interaction). Each line is a file's
SHA-256, two spaces and its path relative to its lib/lean, sorted by bytes. It refuses, printing
nothing, a module file in two libraries and a .lake/build/lib/lean anywhere under WS that is
neither the root's nor a package's, so no library a build made is left out of the pins.

check refuses unless WS, resolved, is PATH, the absolute path the pinned build ran at (the compiler
writes the path of a module's build into some of its oleans, so the same sources built elsewhere give
other bytes), and the module files emit finds under WS are exactly the pins', each with its SHA-256.
It names each file the pins lack, each pinned file WS lacks and each file with other bytes.

--require MODULE (a module name, such as Contracts.UniswapV2.ERC20.Slice.Post) makes emit refuse a
build without MODULE's .olean and check refuse pins without it, even when WS lacks it too: the
modules a consumer elaborates from the pinned build alone (receipt.sh's pinned_modules) are never
left out of the pins by a build that skipped them.
"""

import hashlib
import importlib.util
import os
import re
import sys

LOAD_EXTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
PIN_LINE = re.compile(r"([0-9a-f]{64})  ([A-Za-z0-9_./«»'!?-]+)")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
SHOWN = 20


def lean_cap_check():
    path = os.path.join(os.path.dirname(os.path.realpath(__file__)), "lean-cap-check.py")
    spec = importlib.util.spec_from_file_location("lcc", path)
    mod = sys.modules["lcc"] = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def libraries(ws):
    """The root's lib/lean and each package's that exists, and what is wrong: a lib/lean under WS
    that is neither."""
    ws = os.path.realpath(ws)
    deps = lean_cap_check().dep_builds(ws)
    libs = [os.path.join(ws, ".lake", "build", "lib", "lean")]
    libs += [os.path.join(d, "lib", "lean") for d in deps if os.path.isdir(os.path.join(d, "lib", "lean"))]
    known = {os.path.realpath(lib) for lib in libs}
    problems = []
    for d, dirs, _ in os.walk(ws):
        dirs[:] = [n for n in dirs if n != ".git"]
        if d.endswith(os.path.join(os.sep, ".lake", "build", "lib", "lean")):
            if os.path.realpath(d) not in known:
                problems.append(f"{os.path.relpath(d, ws)}: a library neither the root's nor a package lake-manifest.json names")
            dirs[:] = []
    return libs, problems


def rows_of(ws):
    """Module file (relative to its lib/lean) -> SHA-256, over the libraries of WS, and problems."""
    libs, problems = libraries(ws)
    rows, where = {}, {}
    for lib in libs:
        for d, _, fs in os.walk(lib):
            for n in fs:
                if not n.endswith(LOAD_EXTS):
                    continue
                p = os.path.join(d, n)
                rel = os.path.relpath(p, lib)
                if rel in rows:
                    problems.append(f"{rel}: in two libraries, {where[rel]} and {lib}")
                    continue
                rows[rel], where[rel] = digest(p), lib
    if not rows:
        problems.append(f"no module files under {ws}")
    return rows, problems


def read_pins(path):
    pins = {}
    with open(path, encoding="utf-8") as f:
        for ln in f.read().splitlines():
            m = PIN_LINE.fullmatch(ln)
            if not m or m[2] in pins or ".." in m[2].split("/") or not m[2].endswith(LOAD_EXTS):
                raise ValueError(f"{path}: bad pin line {ln[:120]!r}")
            pins[m[2]] = m[1]
    if not pins:
        raise ValueError(f"{path} pins nothing")
    return pins


def report(kind, names):
    out = [f"{len(names)} {kind}"]
    out += [f"  {n}" for n in names[:SHOWN]]
    if len(names) > SHOWN:
        out.append(f"  ... and {len(names) - SHOWN} more")
    return out


def lacking(required, have):
    """The required modules whose .olean HAVE (module file -> SHA-256) lacks."""
    return [m for m in required if m.replace(".", "/") + ".olean" not in have]


def emit(ws, required=()):
    rows, problems = rows_of(ws)
    problems += [f"{m}: a required module the build lacks" for m in lacking(required, rows)]
    if problems:
        for p in problems:
            print(f"error: {p}", file=sys.stderr)
        return 1
    for rel in sorted(rows, key=os.fsencode):
        print(f"{rows[rel]}  {rel}")
    return 0


def check(pins_path, ws, workspace, required=()):
    if not os.path.isabs(workspace) or os.path.normpath(workspace) != workspace:
        print(f"error: --workspace {workspace} is not a normalized absolute path", file=sys.stderr)
        return 2
    if os.path.realpath(ws) != workspace:
        print(f"error: {ws} is {os.path.realpath(ws)}, not {workspace}, the path the pinned build ran at", file=sys.stderr)
        return 1
    try:
        pins = read_pins(pins_path)
    except (OSError, ValueError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    rows, problems = rows_of(ws)
    unpinned = sorted(set(rows) - set(pins), key=os.fsencode)
    absent = sorted(set(pins) - set(rows), key=os.fsencode)
    other = sorted((k for k in rows.keys() & pins.keys() if rows[k] != pins[k]), key=os.fsencode)
    out = [f"error: {p}" for p in problems]
    out += [f"error: {m}: a required module the pins lack" for m in lacking(required, pins)]
    if unpinned:
        out += report("module files of the build the pins lack:", unpinned)
    if absent:
        out += report("pinned module files the build lacks:", absent)
    if other:
        out += report("module files with other bytes than the pins':", other)
    if out:
        print("\n".join(out), file=sys.stderr)
        return 1
    print(f"olean pins: the {len(rows)} module files at {workspace} are the pinned ones")
    return 0


def requires(rest):
    """The modules of REST, a list of --require MODULE pairs, or None if it is anything else."""
    if len(rest) % 2 or any(f != "--require" or not MODULE.fullmatch(m) for f, m in zip(rest[::2], rest[1::2])):
        return None
    return rest[1::2]


def main(argv):
    if len(argv) >= 2 and argv[0] == "emit" and (req := requires(argv[2:])) is not None:
        return emit(argv[1], req)
    if len(argv) >= 5 and argv[0] == "check" and argv[3] == "--workspace" and (req := requires(argv[5:])) is not None:
        return check(argv[1], argv[2], argv[4], req)
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
