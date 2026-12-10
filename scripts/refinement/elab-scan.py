#!/usr/bin/env python3
"""The inventory of elaboration-time code the receipt trusts outside the toolchain and Mathlib.

Usage: elab-scan.py [--toolchain PREFIX]... [--root ROOT] [--log LOG]... [--write] ALLOW WS [CLOSURE...]

The receipt's cap check proves of each root olean who wrote it: the capped compile of its module,
and no other process. It does not prove that the bytes are the compilation of the source: a compile
runs the code its module and its imports run while elaborating (#eval, run_cmd, initialize, custom
elaborators and tactics, IO, unsafe and extern code) inside the capped lean itself, and that code
could write anything to the compile's own outputs. So that code is trusted, as the toolchain is.
The toolchain's and Mathlib's ecosystem's (the packages axiom-closure.py skips too) are trusted
whole; this script inventories the rest: every source a verbose build LOG compiled (the `.lean`
operand of each lean command line) and every source in the axiom pass's CLOSURE files, read
from the workspace WS (paths under ROOT, the directory the build ran in, are read under WS).

It strips comments and string literals from each and counts, per file, the constructs that run code
at elaboration time or reach the file system or other processes (KINDS). ALLOW lists the reviewed
counts, one per line: path (relative to WS), kind, count, and why it is safe, separated by tabs. A
count that is not ALLOW's, a file or kind ALLOW lacks, and an entry no compiled file has any more
all fail, so a new hook cannot land without a reviewed entry and the list cannot go stale. This is
a tripwire over reviewed code, not a proof (code built inside an interpolated string, or reached
through a function the counts do not name, is not counted): it narrows what must be trusted to
the files ALLOW names. With --write, prints ALLOW for the current sources instead, keeping the
reasons of entries whose counts still match and marking the others UNREVIEWED.
"""
import os, re, sys

# The constructs counted, by kind.
KINDS = {
    "eval": r"#eval!?",
    "run": r"\brun_(?:cmd|elab|meta|tac)\b",
    "initialize": r"\b(?:builtin_)?initialize\b",
    "elab": r"\belab(?:_rules)?\b",
    "unsafe": r"\bunsafe\b",
    "implemented_by": r"\bimplemented_by\b",
    "extern": r"\bextern\b",
    "io": r"\bIO\.(?:FS|Process|Prim)\.[\w.]+|\bIO\.(?:appPath|appDir|setAccessRights)\b|(?<!IO\.)\b(?:FS|Process)\.[\w.]+"
          r"|(?<![.\w])(?:writeFile|writeBinFile|removeFile|removeDirAll|createDirAll|withFile|saveModuleData|writeModule)\b",
}
SKIP = re.compile(r"/(toolchains|packages/(mathlib|batteries|aesop|Qq|plausible|importGraph|LeanSearchClient|proofwidgets|Cli))/", re.I)


def strip(src):
    """SRC without comments, and with every string literal emptied."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if src[i] == "\n": out.append("\n")
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)


# The source operand of a lean compile in a verbose lake log.
COMPILE = re.compile(r"/bin/lean (?:-M \d+ )?(\S+\.lean) -o ")


def main(argv):
    toolchains, root, logs, write = [], None, [], False
    while argv[:1] and argv[0] in ("--toolchain", "--root", "--log", "--write"):
        if argv[0] == "--write":
            write, argv = True, argv[1:]
            continue
        if len(argv) < 2:
            break
        if argv[0] == "--toolchain":
            toolchains.append(os.path.realpath(argv[1]))
        elif argv[0] == "--root":
            root = os.path.normpath(argv[1])
        else:
            logs.append(argv[1])
        argv = argv[2:]
    if len(argv) < 2 or argv[0].startswith("--"):
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    allow_path, ws, closures = argv[0], os.path.realpath(argv[1]), argv[2:]
    problems, files = [], {}

    def add(path, what):
        if root and (path == root or path.startswith(root + os.sep)):
            path = os.path.join(ws, os.path.relpath(path, root))
        if SKIP.search(path):
            return
        real = os.path.realpath(path)
        if any(real.startswith(t + os.sep) for t in toolchains):
            return
        if not real.startswith(ws + os.sep) or not os.path.isfile(real):
            problems.append(f"{what}: {path} is not a file under {ws}, the toolchain or Mathlib's ecosystem")
            return
        files.setdefault(os.path.relpath(real, ws), real)

    for log in logs:
        for k, line in enumerate(open(log, encoding="utf-8", errors="replace"), 1):
            for m in COMPILE.finditer(line):
                add(m.group(1), f"{log}:{k}")
    for c in closures:
        for line in open(c, encoding="utf-8"):
            mod, _, path = line.strip().partition(" ")
            if path not in ("", "?"):
                add(path, f"{c}: {mod}")
    if not logs and not closures:
        problems.append("no build log and no closure: nothing to scan")
    found = {}
    for rel, p in sorted(files.items()):
        with open(p, encoding="utf-8", errors="replace") as f:
            text = strip(f.read())
        for kind, pat in KINDS.items():
            n = len(re.findall(pat, text))
            if n:
                found[(rel, kind)] = n
    allow = {}
    if os.path.exists(allow_path):
        for k, line in enumerate(open(allow_path, encoding="utf-8"), 1):
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.rstrip("\n").split("\t")
            if len(parts) != 4 or not parts[2].isdigit() or parts[1] not in KINDS or not parts[3].strip():
                problems.append(f"{allow_path}:{k}: not path, kind, count and reason separated by tabs")
                continue
            allow[(parts[0], parts[1])] = (int(parts[2]), parts[3])
    if write:
        for (rel, kind), n in sorted(found.items()):
            had = allow.get((rel, kind))
            reason = had[1] if had is not None and had[0] == n else "UNREVIEWED"
            print(f"{rel}\t{kind}\t{n}\t{reason}")
        return 0
    for key in sorted(found.keys() | allow.keys()):
        n, had = found.get(key), allow.get(key)
        if had is None:
            problems.append(f"{key[0]}: {n} {key[1]} not in {allow_path}")
        elif n is None:
            problems.append(f"{key[0]}: {key[1]} in {allow_path} ({had[0]}) but not in the tree any more")
        elif n != had[0]:
            problems.append(f"{key[0]}: {n} {key[1]}, but {allow_path} reviewed {had[0]}")
        elif had[1].strip() == "UNREVIEWED":
            problems.append(f"{key[0]}: {key[1]} in {allow_path} is not reviewed")
    for p in problems:
        print(f"error: {p}", file=sys.stderr)
    if problems:
        return 1
    print(f"elaboration-time code: {len(files)} sources scanned, {len(found)} reviewed (file, kind) counts in {allow_path}, nothing else")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
