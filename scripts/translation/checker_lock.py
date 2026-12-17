#!/usr/bin/env -S python3 -I
"""Freeze the *trusted* checker and its resolved Lean imports, separate from proof stores."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MAIN = HERE.parents[1] / "Certify/Translation/Main.lean"
ENTRY = "Certify.Translation.Entry"
FORMAT = "translation-checker-linux-v1"
LIBRARIES = ["libInit_shared.so", "libleanshared.so", "libleanshared_1.so", "libleanshared_2.so"]


def ensure(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def canonical(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode() + b"\n"


def regular(path):
    st = path.lstat()
    ensure(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, f"not an isolated regular file: {path}")
    return st


def inventory(root):
    """Reconstruct names and hashes from disk. No lookup is guided by an untrusted index."""
    files, modules, directories, prefixes = {}, {}, [], {}
    for here, dirs, names in os.walk(root, onerror=raise_error):
        base = Path(here)
        for name in dirs:
            path = base / name
            ensure(stat.S_ISDIR(path.lstat().st_mode), f"linked directory: {path}")
            directories.append(path.relative_to(root).as_posix())
        for name in names:
            path = base / name
            rel = path.relative_to(root).as_posix()
            if rel == "index.json":
                continue
            st = regular(path)
            files[rel] = {"sha256": digest(path), "bytes": st.st_size, "mode": stat.S_IMODE(st.st_mode)}
            for prefix in ("lib/lean/", "packages/"):
                if not rel.startswith(prefix) or not rel.endswith(".olean"):
                    continue
                key = rel[len(prefix):-6].replace("/", ".")
                ensure(key and key not in modules, f"duplicate module: {key}")
                first = key.split(".")[0]
                ensure(prefixes.setdefault(first, prefix) == prefix, f"shadowed package: {first}")
                modules[key] = {"path": rel, "sha256": files[rel]["sha256"]}
    ensure(ENTRY in modules and "Certify.Translation.Cli" in modules, "missing fixed checker imports")
    for f in ["bin/lean", "Main.lean", *["lib/lean/" + n for n in LIBRARIES]]:
        ensure(f in files, "missing trusted runtime file: " + f)
    return {"format": FORMAT, "modules": modules, "files": files, "directories": sorted(directories)}


def raise_error(exc):
    raise exc


def absolute(path):
    value = Path(path)
    ensure(value.is_absolute() and os.pathsep not in str(value), f"not an absolute single path: {value}")
    resolved = value.resolve(strict=True)
    ensure(os.pathsep not in str(resolved), f"resolved into multiple search paths: {resolved}")
    return resolved


def lean_env(root, paths):
    # This intentionally does not inherit LEAN_SYSROOT, LEAN_PATH, LEAN_SRC_PATH or loader overrides.
    env = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LEAN_NUM_THREADS": "1",
           "LEAN_SYSROOT": str(root), "LEAN_PATH": os.pathsep.join(map(str, paths))}
    if "TMPDIR" in os.environ:
        env["TMPDIR"] = str(absolute(os.environ["TMPDIR"]))
    return env


def discover(root, paths):
    proc = subprocess.run([root / "bin/lean", "-j1", "-M6000", "--run", HERE / "Imports.lean"],
                          env=lean_env(root, paths), cwd=HERE, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, check=True)
    found = {}
    for line in proc.stdout.splitlines():
        name, file = json.loads(line)
        ensure(name not in found and name and "/" not in name and ".." not in name,
               f"invalid or duplicate resolved import {name}")
        found[name] = absolute(file)
    ensure(ENTRY in found, "fixed entry module was not discovered")
    return found


def freeze(out):
    """Enroll only in an independently trusted, quiescent build, before accepting any submitted artifacts."""
    ensure(sys.platform == "linux", "checker capsule requires Linux")
    tool = absolute(os.environ["LEAN"])
    root = tool.parent.parent
    ensure(tool == root / "bin/lean", "LEAN must be the real toolchain executable")
    syslib = root / "lib/lean"
    paths = list(dict.fromkeys(absolute(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)
                               if Path(p).is_dir()))
    ensure(all(Path(p).is_absolute() for p in os.environ["LEAN_PATH"].split(os.pathsep)),
           "relative or empty import root")
    paths = [p for p in paths if p != syslib]
    ensure(paths, "no package import roots")
    found = discover(root, paths)
    out.mkdir(mode=0o700)

    def copy(src, rel):
        ensure(src.is_file() and not src.is_symlink(), f"missing or linked input: {src}")
        target = out / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        with src.open("rb") as fin, target.open("xb") as fout:
            shutil.copyfileobj(fin, fout, length=1024 * 1024)
        target.chmod(0o555 if rel == "bin/lean" else 0o444)

    copy(tool, "bin/lean")
    copy(MAIN, "Main.lean")
    for n in LIBRARIES:
        copy(syslib / n, "lib/lean/" + n)
    # Lean chooses the first root containing the package, not the first
    # root containing the entire module path. Refuse split packages too.
    origins = {}
    for prefix in {m.split(".")[0] for m in found}:
        roots = [p for p in paths + [syslib]
                 if (p / prefix).is_dir() or (p / (prefix + ".olean")).exists()]
        ensure(len(roots) == 1, f"non-unique resolution: {prefix}")
        origins[prefix] = roots[0]
    for name, actual in sorted(found.items()):
        rel = Path(*name.split(".")).with_suffix(".olean")
        ensure(rel.as_posix().removesuffix(".olean").replace("/", ".") == name,
               f"noncanonical module: {name}")
        source = origins[name.split(".")[0]]
        ensure(source / rel == actual, f"non-unique resolution: {name}")
        dest = ("lib/lean/" if source == syslib else "packages/") + rel.as_posix()
        copy(actual, dest)
        for suffix in (".ir.sig", ".ir", ".olean.private", ".olean.server"):
            sibling = actual.with_suffix(suffix)
            if sibling.exists():
                copy(sibling, dest[:-6] + suffix)
    inv = inventory(out)
    ensure(sorted(inv["modules"]) == sorted(found), "incomplete module set")
    index = out / "index.json"
    with index.open("xb") as f:
        f.write(canonical(inv))
    index.chmod(0o444)
    for folder in sorted(inv["directories"], reverse=True):
        (out / folder).chmod(0o555)
    out.chmod(0o555)
    return digest(index), len(found)

def check(directory, pin):
    root = absolute(directory)
    index = root / "index.json"
    ensure(re.fullmatch("[0-9a-f]{64}", pin), "expected an external checker SHA-256")
    regular(index)
    ensure(digest(index) == pin, "wrong checker pin")
    # Compare the reconstructed index to the external digest, not just to an on-disk manifest.
    actual = inventory(root)
    ensure(hashlib.sha256(canonical(actual)).hexdigest() == pin, "checker inventory differs")
    return root


def launch(directory, pin, args):
    ensure(args and args[0] in ("verify", "record", "probe", "propose", "resume"),
           "expected verify, record, probe, propose or resume")
    root = check(directory, pin)
    if args[0] == "verify":
        ensure(len(args) >= 3 and len(args) % 2, "verify expects STORE INPUTS-SHA256 pairs")
        for store, digest_value in zip(args[1::2], args[2::2], strict=True):
            p = absolute(store)
            ensure(not root.is_relative_to(p) and not p.is_relative_to(root), "overlapping store and checker")
            ensure(re.fullmatch("[0-9a-f]{64}", digest_value), "bad external store pin")
    if args[0] == "resume":
        ensure(len(args) >= 5 and len(args) % 4 == 1, "resume expects DRAFT INPUTPIN TAPEPIN OUT groups")
        for i in range(1, len(args), 4):
            draft = absolute(args[i])
            ensure(not root.is_relative_to(draft) and not draft.is_relative_to(root),
                   "overlapping proposal and checker")
            ensure(all(re.fullmatch("[0-9a-f]{64}", s) for s in args[i+1:i+3]), "bad proposal pin")
    if args[0] in ("record", "propose", "resume"):
        outputs = args[4::4] if args[0] == "resume" else args[1:2]
        for out in outputs:
            where = Path(out)
            ensure(where.is_absolute() and not where.resolve().is_relative_to(root),
                   "expected an absolute output outside the checker")
    if args[0] == "record" and len(args) >= 4 and args[2] in ("compile", "translate", "check-creation", "compile-creation"):
        ensure(Path(args[3]).is_absolute(), "expected absolute producer")
    env = lean_env(root, [root / "packages"])
    if args[0] == "record":
        # Trust the user's producer configuration only for proof generation. Replay never needs it.
        for key in ["SOLAR", "SOLC", "SOLIDITY_LEAN_DIR", "HOME"]:
            if key in os.environ:
                env[key] = str(absolute(os.environ[key]))
        env["CERTIFY_SKIP_BUILD"] = "1"
    memory = os.environ.get("LEAN_MEMORY_MB", "11700")
    ensure(re.fullmatch("[1-9][0-9]*", memory), "invalid memory limit")
    cmd = [root / "bin/lean", "-j1", "-s65536", "-M" + memory, "-Dbackward.do.legacy=true",
           "--run", root / "Main.lean", *args]
    # Arguments must use absolute paths. Neither the cwd nor the module search path is the proof store.
    result = subprocess.run(cmd, cwd=root, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, env=env)
    check(root, pin)
    sys.stdout.buffer.write(result.stdout)
    return result.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("freeze").add_argument("new_directory", type=Path)
    for name in ("check", "run"):
        p = sub.add_parser(name)
        p.add_argument("directory", type=Path)
        p.add_argument("pin")
        if name == "run":
            p.add_argument("args", nargs=argparse.REMAINDER)
    opts = parser.parse_args()
    if opts.action == "freeze":
        pin, count = freeze(opts.new_directory.absolute())
        print(json.dumps({"sha256": pin, "imports": count}))
    elif opts.action == "check":
        check(opts.directory, opts.pin)
        print(json.dumps({"checked_inventory": opts.pin}))
    else:
        return launch(opts.directory, opts.pin, opts.args)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, TypeError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"checker capsule refused: {exc}")
