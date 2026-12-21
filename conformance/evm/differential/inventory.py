"""The inventory of runtime bytecodes the repository's checked-in files bind.

    python3 inventory.py REPO [MANIFEST]          # check MANIFEST against REPO (exit 1 on a gap)
    python3 inventory.py REPO MANIFEST --control  # every one-runtime omission must be refused
    python3 inventory.py REPO --list              # print the inventory

The inventory reads every file of the repository (git ls-files when REPO is a git checkout, else
every file outside hidden directories) except under tests/, whose fixtures quote made-up Lean
sources inside strings, and Certify/Tests/, whose test modules bind toy and deliberately
malformed runtimes to exercise the certifier. It extracts each runtime literal bound by a name the repository's Lean
files use for a runtime:

* def runtimeHex / bytecodeHex : String := "<hex>"
* def runtimeBytes / bytecode : List Nat := [0x.., ...]
* def runtimeNat : Nat := <number>, with its size from runtimeSize or NatCode.ofNat runtimeNat N
* def runtime : ByteArray := NatCode.ofNat <number> <size>
* every bytecode.hex file

A definition of one of these names whose value starts like a literal but does not parse is an
error, never a silent omission. One that refers to another definition (an identifier), or a
syntax quotation whose items are all antiquotation splices (such as [$lits,*]), binds no
literal of its own. Each runtime is keyed by the sha256 of its bytes, with the repository paths
that bind it.

The check refuses a manifest that misses a runtime of the inventory, lists for a runtime other
paths than the inventory finds, has an entry with no source, has an entry whose hex is not its
sha256 and size, or lists a runtime twice. An entry's sources are the repository files that bind
it, and nothing else: an entry the repository's files do not bind (such as a runtime known only
from an outside corpus) is refused, and so is any source that is not such a file, "corpus"
included. So the manifest is exactly the runtimes the checked-in files bind: runtime fixtures,
whatever the binding files prove about them.
"""

import hashlib
import os
import re
import subprocess
import sys
from collections import defaultdict
from dataclasses import replace
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import SchemaError, load_json  # noqa: E402

from diff_schema import RuntimeCode, RuntimeSet  # noqa: E402

# The source name the manifest once gave runtimes known only from the certified corpus; refused.
CORPUS = "corpus"
EXCLUDED = ("tests/", "Certify/Tests/")
NAMES = r"(?:runtimeHex|bytecodeHex|runtimeBytes|bytecode|runtimeNat|runtime)"
ANY_DEF = re.compile(r"\bdef\s+(" + NAMES + r")\s*:\s*([^:=]+?)\s*:=\s*(\S)")
HEX_DEF = re.compile(r'\bdef\s+(runtimeHex|bytecodeHex)\s*:\s*String\s*:=\s*"([0-9a-fA-F]*)"')
LIST_DEF = re.compile(r"\bdef\s+(runtimeBytes|bytecode)\s*:\s*List\s+Nat\s*:=\s*\[([^\]]*)\]")
# The items of a syntax quotation that splices its list in, such as [$lits,*]: no literal.
SPLICE = re.compile(r"\$[A-Za-z_][\w']*(?:,\*)?(?:\s*,\s*\$[A-Za-z_][\w']*(?:,\*)?)*")
NAT_DEF = re.compile(r"\bdef\s+runtimeNat\s*:\s*Nat\s*:=\s*(0x[0-9a-fA-F]+|[0-9]+)")
NAT_SIZE = re.compile(r"\bdef\s+runtimeSize\s*:\s*Nat\s*:=\s*([0-9]+)|NatCode\.ofNat\s+runtimeNat\s+"
                      r"([0-9]+)")
OFNAT_DEF = re.compile(r"\bdef\s+runtime\s*:\s*ByteArray\s*:=\s*(?:[\w.]*\.)?NatCode\.ofNat\s+"
                       r"(0x[0-9a-fA-F]+|[0-9]+)\s+([0-9]+)")


def tracked(root: Path) -> list[str]:
    """The repository's files, relative to root."""
    if (root / ".git").exists():
        out = subprocess.run(["git", "-C", str(root), "ls-files", "-z"], capture_output=True,
                             check=True).stdout
        return sorted(p for p in out.decode().split("\0") if p)
    found = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if not d.startswith(".") and d != "__pycache__")
        for f in filenames:
            found.append(str((Path(dirpath) / f).relative_to(root)))
    return sorted(found)


def literals(path: str, text: str) -> list[bytes]:
    """The runtime literals a Lean file binds; raises SchemaError on a literal it cannot read."""
    found = []
    spans = []
    for m in HEX_DEF.finditer(text):
        if len(m.group(2)) % 2:
            raise SchemaError(f"{path}: {m.group(1)} has an odd number of hex digits")
        found.append(bytes.fromhex(m.group(2)))
        spans.append(m.start())
    for m in LIST_DEF.finditer(text):
        # A quotation whose items are all antiquotation splices binds no literal of its own.
        if SPLICE.fullmatch(m.group(2).strip()):
            spans.append(m.start())
            continue
        items = [i.strip() for i in m.group(2).split(",") if i.strip()]
        try:
            values = [int(i, 0) for i in items]
        except ValueError as e:
            raise SchemaError(f"{path}: {m.group(1)} is not a list of numbers: {e}") from e
        if any(not 0 <= v < 256 for v in values):
            raise SchemaError(f"{path}: {m.group(1)} holds a value that is not a byte")
        found.append(bytes(values))
        spans.append(m.start())
    for m in NAT_DEF.finditer(text):
        n = int(m.group(1), 0)
        sizes = {int(a or b) for a, b in NAT_SIZE.findall(text)}
        if len(sizes) > 1:
            raise SchemaError(f"{path}: runtimeNat has sizes {sorted(sizes)}")
        size = sizes.pop() if sizes else (n.bit_length() + 7) // 8
        found.append(n.to_bytes(size, "big"))
        spans.append(m.start())
    for m in OFNAT_DEF.finditer(text):
        found.append(int(m.group(1), 0).to_bytes(int(m.group(2)), "big"))
        spans.append(m.start())
    for m in ANY_DEF.finditer(text):
        # A definition whose value starts like a literal must have been read above.
        if m.group(3) in '"[0123456789' and m.start() not in spans:
            raise SchemaError(f"{path}: cannot read the literal of {m.group(1)}")
        if m.group(1) == "runtime" and "NatCode.ofNat" in text[m.end() - 1:m.end() + 80] \
                and m.start() not in spans:
            raise SchemaError(f"{path}: cannot read the literal of runtime")
    return found


def inventory(root: Path) -> dict[str, tuple[bytes, list[str]]]:
    """sha256 -> (bytes, sorted paths that bind them)."""
    found: dict[str, set[str]] = defaultdict(set)
    code: dict[str, bytes] = {}
    for path in tracked(root):
        if path.startswith(EXCLUDED):
            continue
        if Path(path).name == "bytecode.hex":
            text = (root / path).read_text().strip()
            if not re.fullmatch(r"(?:[0-9a-fA-F]{2})+", text):
                raise SchemaError(f"{path}: not one line of hex bytes")
            blobs = [bytes.fromhex(text)]
        elif path.endswith(".lean"):
            blobs = literals(path, (root / path).read_text(errors="replace"))
        else:
            continue
        for b in blobs:
            if not b:
                raise SchemaError(f"{path}: an empty runtime literal")
            digest = hashlib.sha256(b).hexdigest()
            code[digest] = b
            found[digest].add(path)
    return {d: (code[d], sorted(found[d])) for d in sorted(found)}


def problems(inv: dict[str, tuple[bytes, list[str]]], manifest: RuntimeSet) -> list[str]:
    """Why the manifest is not bound to the inventory, or [] when it is."""
    found = []
    seen: dict[str, RuntimeCode] = {}
    for r in manifest.runtimes:
        name = r.sha256[:16]
        if r.sha256 in seen:
            found.append(f"{name} is listed twice")
        seen[r.sha256] = r
        b = bytes.fromhex(r.hex)
        if hashlib.sha256(b).hexdigest() != r.sha256 or len(b) != r.bytes:
            found.append(f"{name}: its hex is not {r.bytes} bytes of that digest")
        if not r.sources:
            found.append(f"{name} has no source")
        if len(set(r.sources)) != len(r.sources) or r.sources != sorted(r.sources):
            found.append(f"{name}: sources must be sorted and distinct")
        if CORPUS in r.sources:
            found.append(f"{name}: source {CORPUS!r} is not a repository file; only checked-in "
                         f"files that bind a runtime are sources")
        paths = [s for s in r.sources if s != CORPUS]
        if any(not s.strip() or s.startswith("/") or ".." in Path(s).parts for s in paths):
            found.append(f"{name}: a source is not a repository path")
        if r.sha256 not in inv:
            found.append(f"{name}: no repository file binds it, so it has no repository source "
                         f"(its sources {r.sources} are not files that bind it)")
        elif paths != inv[r.sha256][1]:
            found.append(f"{name}: the manifest names {paths}, the repository binds it in "
                         f"{inv[r.sha256][1]}")
    for digest, (_, paths) in inv.items():
        if digest not in seen:
            found.append(f"{digest[:16]} is bound in {paths[0]} (and {len(paths) - 1} more) "
                         f"but missing from the manifest")
    return found


def control(inv: dict[str, tuple[bytes, list[str]]], manifest: RuntimeSet) -> list[str]:
    """Each manifest without one inventory runtime must be refused; the names of those that
    were not."""
    missed = []
    for digest in inv:
        dropped = replace(manifest, runtimes=[r for r in manifest.runtimes if r.sha256 != digest])
        if not any("missing from the manifest" in p for p in problems(inv, dropped)):
            missed.append(digest)
    return missed


def main(argv: list[str]) -> int:
    if not argv or len(argv) > 3:
        print(__doc__, file=sys.stderr)
        return 2
    root = Path(argv[0])
    inv = inventory(root)
    if argv[1:] == ["--list"]:
        for digest, (b, paths) in inv.items():
            print(digest, len(b), " ".join(paths))
        return 0
    manifest = load_json(RuntimeSet, argv[1])
    if not inv:
        print("inventory: the repository binds no runtime: the check would test nothing",
              file=sys.stderr)
        return 1
    if argv[2:] == ["--control"]:
        if problems(inv, manifest):
            print("inventory: the manifest itself is not bound; run the check first",
                  file=sys.stderr)
            return 1
        missed = control(inv, manifest)
        for digest in missed:
            print(f"inventory: dropping {digest[:16]} was not refused", file=sys.stderr)
        if not missed:
            print(f"inventory: control ok: each of the {len(inv)} omissions is refused")
        return 1 if missed else 0
    if argv[2:]:
        print(__doc__, file=sys.stderr)
        return 2
    found = problems(inv, manifest)
    for p in found:
        print(f"inventory: {p}", file=sys.stderr)
    if not found:
        print(f"inventory: ok: {len(manifest.runtimes)} runtimes, each bound in the repository "
              f"by the files it lists")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
