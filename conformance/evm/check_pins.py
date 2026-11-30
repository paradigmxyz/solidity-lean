"""Check the pins the conformance job relies on, and print EthLib's revision.

    python3 conformance/evm/check_pins.py REPO [ETHLIB_CHECKOUT]

REPO is this repository. Without ETHLIB_CHECKOUT it checks that lakefile.lean requires EthLib at
the revision lake-manifest.json resolved, and prints that revision. With it, it also checks that
the checkout is at that revision, builds with this repository's toolchain, and pins the same
fixtures archive as pins.toml. Any difference exits 1 with what differs.
"""

import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path


def fail(message: str) -> None:
    print(f"check_pins: {message}", file=sys.stderr)
    sys.exit(1)


def main() -> None:
    if len(sys.argv) not in (2, 3):
        fail("usage: check_pins.py REPO [ETHLIB_CHECKOUT]")
    repo = Path(sys.argv[1])
    pins = tomllib.loads((repo / "conformance/evm/pins.toml").read_text())
    manifest = json.loads((repo / "lake-manifest.json").read_text())
    (ethlib,) = [p for p in manifest["packages"] if p["name"] == "EthLib"] or [None]
    if ethlib is None:
        fail("lake-manifest.json has no package EthLib")
    rev = ethlib["rev"]
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        fail(f"EthLib's manifest revision {rev!r} is not a commit")
    lakefile = (repo / "lakefile.lean").read_text()
    m = re.search(r'require EthLib from git\s+"[^"]+"\s*@\s*"([0-9a-f]{40})"', lakefile)
    if not m:
        fail("lakefile.lean does not require EthLib at a commit")
    if m.group(1) != rev:
        fail(f"lakefile.lean pins EthLib at {m.group(1)}, lake-manifest.json at {rev}")
    toolchain = (repo / "lean-toolchain").read_text().strip()
    if toolchain != pins["toolchain"]["lean"]:
        fail(f"lean-toolchain is {toolchain}, pins.toml says {pins['toolchain']['lean']}")
    if len(sys.argv) == 3:
        checkout = Path(sys.argv[2])
        head = subprocess.run(["git", "-C", str(checkout), "rev-parse", "HEAD"],
                              capture_output=True, text=True, check=True).stdout.strip()
        if head != rev:
            fail(f"the EthLib checkout is at {head}, the manifest at {rev}")
        dirty = subprocess.run(["git", "-C", str(checkout), "status", "--porcelain",
                                "--untracked-files=no"], capture_output=True, text=True,
                               check=True).stdout.strip()
        if dirty:
            fail(f"the EthLib checkout has changes:\n{dirty}")
        theirs = (checkout / "lean-toolchain").read_text().strip()
        if theirs != toolchain:
            fail(f"EthLib builds with {theirs}, the proofs with {toolchain}")
        sources = tomllib.loads((checkout / "tests/sources.toml").read_text())
        archive = sources.get("archives", {}).get(pins["fixtures"]["archive"])
        if archive is None:
            fail(f"EthLib's tests/sources.toml has no archive {pins['fixtures']['archive']!r}")
        for key in ("url", "size", "sha256"):
            if archive[key] != pins["fixtures"][key]:
                fail(f"fixtures {key}: EthLib pins {archive[key]!r}, pins.toml {pins['fixtures'][key]!r}")
    print(rev)


if __name__ == "__main__":
    main()
