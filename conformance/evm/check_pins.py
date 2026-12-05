"""Check the pins the conformance job relies on, and print EthLib's revision.

    python3 conformance/evm/check_pins.py REPO [ETHLIB_CHECKOUT]

REPO is this repository. Without ETHLIB_CHECKOUT it checks that lakefile.lean requires EthLib at
the revision lake-manifest.json resolved, and prints that revision. With it, it also checks that
the checkout is at that revision, builds with this repository's toolchain, and pins the same
fixtures archive as pins.toml. Any difference exits 1 with what differs.
"""

import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conformance_schema import (  # noqa: E402
    EthLibSources,
    LakeManifest,
    Pins,
    SchemaError,
    load_json,
    load_toml,
)


def fail(message: str) -> None:
    print(f"check_pins: {message}", file=sys.stderr)
    sys.exit(1)


def git(checkout: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(checkout), *args], capture_output=True, text=True,
                          check=True).stdout.strip()


def main() -> None:
    if len(sys.argv) not in (2, 3):
        fail("usage: check_pins.py REPO [ETHLIB_CHECKOUT]")
    repo = Path(sys.argv[1])
    try:
        pins = load_toml(Pins, repo / "conformance/evm/pins.toml")
        manifest = load_json(LakeManifest, repo / "lake-manifest.json")
    except SchemaError as e:
        fail(str(e))
    ethlib = [p for p in manifest.packages if p.name == "EthLib"]
    if not ethlib:
        fail("lake-manifest.json has no package EthLib")
    rev = ethlib[0].rev or ""
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        fail(f"EthLib's manifest revision {rev!r} is not a commit")
    lakefile = (repo / "lakefile.lean").read_text()
    m = re.search(r'require EthLib from git\s+"[^"]+"\s*@\s*"([0-9a-f]{40})"', lakefile)
    if not m:
        fail("lakefile.lean does not require EthLib at a commit")
    if m.group(1) != rev:
        fail(f"lakefile.lean pins EthLib at {m.group(1)}, lake-manifest.json at {rev}")
    toolchain = (repo / "lean-toolchain").read_text().strip()
    if toolchain != pins.toolchain.lean:
        fail(f"lean-toolchain is {toolchain}, pins.toml says {pins.toolchain.lean}")
    if len(sys.argv) == 3:
        checkout = Path(sys.argv[2])
        head = git(checkout, "rev-parse", "HEAD")
        if head != rev:
            fail(f"the EthLib checkout is at {head}, the manifest at {rev}")
        if dirty := git(checkout, "status", "--porcelain", "--untracked-files=no"):
            fail(f"the EthLib checkout has changes:\n{dirty}")
        theirs = (checkout / "lean-toolchain").read_text().strip()
        if theirs != toolchain:
            fail(f"EthLib builds with {theirs}, the proofs with {toolchain}")
        try:
            sources = load_toml(EthLibSources, checkout / "tests/sources.toml")
        except SchemaError as e:
            fail(str(e))
        archive = sources.archives.get(pins.fixtures.archive)
        if archive is None:
            fail(f"EthLib's tests/sources.toml has no archive {pins.fixtures.archive!r}")
        for key, theirs_value, ours in (("url", archive.url, pins.fixtures.url),
                                        ("size", archive.size, pins.fixtures.size),
                                        ("sha256", archive.sha256, pins.fixtures.sha256)):
            if theirs_value != ours:
                fail(f"fixtures {key}: EthLib pins {theirs_value!r}, pins.toml {ours!r}")
    print(rev)


if __name__ == "__main__":
    main()
