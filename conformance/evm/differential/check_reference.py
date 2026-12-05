"""Check the reference checkout against differential.toml's pin.

    python3 check_reference.py CONFIG.toml [EXECUTION_SPECS_CHECKOUT]

Prints the pinned commit. Fails (exit 1) when the pin is not the commit of the fixtures release that ../pins.toml pins,
when the checkout is at another commit or has changes, or when its virtual environment runs
another Python than the pin's.
"""

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import Pins, SchemaError, load_toml  # noqa: E402

from diff_schema import Config  # noqa: E402


def fail(message: str) -> None:
    print(f"check_reference: {message}", file=sys.stderr)
    sys.exit(1)


def run(*args: str) -> str:
    return subprocess.run(args, capture_output=True, text=True, check=True).stdout.strip()


def main() -> None:
    if len(sys.argv) not in (2, 3):
        fail("usage: check_reference.py CONFIG.toml [EXECUTION_SPECS_CHECKOUT]")
    try:
        config = load_toml(Config, sys.argv[1])
        pins = load_toml(Pins, HERE.parent / "pins.toml")
    except SchemaError as e:
        fail(str(e))
    pin = config.reference
    if (pin.repository, pin.commit) != (pins.fixtures.repository, pins.fixtures.commit):
        fail(f"the reference {pin.repository}@{pin.commit} is not the fixtures' "
             f"{pins.fixtures.repository}@{pins.fixtures.commit}")
    if len(sys.argv) == 2:
        print(pin.commit)
        return
    checkout = Path(sys.argv[2])
    head = run("git", "-C", str(checkout), "rev-parse", "HEAD")
    if head != pin.commit:
        fail(f"the reference checkout is at {head}, the pin at {pin.commit}")
    if dirty := run("git", "-C", str(checkout), "status", "--porcelain", "--untracked-files=no"):
        fail(f"the reference checkout has changes:\n{dirty}")
    version = run(str(checkout / ".venv/bin/python"), "-I", "-c",
                  "import sys; print('%d.%d' % sys.version_info[:2])")
    if version != pin.python:
        fail(f"the reference runs Python {version}, the pin {pin.python}")
    print(pin.commit)


if __name__ == "__main__":
    main()
