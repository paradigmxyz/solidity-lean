"""Unpack parts of the pinned fixtures archive through EthLib's fetcher, and print its root.

    python unpack.py ETHLIB_CHECKOUT PATH...

Run with the checkout's Python (its .venv) and ETHLIB_ARCHIVES set. The fetcher downloads the
archive if needed and checks its size and sha256 against EthLib's tests/sources.toml, which
check_pins.py has compared with pins.toml.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ethlib = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(ethlib / "bindings/python/tests"))
sys.path.insert(0, str(HERE))
import archives  # noqa: E402
from conformance_schema import Pins, load_toml  # noqa: E402

pins = load_toml(Pins, HERE / "pins.toml")
if archives.CACHE is None:
    sys.exit("unpack: set ETHLIB_ARCHIVES")
print(archives.unpack(pins.fixtures.archive, *sys.argv[2:]))
