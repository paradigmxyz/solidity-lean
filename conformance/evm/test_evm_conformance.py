"""Run the selected execution-spec-tests cases through EthLib's own runners.

Run from an EthLib checkout whose Python bindings are built (uv sync), with:

  CONFORMANCE_ETHLIB   the checkout
  CONFORMANCE_CASES    a cases file from select_cases.py
  CONFORMANCE_TIER     the tier's name, recorded with each case
  ETHLIB_ARCHIVES      the archive cache of EthLib's scripts/fetch_archives.py

Each case runs EthLib's runner for its format unchanged (bindings/python/tests/parity/runners.py):
a state test runs the transaction with ethlib.execution.transactions.run and compares the state
root, the logs hash, the gas used and the status with the fixture's. A case listed in
out-of-scope.toml must fail (strict xfail), so an entry that starts passing fails the run.
"""

import os
import sys
from pathlib import Path

import pytest

ETHLIB = Path(os.environ["CONFORMANCE_ETHLIB"]).resolve()
CASES_FILE = Path(os.environ["CONFORMANCE_CASES"]).resolve()
TIER = os.environ.get("CONFORMANCE_TIER", "unnamed")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ETHLIB / "bindings/python/tests"))
sys.path.insert(0, str(HERE))

import archives  # noqa: E402
from conformance_schema import CaseRow, OutOfScopeList, Pins, load_jsonl, load_toml  # noqa: E402
from parity import catalogue, runners  # noqa: E402

PINS = load_toml(Pins, HERE / "pins.toml")
if archives.CACHE is None:
    raise pytest.UsageError("set ETHLIB_ARCHIVES: the conformance run never skips its cases")
ROWS = load_jsonl(CaseRow, CASES_FILE)
if not ROWS:
    raise pytest.UsageError(f"{CASES_FILE} selects no case")
CASES = [catalogue.Case("execution-spec-tests", "", r.fork, r.format, r.id, r.path) for r in ROWS]
OUT_OF_SCOPE = {e.id: e for e in load_toml(OutOfScopeList, HERE / "out-of-scope.toml").case}
for entry in OUT_OF_SCOPE.values():
    if not (entry.reason.strip() and entry.source.strip()):
        raise pytest.UsageError(f"out-of-scope entry {entry.id} needs a reason and a source")
for case in CASES:
    if runners.runner(case) is None:
        raise pytest.UsageError(f"EthLib has no runner for {case.group} at {case.fork}: {case.id}")
# Unpack only the directories the selected cases read (fixtures/<format dir>/for_<fork>).
ROOT = archives.unpack(PINS.fixtures.archive,
                       *sorted({"/".join(c.path.split("/")[:3]) for c in CASES}))


@pytest.mark.parametrize("case", CASES, ids=lambda c: c.id)
def test_case(case, request, record_property) -> None:
    record_property("case_id", case.id)
    record_property("fork", case.fork)
    record_property("format", case.group)
    record_property("tier", TIER)
    if (entry := OUT_OF_SCOPE.get(case.id)) is not None:
        record_property("out_of_scope", entry.reason)
        request.applymarker(pytest.mark.xfail(strict=True, reason=entry.reason))
    runners.runner(case)(ROOT, case)


def test_out_of_scope_entries_are_selected() -> None:
    """An out-of-scope entry names a case of this run's fork, or no run would check it."""
    forks = {c.fork for c in CASES}
    selected = {c.id for c in CASES}
    stale = [i for i, e in OUT_OF_SCOPE.items() if e.fork in forks and i not in selected
             and TIER == (e.tier or TIER)]
    assert stale == []
