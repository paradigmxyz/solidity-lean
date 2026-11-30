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

For each state test it also records fixture_check.py's verdict, an independent comparison of
the fixture's expected result with EthLib's run: "match", "mismatch" with the fields that
differ, or "error" when that run raised something else. summarize.py credits a failure as
caught only with a mismatch, and fails a pass whose verdict is not a match.
"""

import os
import sys
from pathlib import Path

import pytest

ETHLIB = Path(os.environ["CONFORMANCE_ETHLIB"]).resolve()
CASES_FILE = Path(os.environ["CONFORMANCE_CASES"]).resolve()
TIER = os.environ.get("CONFORMANCE_TIER", "")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ETHLIB / "bindings/python/tests"))
sys.path.insert(0, str(HERE))

import archives  # noqa: E402
from conformance_schema import CaseRow, OutOfScopeList, Pins, load_jsonl, load_toml  # noqa: E402
from fixture_check import verdict  # noqa: E402
from parity import catalogue, runners  # noqa: E402
from transactions.test_inclusion_archive import names_in_block  # noqa: E402
from transactions.test_transactions import FORK_OF_NETWORK  # noqa: E402

PINS = load_toml(Pins, HERE / "pins.toml")
if not TIER:
    raise pytest.UsageError("set CONFORMANCE_TIER: out-of-scope entries hold for one tier")
if archives.CACHE is None:
    raise pytest.UsageError("set ETHLIB_ARCHIVES: the conformance run never skips its cases")
ROWS = load_jsonl(CaseRow, CASES_FILE)
if not ROWS:
    raise pytest.UsageError(f"{CASES_FILE} selects no case")
CASES = [catalogue.Case("execution-spec-tests", "", r.fork, r.format, r.id, r.path) for r in ROWS]
# An entry holds for one case at one fork and one tier, never for the same id elsewhere.
OUT_OF_SCOPE = {}
for entry in load_toml(OutOfScopeList, HERE / "out-of-scope.toml").case:
    if not (entry.reason.strip() and entry.source.strip()):
        raise pytest.UsageError(f"out-of-scope entry {entry.id} needs a reason and a source")
    key = (entry.id, entry.fork, entry.tier)
    if key in OUT_OF_SCOPE:
        raise pytest.UsageError(f"out-of-scope entry {key} is listed twice")
    OUT_OF_SCOPE[key] = entry
for case in CASES:
    # Only a state test has an independent comparison (fixture_check) to show that its failure
    # is the fixture's; EthLib's other runners can fail before they compare anything.
    if (case.id, case.fork, TIER) in OUT_OF_SCOPE and case.group != "state_test":
        raise pytest.UsageError(f"out of scope only for state tests: {case.group} {case.id}")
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
    if (entry := OUT_OF_SCOPE.get((case.id, case.fork, TIER))) is not None:
        record_property("out_of_scope", entry.reason)
        # Only a failed comparison of the fixture may be expected; any other error fails the case.
        request.applymarker(pytest.mark.xfail(strict=True, reason=entry.reason,
                                              raises=(AssertionError, pytest.fail.Exception)))
    if case.group == "state_test":
        try:
            fields = verdict(ROOT / case.path, case.id, case.fork, FORK_OF_NETWORK[case.fork],
                             names_in_block)
        except Exception as e:  # noqa: BLE001  (recorded, and the case then fails below)
            record_property("verdict", "error")
            record_property("mismatch", type(e).__name__)
        else:
            record_property("verdict", "mismatch" if fields else "match")
            record_property("mismatch", ",".join(fields))
    try:
        runners.runner(case)(ROOT, case)
    except BaseException as e:
        # What ended the runner: AssertionError or pytest's Failed (an expected error that did
        # not happen) for a failed comparison of the fixture, anything else for an operational
        # error. summarize.py reads it.
        record_property("raised", type(e).__name__)
        raise


def test_out_of_scope_entries_are_selected() -> None:
    """An entry of this tier and of a fork this run covers names a case it ran at that fork, or
    no run would check it."""
    forks = {c.fork for c in CASES}
    selected = {(c.id, c.fork) for c in CASES}
    stale = [k for k in OUT_OF_SCOPE if k[2] == TIER and k[1] in forks and k[:2] not in selected]
    assert stale == []
