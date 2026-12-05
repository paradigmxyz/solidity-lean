"""Check that a control run failed for its mutation, not for another reason.

    python3 check_control.py SUMMARY.json EXPECT

SUMMARY.json is summarize.py's Summary of the control run; EXPECT lists, one per line, case ids
('#' starts a comment). The control bites only when the run is complete (its accounting holds:
every selected case of every fork and format reported once), every case it failed carries a
mismatch from fixture_check.py (its own comparison of the fixture's expected state root, logs
hash, gas, status or rejection with EthLib's run named the fields that differ), never another
kind of failure, every case of EXPECT is among those mismatches, some case passed (so a
mutation that broke the run does not count), and every row ran at least its minimum with
nothing skipped.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conformance_schema import Failure, Summary, load_json  # noqa: E402


def caught(f: Failure) -> bool:
    """A case the mutation was caught by: it ran to its comparison and failed there (pytest's
    outcome "failure", never a skip or an error), and fixture_check named the fields that differ."""
    return f.kind == "mismatch" and f.outcome == "failure" and bool(f.mismatch)


def main() -> int:
    summary = load_json(Summary, sys.argv[1])
    expect = [line.split("#", 1)[0].strip() for line in Path(sys.argv[2]).read_text().splitlines()]
    expect = [e for e in expect if e]
    passed = sum(c.passed for c in summary.counts)
    asserted = {f.id for f in summary.failures if caught(f)}
    other = sorted(f"{f.id}: {f.kind} ({f.outcome})" for f in summary.failures if not caught(f))
    problems = []
    if not summary.counts:
        problems.append("the control run has no rows")
    if short := [f"{c.fork} {c.format} ran {c.ran} < {c.minimum}" for c in summary.counts
                 if c.ran < c.minimum or c.minimum < 1]:
        problems.append(f"control rows below their minimum: {short}")
    if skipped := [f"{c.fork} {c.format} skipped {c.skipped}" for c in summary.counts if c.skipped]:
        problems.append(f"control rows with skipped cases: {skipped}")
    if wrong := [f"{c.fork} {c.format} {c.wrong_tier}" for c in summary.counts if c.wrong_tier]:
        problems.append(f"control rows with results of another tier: {wrong}")
    if summary.accounting:
        problems.append(f"the control run is incomplete: {summary.accounting[:5]}")
    if other:
        problems.append(f"cases failed without a fixture mismatch: {other[:5]}")
    if not asserted:
        problems.append("the control failed no case by a fixture mismatch")
    if passed == 0:
        problems.append("the control passed no case: it broke the run, not the model")
    if not expect:
        problems.append("the expect file names no case")
    if missing := [e for e in expect if e not in asserted]:
        problems.append(f"expected fixture mismatches that did not happen: {missing}")
    for p in problems:
        print(f"check_control: {p}", file=sys.stderr)
    if not problems:
        fields = sorted({x for f in summary.failures for x in f.mismatch})
        print(f"check_control: ok: {len(asserted)} fixture mismatches ({', '.join(fields)}), "
              f"{passed} passed, "
              f"all {len(expect)} expected failures among them")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
