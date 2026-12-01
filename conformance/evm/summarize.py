"""Count the outcomes of a conformance run per fork and format, and fail unless it is complete.

    python3 summarize.py OUT.json --cases CASES --stats CASES.stats.json \
        --out-of-scope out-of-scope.toml --minimums minimums.toml JUNIT.xml...

Writes the Summary to OUT.json and its counts as a Markdown table to stdout (and to
$GITHUB_STEP_SUMMARY when set), with a verdict for every fork and format. Skipped cases are
counted apart and never as passes. Exits 1 when a fork and format has no minimum in
minimums.toml, ran fewer cases than it, or skipped every case, when a case failed, errored or
was skipped, when a case failed as expected (xfail) without out-of-scope.toml listing it, when a state test lacks
fixture_check's verdict or passed while that verdict was not a match, when a check of the module
failed, or when the accounting is off: the reports must hold each case of CASES exactly once,
under the fork and format CASES gives it, and for every fork and format of the selection exactly
the number it selected, which is never 0, and no other fork or format.
"""

import argparse
import os
import sys
from collections import Counter
from dataclasses import dataclass, replace
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conformance_schema import (  # noqa: E402
    FIXTURE_FAILURES,
    CaseRow,
    Count,
    Failure,
    Minimums,
    OutOfScopeList,
    ReportCase,
    Selection,
    Summary,
    dump_json,
    load_json,
    load_jsonl,
    load_toml,
    read_junit,
)


@dataclass
class Tally:
    passed: int = 0
    failed: int = 0
    out_of_scope: int = 0
    skipped: int = 0
    # Results of another tier: kept out of every other count.
    wrong_tier: int = 0

    def total(self) -> int:
        return self.passed + self.failed + self.out_of_scope + self.skipped


def compared(case: ReportCase) -> bool:
    """Whether the case failed in the fixture's comparison: a state test whose runner raised an
    assertion (or pytest's Failed) and whose independent comparison, fixture_check, named the
    fields that differ. No other format has that evidence: EthLib's blockchain runner, for one,
    asserts on a block that does not decode before it compares anything."""
    return (case.format == "state_test" and case.raised in FIXTURE_FAILURES
            and case.verdict == "mismatch" and bool(case.mismatch))


def kind_of(case: ReportCase) -> tuple[str, list[str]]:
    """What a case that did not pass was. A skip or an error is that, whatever the verdict: the
    case did not run to its comparison. A failure (pytest's outcome "failure") is classed by
    fixture_check's recorded verdict, never by the message: mismatch (with the fields),
    unexplained (the fixture's result matched), check_error, or, for formats fixture_check does
    not cover, exception."""
    if case.result in ("skipped", "error"):
        return case.result, case.mismatch
    if case.verdict == "mismatch":
        # A mismatch is credited only when the runner itself failed in its comparison.
        return ("mismatch" if compared(case) else "exception"), case.mismatch
    if case.verdict == "match":
        return "unexplained", []
    if case.verdict == "error":
        return "check_error", []
    return "exception", []


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("reports", nargs="+", type=Path)
    parser.add_argument("--cases", type=Path, required=True)
    parser.add_argument("--stats", type=Path, required=True)
    parser.add_argument("--out-of-scope", type=Path, required=True)
    parser.add_argument("--minimums", type=Path, required=True)
    args = parser.parse_args()
    # An entry holds for its case at its fork and tier only.
    declared = {(e.id, e.fork, e.tier) for e in load_toml(OutOfScopeList, args.out_of_scope).case}
    rows = load_jsonl(CaseRow, args.cases)
    by_name = {f"test_case[{row.id}]": row for row in rows}
    selection = load_json(Selection, args.stats)
    tallies: dict[tuple[str, str], Tally] = {}
    failures: list[Failure] = []
    seen: Counter = Counter()
    wrong_tier: list[str] = []
    for report in args.reports:
        for case in read_junit(report):
            if case.case_id is None and case.result == "skipped" and (
                    row := by_name.get(case.name)) is not None:
                # A case skipped before its body ran records none of its properties; its name
                # still says which case it is, and the cases file gives its fork and format.
                # Only what the report left out is filled in: a tier, fork or format it did
                # record is kept, so a wrong-tier skip still counts as wrong-tier. read_junit
                # refuses a blank one, so an empty field here is a missing property.
                case = replace(case, case_id=row.id, fork=case.fork or row.fork,
                               format=case.format or row.format,
                               tier=case.tier or selection.tier)
            if case.case_id is None:
                if case.result != "passed":
                    failures.append(Failure(case.name, "", "", "module", case.message[:500],
                                            case.result))
                continue
            tally = tallies.setdefault((case.fork, case.format), Tally())
            if case.tier != selection.tier:
                # A result of another tier is not this run's, whatever it says: it covers
                # nothing (no pass, no run, not seen), and its row fails.
                wrong_tier.append(f"{case.case_id} ran under {case.tier!r}")
                tally.wrong_tier += 1
                failures.append(Failure(case.case_id, case.fork, case.format, "wrong_tier",
                                        f"ran under {case.tier!r}", case.result))
                continue
            seen[(case.case_id, case.fork, case.format)] += 1
            if case.result == "skipped":
                # Skipped is never passed or run, whatever else the case recorded.
                tally.skipped += 1
                failures.append(Failure(case.case_id, case.fork, case.format, "skipped",
                                        case.message[:500], case.result, case.mismatch))
            elif case.format == "state_test" and case.verdict is None:
                # Every state test carries fixture_check's verdict; one without it is unaccounted.
                tally.failed += 1
                failures.append(Failure(case.case_id, case.fork, case.format, "missing_verdict",
                                        case.message[:500], case.result))
            elif case.result == "passed" and case.verdict in (None, "match"):
                tally.passed += 1
            elif case.result == "passed":
                # EthLib's runner passed it, the independent comparison did not.
                tally.failed += 1
                failures.append(Failure(case.case_id, case.fork, case.format, "disagreement",
                                        case.verdict or "", case.result, case.mismatch))
            elif (case.result == "xfail" and (case.case_id, case.fork, selection.tier) in declared
                  and case.out_of_scope is not None and compared(case)):
                tally.out_of_scope += 1
            elif (case.result == "xfail" and (case.case_id, case.fork, selection.tier) in declared
                  and case.out_of_scope is not None):
                # Out of scope excuses only a failed comparison of the fixture, never an
                # operational error.
                tally.failed += 1
                failures.append(Failure(case.case_id, case.fork, case.format, "excused_error",
                                        f"raised {case.raised}: {case.message[:400]}",
                                        case.result, case.mismatch))
            elif case.result == "xfail":
                # Out of scope only by out-of-scope.toml, never by a marker alone.
                tally.failed += 1
                failures.append(Failure(case.case_id, case.fork, case.format,
                                        "undeclared_xfail", case.message[:500], case.result))
            else:
                if case.result == "skipped":
                    tally.skipped += 1
                else:
                    tally.failed += 1
                kind, fields = kind_of(case)
                failures.append(Failure(case.case_id, case.fork, case.format, kind,
                                        case.message[:500], case.result, fields))
    least = load_toml(Minimums, args.minimums).of(selection.tier)
    if wrong_tier:
        problems_tier = f"results not of the {selection.tier!r} tier: {sorted(wrong_tier)[:5]}"
    else:
        problems_tier = ""
    accounting = account(rows, selection, tallies, seen)
    if problems_tier:
        accounting.append(problems_tier)
    # One row, with its verdict, for every fork and format selected or reported.
    counts = []
    for pair in sorted({(r.fork, r.format) for r in selection.rows} | set(tallies)):
        t = tallies.get(pair, Tally())
        ran = t.total() - t.skipped
        minimum = least.get(pair, 0)
        name = f"{pair[0]} {pair[1]}"
        if pair not in least:
            accounting.append(f"{name}: minimums.toml has no {selection.tier} minimum")
        if t.total() and t.skipped == t.total():
            accounting.append(f"{name}: every case was skipped ({t.skipped})")
        if ran < minimum:
            accounting.append(f"{name}: ran {ran} cases, below the minimum {minimum} "
                              f"({t.skipped} skipped)")
        ok = (pair in least and ran >= minimum and t.failed == 0 and t.skipped == 0
              and t.wrong_tier == 0 and t.total() > 0)
        counts.append(Count(pair[0], pair[1], t.total(), t.passed, t.failed, t.out_of_scope,
                            t.skipped, ran, minimum, "pass" if ok else "fail",
                            wrong_tier=t.wrong_tier))
    if any(c.verdict != "pass" for c in counts) and not (failures or accounting):
        accounting.append("a row failed without a recorded reason")
    summary = Summary(counts, failures, accounting)
    args.out.write_text(dump_json(summary))
    print(render(summary))
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a") as out:
            out.write(render(summary))
    return 1 if failures or accounting else 0


def account(rows: list[CaseRow], selection: Selection, tallies: dict[tuple[str, str], Tally],
            seen: Counter) -> list[str]:
    """Every way the reports differ from the cases file and the selection."""
    problems = []
    # A case is its id with the fork and format it runs under: a result reported under another
    # fork or format is not that case's result, even when every total still balances.
    wanted = Counter((row.id, row.fork, row.format) for row in rows)
    if dup := sorted(i for i, n in Counter(row.id for row in rows).items() if n > 1)[:5]:
        problems.append(f"the cases file lists cases twice: {dup}")
    if dup := sorted(k[0] for k, n in seen.items() if n > 1)[:5]:
        problems.append(f"the reports hold cases twice: {dup}")
    want_at = {k[0]: k[1:] for k in wanted}
    if moved := sorted(f"{k[0]} reported as {k[1]} {k[2]}, selected as {' '.join(want_at[k[0]])}"
                       for k in seen if k[0] in want_at and k[1:] != want_at[k[0]])[:5]:
        problems.append(f"results under another fork or format: {moved}")
    if set(seen) != set(wanted):
        missing = sorted(k[0] for k in set(wanted) - set(seen))[:5]
        extra = sorted(k[0] for k in set(seen) - set(wanted))[:5]
        problems.append(f"reports hold {len(seen)} cases, the cases file {len(wanted)}: "
                        f"missing {missing}, extra {extra}")
    per_pair = Counter((row.fork, row.format) for row in rows)
    selected = {(r.fork, r.format): r.selected for r in selection.rows}
    if not selected:
        problems.append("the selection names no fork and format")
    for pair, n in sorted(selected.items()):
        name = f"{pair[0]} {pair[1]}"
        reported = tallies.get(pair, Tally()).total()
        if n == 0:
            problems.append(f"{name}: the selection kept no case")
        if per_pair[pair] != n:
            problems.append(f"{name}: the selection kept {n} cases, the cases file lists "
                            f"{per_pair[pair]}")
        if reported != n:
            problems.append(f"{name}: the selection kept {n} cases, the reports hold {reported}")
    for pair in sorted(set(tallies) | set(per_pair)):
        if pair not in selected:
            problems.append(f"{pair[0]} {pair[1]}: reported but not in the selection")
    return problems


def render(summary: Summary) -> str:
    header = ("| fork | format | cases | passed | failed | out of scope | skipped | wrong tier "
              "| ran / min | verdict |")
    lines = [header, "|---|---|---:|---:|---:|---:|---:|---:|---:|---|"]
    lines += [f"| {c.fork} | {c.format} | {c.cases} | {c.passed} | {c.failed} | "
              f"{c.out_of_scope} | {c.skipped} | {c.wrong_tier} | {c.ran} / {c.minimum} | "
              f"{c.verdict} |" for c in summary.counts]
    text = "\n".join(lines) + "\n"
    problems = summary.accounting + [f"{f.fork} {f.format} {f.id}: {f.kind}"
                                     for f in summary.failures]
    if problems:
        text += f"\n{len(problems)} failing:\n" + "\n".join(f"- {p}" for p in problems[:200]) + "\n"
    return text


if __name__ == "__main__":
    sys.exit(main())
