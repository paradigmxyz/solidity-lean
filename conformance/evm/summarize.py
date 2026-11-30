"""Count the outcomes of conformance runs per fork and format, and fail on any failure.

    python3 summarize.py OUT.json JUNIT.xml... [--expect CASES_FILE...]

Writes the Summary to OUT.json and its counts as a Markdown table to stdout (and to
$GITHUB_STEP_SUMMARY when set). Exits 1 when a case failed or errored, was skipped, passed
while listed out of scope, or when the reports do not hold exactly the cases of the cases files.
"""

import os
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conformance_schema import (  # noqa: E402
    CaseRow,
    Count,
    Failure,
    Summary,
    dump_json,
    load_jsonl,
    read_junit,
)


@dataclass
class Tally:
    passed: int = 0
    failed: int = 0
    out_of_scope: int = 0
    skipped: int = 0


def kind_of(result: str, message: str) -> str:
    if result == "failure":
        return "assertion" if message.startswith("AssertionError") else "exception"
    return {"error": "error", "skipped": "skipped"}.get(result, result)


def main() -> int:
    args = sys.argv[1:]
    if "--expect" in args:
        i = args.index("--expect")
        reports, expect = args[1:i], args[i + 1:]
    else:
        reports, expect = args[1:], []
    if not reports:
        print("usage: summarize.py OUT.json JUNIT.xml... [--expect CASES...]", file=sys.stderr)
        return 1
    tallies: dict[tuple[str, str], Tally] = {}
    failures: list[Failure] = []
    accounting: list[str] = []
    seen: Counter = Counter()
    for report in reports:
        for case in read_junit(report):
            if case.case_id is None:
                if case.result != "passed":
                    failures.append(Failure(case.name, "", "", "module", case.message[:500]))
                continue
            tally = tallies.setdefault((case.fork, case.format), Tally())
            seen[case.case_id] += 1
            if case.result == "passed":
                tally.passed += 1
            elif case.result == "xfail":
                tally.out_of_scope += 1
            else:
                if case.result == "skipped":
                    tally.skipped += 1
                else:
                    tally.failed += 1
                failures.append(Failure(case.case_id, case.fork, case.format,
                                        kind_of(case.result, case.message), case.message[:500]))
    wanted: Counter = Counter(row.id for path in expect for row in load_jsonl(CaseRow, path))
    if expect and seen != wanted:
        missing = sorted((wanted - seen).keys())[:5]
        extra = sorted((seen - wanted).keys())[:5]
        accounting.append(f"reports hold {sum(seen.values())} cases, the cases files "
                          f"{sum(wanted.values())}: missing {missing}, extra {extra}")
    if not tallies:
        accounting.append("the reports hold no case")
    counts = [Count(fork, fmt, t.passed + t.failed + t.out_of_scope + t.skipped, t.passed,
                    t.failed, t.out_of_scope, t.skipped) for (fork, fmt), t in sorted(tallies.items())]
    summary = Summary(counts, failures, accounting)
    Path(args[0]).write_text(dump_json(summary))
    print(render(summary))
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a") as out:
            out.write(render(summary))
    return 1 if failures or accounting else 0


def render(summary: Summary) -> str:
    lines = ["| fork | format | cases | passed | failed | out of scope | skipped |",
             "|---|---|---:|---:|---:|---:|---:|"]
    lines += [f"| {c.fork} | {c.format} | {c.cases} | {c.passed} | {c.failed} | "
              f"{c.out_of_scope} | {c.skipped} |" for c in summary.counts]
    text = "\n".join(lines) + "\n"
    problems = summary.accounting + [f"{f.fork} {f.format} {f.id}: {f.kind}"
                                     for f in summary.failures]
    if problems:
        text += f"\n{len(problems)} failing:\n" + "\n".join(f"- {p}" for p in problems[:200]) + "\n"
    return text


if __name__ == "__main__":
    sys.exit(main())
