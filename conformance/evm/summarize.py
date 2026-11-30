"""Count the outcomes of conformance runs per fork and format, and fail on any failure.

    python3 summarize.py OUT.json JUNIT.xml... [--expect CASES_FILE...]

Writes the counts as JSON to OUT.json and as a Markdown table to stdout (and to
$GITHUB_STEP_SUMMARY when set). Exits 1 when a case failed or errored, was skipped, passed
while listed out of scope, or when the reports do not hold exactly the cases of the cases files.
"""

import json
import os
import sys
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from pathlib import Path


def outcome(case: ET.Element) -> str:
    for child in case:
        if child.tag in ("failure", "error"):
            # A strict xfail that passed is reported as a failure: [XPASS(strict)].
            return "failed"
        if child.tag == "skipped":
            return "out_of_scope" if child.get("type") == "pytest.xfail" else "skipped"
    return "passed"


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
    counts: dict[tuple[str, str], Counter] = defaultdict(Counter)
    failures, seen = [], Counter()
    for report in reports:
        for case in ET.parse(report).getroot().iter("testcase"):
            props = {p.get("name"): p.get("value") for p in case.iter("property")}
            name = case.get("name", "")
            if "fork" not in props:
                # The module's own checks, such as the out-of-scope entries.
                result = outcome(case)
                if result != "passed":
                    failures.append(f"{name}: {result}")
                continue
            result = outcome(case)
            counts[(props["fork"], props["format"])][result] += 1
            seen[name.split("[", 1)[1][:-1] if "[" in name else name] += 1
            if result in ("failed", "skipped"):
                failures.append(f"{props['fork']} {props['format']} {name}: {result}")
    wanted = Counter()
    for path in expect:
        for line in Path(path).read_text().splitlines():
            if line.strip():
                wanted[json.loads(line)["id"]] += 1
    if expect and seen != wanted:
        missing = sorted((wanted - seen).keys())[:5]
        extra = sorted((seen - wanted).keys())[:5]
        failures.append(f"reports hold {sum(seen.values())} cases, the cases files "
                        f"{sum(wanted.values())}: missing {missing}, extra {extra}")
    table = ["| fork | format | cases | passed | failed | out of scope | skipped |",
             "|---|---|---:|---:|---:|---:|---:|"]
    data = {}
    for (fork, fmt), c in sorted(counts.items()):
        total = sum(c.values())
        data[f"{fork} {fmt}"] = {"cases": total, **c}
        table.append(f"| {fork} | {fmt} | {total} | {c['passed']} | {c['failed']} | "
                     f"{c['out_of_scope']} | {c['skipped']} |")
    if not counts:
        failures.append("the reports hold no case")
    Path(args[0]).write_text(json.dumps({"counts": data, "failures": failures}, indent=1) + "\n")
    text = "\n".join(table) + "\n"
    if failures:
        text += f"\n{len(failures)} failing:\n" + "\n".join(f"- {f}" for f in failures[:200]) + "\n"
    print(text)
    if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(summary, "a") as out:
            out.write(text)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
