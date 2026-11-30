"""Check that a control run failed for its mutation, not for another reason.

    python3 check_control.py SUMMARY.json EXPECT

SUMMARY.json is summarize.py's output for the control run; EXPECT lists, one per line, case ids
that must be among its failures ('#' starts a comment). The run must also have passed cases, so
a control that broke everything (a build or import error) does not count as biting.
"""

import json
import sys
from pathlib import Path


def main() -> int:
    summary = json.loads(Path(sys.argv[1]).read_text())
    expect = [line.split("#", 1)[0].strip() for line in Path(sys.argv[2]).read_text().splitlines()]
    expect = [e for e in expect if e]
    failed = sum(c.get("failed", 0) for c in summary["counts"].values())
    passed = sum(c.get("passed", 0) for c in summary["counts"].values())
    text = "\n".join(summary["failures"])
    missing = [e for e in expect if e not in text]
    problems = []
    if failed == 0:
        problems.append("the control failed no case")
    if passed == 0:
        problems.append("the control passed no case: it broke the run, not the model")
    if not expect:
        problems.append("the expect file names no case")
    if missing:
        problems.append(f"expected failures that did not fail: {missing}")
    for p in problems:
        print(f"check_control: {p}", file=sys.stderr)
    if not problems:
        print(f"check_control: ok: {failed} failed, {passed} passed, all {len(expect)} expected failures among them")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
