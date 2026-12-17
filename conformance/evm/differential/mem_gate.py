"""The memory gate: every expected heavy step ran under a finite cap, without swap or OOM kills.

    python3 mem_gate.py RECORDS_DIR --expect NAME[,NAME...] [--out VERDICT.json]

Loads every RECORDS_DIR/*.json as a diff_schema.StepRecord (a record that does not decode is a
failure) and fails (exit 1) when the set is empty, an expected step has no record, a record
names a step twice, or any record: did not start, has problems, exited non-zero, has a cap that
is not a finite integer or is above MemTotal, a memory.swap.max or SwapTotal that is not 0,
any OOM event (oom > 0 or oom_kill > 0, or either unreadable), or a memory.peak above its cap or
unreadable.
"""

import argparse
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import SchemaError, dump_json, load_json  # noqa: E402

from diff_schema import GateVerdict, StepRecord  # noqa: E402


def check(r: StepRecord) -> list[str]:
    name = r.step
    found = [f"{name}: {p}" for p in r.problems]
    if not r.started:
        found.append(f"{name}: never started")
    if r.exit_code != 0:
        found.append(f"{name}: exited {r.exit_code}")
    if not r.memory_max.isdigit() or int(r.memory_max) == 0:
        found.append(f"{name}: cap {r.memory_max!r} is not finite")
    elif not r.mem_total_kb.isdigit():
        found.append(f"{name}: MemTotal {r.mem_total_kb!r} unreadable")
    elif int(r.memory_max) > int(r.mem_total_kb) * 1024:
        found.append(f"{name}: cap {r.memory_max} is above MemTotal "
                     f"{int(r.mem_total_kb) * 1024}")
    if not r.memory_high.isdigit() or not (
            r.memory_max.isdigit() and 0 < int(r.memory_high) < int(r.memory_max)):
        found.append(f"{name}: memory.high {r.memory_high!r} is not below its cap {r.memory_max!r}")
    if r.memory_swap_max != "0":
        found.append(f"{name}: memory.swap.max {r.memory_swap_max!r}, not 0")
    if r.swap_total_kb != "0":
        found.append(f"{name}: SwapTotal {r.swap_total_kb!r}, not 0")
    if not r.oom.isdigit() or int(r.oom) > 0:
        found.append(f"{name}: oom {r.oom!r}")
    if not r.oom_kill.isdigit() or int(r.oom_kill) > 0:
        found.append(f"{name}: oom_kill {r.oom_kill!r}")
    if not r.memory_peak.isdigit():
        found.append(f"{name}: memory.peak {r.memory_peak!r} unreadable")
    elif r.memory_max.isdigit() and int(r.memory_peak) > int(r.memory_max):
        found.append(f"{name}: peak {r.memory_peak} above its cap {r.memory_max}")
    return found


def gate(records: dict[str, StepRecord], expected: list[str], unreadable: list[str]) -> list[str]:
    found = list(unreadable)
    if not records and not unreadable:
        found.append("no records: the gate checked nothing")
    if not expected:
        found.append("no expected steps")
    for name in expected:
        if name not in records:
            found.append(f"{name}: no record")
    for r in records.values():
        found.extend(check(r))
    return found


def load(directory: Path) -> tuple[dict[str, StepRecord], list[str]]:
    records: dict[str, StepRecord] = {}
    bad = []
    for path in sorted(directory.glob("*.json")) if directory.is_dir() else []:
        try:
            r = load_json(StepRecord, path)
        except (SchemaError, ValueError) as e:
            bad.append(f"{path.name}: does not decode: {e}")
            continue
        if r.step in records:
            bad.append(f"{r.step}: two records")
        records[r.step] = r
    return records, bad


def main(argv: list[str]) -> int:
    p = argparse.ArgumentParser()
    p.add_argument("records")
    p.add_argument("--expect", required=True)
    p.add_argument("--out")
    a = p.parse_args(argv)
    expected = [e for e in a.expect.split(",") if e]
    records, bad = load(Path(a.records))
    problems = gate(records, expected, bad)
    for r in records.values():
        print(f"mem_gate: {r.step}: cap {r.memory_max} high {r.memory_high} peak {r.memory_peak} oom {r.oom} "
              f"oom_kill {r.oom_kill} swap.max {r.memory_swap_max} SwapTotal {r.swap_total_kb} "
              f"MemTotal {r.mem_total_kb} kB exit {r.exit_code}")
    for problem in problems:
        print(f"mem_gate: {problem}", file=sys.stderr)
    verdict = GateVerdict(expected=expected, records=sorted(records), problems=problems,
                          verdict="fail" if problems else "pass")
    if a.out:
        Path(a.out).write_text(dump_json(verdict))
    if not problems:
        print(f"mem_gate: ok: {len(records)} records, every expected step capped without swap "
              f"or OOM kills")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
