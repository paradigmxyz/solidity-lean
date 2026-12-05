"""Run a step of the job under a finite memory cap with no swap, and record that it was.

    python3 admission.py run NAME OUTDIR -- CMD...    # inside a capped scope (capped.sh)
    python3 admission.py check OUTDIR --expect A,B,C  # the gate, after every step

run refuses to start the command unless its own cgroup v2 has a finite memory.max, a finite
memory.high below it (the kernel reclaims page cache there, so the peak keeps headroom under the
cap), a memory.swap.max of 0, and the machine has no swap (SwapTotal 0); any value it cannot read is a
refusal. It runs the command, then reads memory.peak and memory.events (oom, oom_kill), and writes
OUTDIR/NAME.json. It exits non-zero when the command failed, the scope saw an OOM kill, the peak
exceeded the cap, or anything was unreadable.

check loads every record and fails when the set is empty, an expected step has no record, a
record is not expected or is listed twice, a cap is unbounded or above MemTotal, swap is not 0,
an OOM kill happened, the peak exceeds the cap, or a step failed.

ADMISSION_CGROUP_ROOT, ADMISSION_MEMINFO and ADMISSION_SELF_CGROUP point it at fixture files in
tests.
"""

import argparse
import os
import subprocess
import sys
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conformance_schema import SchemaError, dump_json, load_json, schema  # noqa: E402


@schema(closed=True)
class Record:
    name: str
    cgroup: str
    mem_total: int
    swap_total: int
    memory_max: int
    memory_high: int
    memory_swap_max: int
    memory_peak: int
    oom: int
    oom_kill: int
    exit: int
    started: str
    ended: str


@dataclass(frozen=True)
class Events:
    oom: int
    oom_kill: int


class Refusal(Exception):
    """The scope is not bounded as required, or a value could not be read."""


def now() -> str:
    return datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def read(path: Path) -> str:
    try:
        return path.read_text().strip()
    except OSError as e:
        raise Refusal(f"cannot read {path}: {e.strerror}") from e


def integer(path: Path) -> int:
    value = read(path)
    if not value.isdigit():
        raise Refusal(f"{path} is {value!r}, not a finite byte count")
    return int(value)


def own_cgroup() -> str:
    source = Path(os.environ.get("ADMISSION_SELF_CGROUP", "/proc/self/cgroup"))
    for line in read(source).splitlines():
        if line.startswith("0::"):
            return line[3:] or "/"
    raise Refusal(f"{source} names no cgroup v2")


def meminfo(key: str) -> int:
    source = Path(os.environ.get("ADMISSION_MEMINFO", "/proc/meminfo"))
    for line in read(source).splitlines():
        name, _, rest = line.partition(":")
        if name == key:
            kb = rest.split()
            if len(kb) == 2 and kb[0].isdigit() and kb[1] == "kB":
                return int(kb[0]) * 1024
            raise Refusal(f"{source}: cannot read {key} from {line!r}")
    raise Refusal(f"{source} has no {key}")


def events(path: Path) -> Events:
    counts: dict[str, int] = {}
    for line in read(path).splitlines():
        key, _, value = line.partition(" ")
        if not value.strip().isdigit():
            raise Refusal(f"{path}: cannot read {line!r}")
        counts[key] = int(value)
    if "oom" not in counts or "oom_kill" not in counts:
        raise Refusal(f"{path} lacks oom or oom_kill")
    return Events(counts["oom"], counts["oom_kill"])


def run(name: str, out: Path, command: list[str]) -> int:
    root = Path(os.environ.get("ADMISSION_CGROUP_ROOT", "/sys/fs/cgroup"))
    started = now()
    try:
        cgroup = own_cgroup()
        directory = root / cgroup.lstrip("/")
        cap = integer(directory / "memory.max")
        high = integer(directory / "memory.high")
        swap_cap = integer(directory / "memory.swap.max")
        swap_total = meminfo("SwapTotal")
        mem_total = meminfo("MemTotal")
        if swap_cap != 0:
            raise Refusal(f"memory.swap.max is {swap_cap}, not 0")
        if swap_total != 0:
            raise Refusal(f"swap is on ({swap_total} bytes)")
        if cap > mem_total:
            raise Refusal(f"memory.max {cap} is above MemTotal {mem_total}")
        if not 0 < high < cap:
            raise Refusal(f"memory.high {high} is not below memory.max {cap}")
    except Refusal as e:
        print(f"admission: refused {name}: {e}", file=sys.stderr)
        return 97
    exit_code = subprocess.run(command, check=False).returncode
    try:
        peak = integer(directory / "memory.peak")
        counted = events(directory / "memory.events")
        swap_end = meminfo("SwapTotal")
    except Refusal as e:
        print(f"admission: {name}: {e}", file=sys.stderr)
        return 97
    record = Record(name, cgroup, mem_total, swap_end, cap, high, swap_cap, peak, counted.oom,
                    counted.oom_kill, exit_code, started, now())
    out.mkdir(parents=True, exist_ok=True)
    (out / f"{name}.json").write_text(dump_json(record))
    print(f"admission: {name}: cap {cap}, high {high}, peak {peak}, oom_kill {counted.oom_kill}, "
          f"swap {swap_end}, exit {exit_code}")
    if exit_code != 0:
        return exit_code
    problems = problems_of(record)
    for p in problems:
        print(f"admission: {name}: {p}", file=sys.stderr)
    return 1 if problems else 0


def problems_of(r: Record) -> list[str]:
    found = []
    if not 0 < r.memory_max <= r.mem_total:
        found.append(f"memory.max {r.memory_max} is not a cap within MemTotal {r.mem_total}")
    if not 0 < r.memory_high < r.memory_max:
        found.append(f"memory.high {r.memory_high} is not below memory.max {r.memory_max}")
    if r.memory_swap_max != 0 or r.swap_total != 0:
        found.append(f"swap allowed ({r.memory_swap_max}) or on ({r.swap_total})")
    if r.oom_kill or r.oom:
        found.append(f"OOM events: oom {r.oom}, oom_kill {r.oom_kill}")
    if r.memory_peak > r.memory_max:
        found.append(f"peak {r.memory_peak} above cap {r.memory_max}")
    if r.exit != 0:
        found.append(f"the step exited {r.exit}")
    return found


def check(out: Path, expect: list[str]) -> int:
    problems = []
    records: dict[str, Record] = {}
    files = sorted(out.glob("*.json")) if out.is_dir() else []
    if not files:
        problems.append(f"{out} holds no admission record")
    for path in files:
        try:
            r = load_json(Record, path)
        except (SchemaError, ValueError) as e:
            problems.append(f"{path.name}: {e}")
            continue
        if r.name in records or path.stem != r.name:
            problems.append(f"{path.name}: record {r.name!r} listed twice or misnamed")
        records[r.name] = r
        problems += [f"{r.name}: {p}" for p in problems_of(r)]
    if not expect:
        problems.append("--expect names no step")
    if missing := sorted(set(expect) - set(records)):
        problems.append(f"steps without a record: {missing}")
    if extra := sorted(set(records) - set(expect)):
        problems.append(f"records of no expected step: {extra}")
    for p in problems:
        print(f"admission: {p}", file=sys.stderr)
    if not problems:
        for r in records.values():
            print(f"admission: ok: {r.name}: cap {r.memory_max}, high {r.memory_high}, "
                  f"peak {r.memory_peak}, "
                  f"oom_kill {r.oom_kill}, swap {r.swap_total}")
    return 1 if problems else 0


def main(argv: list[str]) -> int:
    if argv[:1] == ["run"]:
        if "--" not in argv or len(argv) < 5:
            print("usage: admission.py run NAME OUTDIR -- CMD...", file=sys.stderr)
            return 2
        i = argv.index("--")
        name, out = argv[1], Path(argv[2])
        if i != 3 or not argv[i + 1:]:
            print("usage: admission.py run NAME OUTDIR -- CMD...", file=sys.stderr)
            return 2
        return run(name, out, argv[i + 1:])
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["check"])
    parser.add_argument("out", type=Path)
    parser.add_argument("--expect", required=True)
    args = parser.parse_args(argv)
    return check(args.out, [e for e in args.expect.split(",") if e])


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
