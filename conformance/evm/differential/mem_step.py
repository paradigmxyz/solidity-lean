"""Run one heavy step under a finite memory cap without swap, and record what it used.

    python3 mem_step.py --step NAME --record OUT.json -- COMMAND...

Run it inside a transient systemd scope that sets the cap (scoped.sh does):

    sudo -E systemd-run --scope -p MemoryMax=CAP -p MemorySwapMax=0 ... -- python3 mem_step.py ...

Before it starts COMMAND it reads its own cgroup (v2) from /proc/self/cgroup and refuses to start
unless memory.max is a finite integer, memory.swap.max is 0 and /proc/meminfo's SwapTotal is 0;
any value it cannot read is a refusal too. Then it runs COMMAND and reads the cgroup's
memory.peak and memory.events (oom, oom_kill). It writes one record (diff_schema.StepRecord) and
exits non-zero when it refused, when COMMAND failed, on any OOM event (oom > 0, even without a
kill, or oom_kill > 0), or when a value after
the run was unreadable. The roots are DIFF_CGROUP_ROOT (default /sys/fs/cgroup) and
DIFF_PROC_ROOT (default /proc), so tests can use fixture trees.
"""

import argparse
import os
import subprocess
import sys
from datetime import UTC, datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import dump_json  # noqa: E402

from diff_schema import StepRecord  # noqa: E402

UNREADABLE = "unreadable"


def roots() -> tuple[Path, Path]:
    return (Path(os.environ.get("DIFF_CGROUP_ROOT", "/sys/fs/cgroup")),
            Path(os.environ.get("DIFF_PROC_ROOT", "/proc")))


def read(path: Path) -> str:
    try:
        return path.read_text().strip()
    except OSError:
        return UNREADABLE


def own_cgroup(proc: Path) -> str:
    """This process's cgroup v2 path, or UNREADABLE."""
    lines = [line.removeprefix("0::") for line in read(proc / "self/cgroup").splitlines()
             if line.startswith("0::")]
    return lines[0] if len(lines) == 1 and lines[0].startswith("/") else UNREADABLE


def meminfo(proc: Path, key: str) -> str:
    """The value of key in /proc/meminfo, in kB, or UNREADABLE."""
    for line in read(proc / "meminfo").splitlines():
        name, _, rest = line.partition(":")
        if name == key and rest.split() and rest.split()[0].isdigit():
            return rest.split()[0]
    return UNREADABLE


def events(text: str, key: str) -> str:
    for line in text.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == key and parts[1].isdigit():
            return parts[1]
    return UNREADABLE


def admission(cap: str, high: str, swap_max: str, swap_total: str, mem_total: str,
              cgroup: str) -> list[str]:
    """Why the step must not start, or []."""
    found = []
    if cgroup == UNREADABLE:
        found.append("own cgroup unreadable")
    if not cap.isdigit() or int(cap) == 0:
        found.append(f"memory.max is {cap!r}, not a finite cap")
    elif not high.isdigit() or not 0 < int(high) < int(cap):
        # The kernel reclaims page cache at memory.high, so the peak keeps headroom under the cap.
        found.append(f"memory.high is {high!r}, not a finite value below memory.max {cap}")
    if swap_max != "0":
        found.append(f"memory.swap.max is {swap_max!r}, not 0")
    if swap_total != "0":
        found.append(f"SwapTotal is {swap_total!r} kB, not 0")
    if not mem_total.isdigit():
        found.append(f"MemTotal is {mem_total!r}")
    return found


def now() -> str:
    return datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def main(argv: list[str]) -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--step", required=True)
    p.add_argument("--record", required=True)
    p.add_argument("command", nargs=argparse.REMAINDER)
    a = p.parse_args(argv)
    command = a.command[1:] if a.command[:1] == ["--"] else a.command
    if not command:
        p.error("give the command after --")
    cg_root, proc = roots()
    cgroup = own_cgroup(proc)
    d = cg_root / cgroup.lstrip("/") if cgroup != UNREADABLE else cg_root / "unreadable"
    cap, swap_max = read(d / "memory.max"), read(d / "memory.swap.max")
    high = read(d / "memory.high")
    swap_total, mem_total = meminfo(proc, "SwapTotal"), meminfo(proc, "MemTotal")
    problems = admission(cap, high, swap_max, swap_total, mem_total, cgroup)
    started, code, peak, oom, oom_kill = False, -1, UNREADABLE, UNREADABLE, UNREADABLE
    begun = now()
    if not problems:
        started = True
        code = subprocess.run(command, check=False).returncode
        peak = read(d / "memory.peak")
        ev = read(d / "memory.events")
        oom, oom_kill = events(ev, "oom"), events(ev, "oom_kill")
        if code != 0:
            problems.append(f"the command exited {code}")
        for name, value in (("memory.peak", peak), ("oom", oom), ("oom_kill", oom_kill)):
            if not value.isdigit():
                problems.append(f"{name} is {value!r} after the run")
        if oom.isdigit() and int(oom) > 0:
            problems.append(f"oom is {oom}: the step hit its cap")
        if oom_kill.isdigit() and int(oom_kill) > 0:
            problems.append(f"oom_kill is {oom_kill}: the cap killed a process")
    record = StepRecord(step=a.step, command=command, cgroup=cgroup, memory_max=cap,
                        memory_high=high, memory_swap_max=swap_max, swap_total_kb=swap_total,
                        mem_total_kb=mem_total, started=started, exit_code=code,
                        memory_peak=peak, oom=oom, oom_kill=oom_kill, problems=problems,
                        began=begun, ended=now())
    Path(a.record).parent.mkdir(parents=True, exist_ok=True)
    Path(a.record).write_text(dump_json(record))
    for problem in problems:
        print(f"mem_step {a.step}: {problem}", file=sys.stderr)
    print(f"mem_step {a.step}: cap {cap} high {high} swap.max {swap_max} SwapTotal {swap_total} "
          f"peak {peak} oom {oom} oom_kill {oom_kill} exit {code}", file=sys.stderr)
    if problems:
        return code if code > 0 else 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
