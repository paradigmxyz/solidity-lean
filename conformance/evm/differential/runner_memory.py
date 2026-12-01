"""Record the machine's memory and swap and the memory limits of this process's cgroups, as JSON.

    python3 runner_memory.py OUT.json

Writes MemTotal and SwapTotal from /proc/meminfo, and for this process's cgroup (v2) and each of
its ancestors: memory.max, memory.swap.max and memory.peak ("absent" where the kernel or the
cgroup does not have the file). The workflow runs it at the end of the job, after swapoff -a,
so the record says what memory and swap the run had.
"""

import sys
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from conformance_schema import dump_json  # noqa: E402


@dataclass(frozen=True)
class Cgroup:
    path: str
    memory_max: str
    memory_swap_max: str
    memory_peak: str


@dataclass(frozen=True)
class RunnerMemory:
    mem_total_kb: int
    swap_total_kb: int
    cgroups: list[Cgroup]


def meminfo(text: str, key: str) -> int:
    for line in text.splitlines():
        name, _, value = line.partition(":")
        if name == key:
            return int(value.split()[0])
    raise ValueError(f"/proc/meminfo has no {key}")


def read(path: Path) -> str:
    return path.read_text().strip() if path.exists() else "absent"


def main() -> int:
    info = Path("/proc/meminfo").read_text()
    own = [line.removeprefix("0::") for line in Path("/proc/self/cgroup").read_text().splitlines()
           if line.startswith("0::")]
    cgroups = []
    if own:
        rel = Path(own[0])
        for part in [rel, *rel.parents]:
            d = Path("/sys/fs/cgroup") / part.relative_to("/")
            cgroups.append(Cgroup(str(part), read(d / "memory.max"), read(d / "memory.swap.max"),
                                  read(d / "memory.peak")))
    record = RunnerMemory(meminfo(info, "MemTotal"), meminfo(info, "SwapTotal"), cgroups)
    Path(sys.argv[1]).write_text(dump_json(record))
    print(dump_json(record), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
