#!/usr/bin/env bash
# Record the resource admission of the machine a run uses, as JSON, and fail when it is unbounded.
#
#   conformance/evm/record_admission.sh start OUT.json   # after swapoff, before the run
#   conformance/evm/record_admission.sh end OUT.json     # after the run: adds the peak
#
# It reads the job's cgroup v2 (memory.max, memory.swap.max, memory.peak) and /proc/meminfo
# (MemTotal, SwapTotal). start fails unless swap is off (SwapTotal 0) and the cgroup's swap is
# not more than 0 or swap is off machine-wide; it never reports a value it could not read.
# RECORD_ADMISSION_MEMINFO and RECORD_ADMISSION_CGROUP_ROOT point it at fixture files in tests.
set -euo pipefail
mode=$1; out=$2
cg=$(sed -n 's/^0:://p' /proc/self/cgroup)
d=${RECORD_ADMISSION_CGROUP_ROOT:-/sys/fs/cgroup}$cg
meminfo=${RECORD_ADMISSION_MEMINFO:-/proc/meminfo}
read_or() { if [ -r "$1" ]; then cat "$1"; else echo unreadable; fi; }
mem_total=$(awk '/^MemTotal:/{print $2 * 1024}' "$meminfo")
swap_total=$(awk '/^SwapTotal:/{print $2 * 1024}' "$meminfo")
case $mode in
  start)
    [ "$swap_total" = 0 ] || { echo "record_admission: swap is on ($swap_total bytes)" >&2; exit 1; }
    printf '{"cgroup":"%s","mem_total":%s,"swap_total":%s,"memory_max":"%s","memory_swap_max":"%s","started":"%s"}\n' \
      "$cg" "$mem_total" "$swap_total" "$(read_or $d/memory.max)" "$(read_or $d/memory.swap.max)" \
      "$(date -u +%FT%TZ)" > "$out"
    ;;
  end)
    [ -s "$out" ] || { echo "record_admission: no start record in $out" >&2; exit 1; }
    python3 - "$out" "$(read_or $d/memory.peak)" "$swap_total" "$(date -u +%FT%TZ)" <<'EOF'
import json, sys
path, peak, swap, ended = sys.argv[1:]
record = json.loads(open(path).read())
record.update(memory_peak=peak, swap_total_end=int(swap), ended=ended)
open(path, "w").write(json.dumps(record) + "\n")
EOF
    [ "$swap_total" = 0 ] || { echo "record_admission: swap came back on" >&2; exit 1; }
    ;;
  *) echo "usage: record_admission.sh start|end OUT.json" >&2; exit 2;;
esac
cat "$out"
