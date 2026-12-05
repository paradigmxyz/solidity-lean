#!/usr/bin/env bash
# Run one heavy step in a transient systemd scope with a finite memory cap and no swap, through
# mem_step.py, which refuses to start without both and records the step's peak and OOM events.
#
#   conformance/evm/differential/scoped.sh STEP CAP HIGH RECORDS_DIR COMMAND...
#
# CAP is the scope's MemoryMax and HIGH its MemoryHigh, where the kernel starts reclaiming page
# cache, so the step's peak (which counts page cache) keeps headroom under the cap.
#
# Writes RECORDS_DIR/STEP.json and exits with the step's status (non-zero also on a refusal or an
# OOM kill). mem_gate.py checks the records. Needs sudo for systemd-run.
set -euo pipefail
step=$1; cap=$2; high=$3; records=$4; shift 4
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$records"
records=$(cd "$records" && pwd)
exec sudo -E systemd-run --scope --quiet --unit="evm-diff-$step-$$-$RANDOM"   -p MemoryMax="$cap" -p MemoryHigh="$high" -p MemorySwapMax=0 --uid="$(id -u)" --gid="$(id -g)" --   env PATH="$PATH" HOME="$HOME" python3 -I "$here/mem_step.py" --step "$step"   --record "$records/$step.json" -- "$@"
