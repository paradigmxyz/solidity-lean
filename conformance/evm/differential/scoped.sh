#!/usr/bin/env bash
# Run one heavy step in a transient systemd scope with a finite memory cap and no swap, through
# mem_step.py, which refuses to start without both and records the step's peak and OOM events.
#
#   conformance/evm/differential/scoped.sh STEP CAP RECORDS_DIR COMMAND...
#
# Writes RECORDS_DIR/STEP.json and exits with the step's status (non-zero also on a refusal or an
# OOM kill). mem_gate.py checks the records. Needs sudo for systemd-run.
set -euo pipefail
step=$1; cap=$2; records=$3; shift 3
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$records"
records=$(cd "$records" && pwd)
exec sudo -E systemd-run --scope --quiet --unit="evm-diff-$step-$$-$RANDOM"   -p MemoryMax="$cap" -p MemorySwapMax=0 --uid="$(id -u)" --gid="$(id -g)" --   env PATH="$PATH" HOME="$HOME" python3 -I "$here/mem_step.py" --step "$step"   --record "$records/$step.json" -- "$@"
