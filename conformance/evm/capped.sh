#!/usr/bin/env bash
# Run one step of the job in a transient systemd scope with a finite memory cap and no swap, and
# record its admission and peak with admission.py.
#
#   CONFORMANCE_MEMORY_MAX=6G conformance/evm/capped.sh NAME OUTDIR CMD...
#
# The scope's memory.max is CONFORMANCE_MEMORY_MAX and its memory.swap.max 0; admission.py
# refuses to start unless it reads both back (and SwapTotal 0), and writes OUTDIR/NAME.json.
# The step gets the caller's whole environment: sudo may not preserve it (GitHub's runner refuses
# -E), so every variable is passed to env(1) as an argument. CAPPED_SUDO replaces sudo in tests.
set -euo pipefail
name=$1; out=$2; shift 2
cap=${CONFORMANCE_MEMORY_MAX:?set CONFORMANCE_MEMORY_MAX to the memory cap of the step}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$out"; out=$(cd "$out" && pwd)
mapfile -d '' environment < <(env -0)
exec ${CAPPED_SUDO:-sudo} systemd-run --scope --quiet --unit="conformance-$name-$$" \
  -p MemoryMax="$cap" -p MemorySwapMax=0 --uid="$(id -u)" --gid="$(id -g)" -- \
  env -i "${environment[@]}" python3 "$here/admission.py" run "$name" "$out" -- "$@"
