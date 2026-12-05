#!/usr/bin/env bash
# Run a control of the EVM differential: EthLib with one mutation of ../controls must disagree
# with the reference on the calls of a finished run.
#
#   conformance/evm/differential/control.sh MUTANT_ETHLIB PATCH RUN_DIR OUT_DIR
#
# MUTANT_ETHLIB is an EthLib checkout at the pinned revision with PATCH applied and nothing else
# changed, rebuilt (lake build and its bindings). RUN_DIR holds a run.sh run (its cases and the
# reference's results). Exits 0 only when compare.py --control finds the mutation: the run
# complete, at least one disagreement, each on a field of a call both sides ran, and at least
# one call that still agrees.
set -euo pipefail
ethlib=$(cd "$1" && pwd); patch=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
run=$(cd "$3" && pwd); out=$(mkdir -p "$4" && cd "$4" && pwd)
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/../../.." && pwd)
rev=$(python3 "$here/../check_pins.py" "$repo")
if [ "$(git -C "$ethlib" rev-parse HEAD)" != "$rev" ]; then
  echo "control: $ethlib is not at the pinned EthLib $rev" >&2
  exit 1
fi
if ! git -C "$ethlib" apply -R --check "$patch" 2> /dev/null; then
  echo "control: $ethlib does not have $patch applied" >&2
  exit 1
fi
changed=$(git -C "$ethlib" diff --name-only | sort)
patched=$(sed -n 's|^+++ b/||p' "$patch" | sort)
if [ "$changed" != "$patched" ]; then
  echo "control: $ethlib changes $changed, the patch $patched" >&2
  exit 1
fi
"$ethlib/.venv/bin/python" -I "$here/run_model.py" "$run/cases.jsonl" "$out/model.jsonl"
python3 -I "$here/compare.py" "$run/cases.jsonl" "$out/model.jsonl" "$run/reference.jsonl" \
  "$out/summary.json" --runtimes "$here/runtimes.json" --config "$here/differential.toml" --control
