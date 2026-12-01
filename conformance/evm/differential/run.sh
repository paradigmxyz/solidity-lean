#!/usr/bin/env bash
# Run the EVM differential: every certified runtime under the generated calls, through EthLib (the
# model) and execution-specs (the reference), compared call by call. See README.md.
#
#   conformance/evm/differential/run.sh ETHLIB_CHECKOUT EXECUTION_SPECS_CHECKOUT OUT_DIR
#
# Both checkouts need their virtual environments (.venv): EthLib's with its bindings built,
# execution-specs' from uv sync --frozen --no-dev. Writes OUT_DIR/cases.jsonl, reference.jsonl,
# model.jsonl and summary.json, and exits 1 unless every row passes.
set -euo pipefail
ethlib=$(cd "$1" && pwd); specs=$(cd "$2" && pwd); out=$(mkdir -p "$3" && cd "$3" && pwd)
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/../../.." && pwd)
python3 "$here/../check_pins.py" "$repo" "$ethlib" > /dev/null
python3 "$here/check_reference.py" "$here/differential.toml" "$specs" > /dev/null
python3 -I "$here/inventory.py" "$repo" "$here/runtimes.json"
python3 -I "$here/generate.py" "$here/runtimes.json" "$here/differential.toml" "$out/cases.jsonl"
"$specs/.venv/bin/python" -I "$here/run_reference.py" "$out/cases.jsonl" "$out/reference.jsonl"
"$ethlib/.venv/bin/python" -I "$here/run_model.py" "$out/cases.jsonl" "$out/model.jsonl"
status=0
python3 -I "$here/compare.py" "$out/cases.jsonl" "$out/model.jsonl" "$out/reference.jsonl" \
  "$out/summary.json" --runtimes "$here/runtimes.json" --config "$here/differential.toml" ||
  status=1
python3 -I "$here/compare.py" --check "$out/summary.json" --runtimes "$here/runtimes.json" \
  --config "$here/differential.toml" > /dev/null || status=1
exit $status
