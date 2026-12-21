#!/usr/bin/env bash
# Test the context runAt states against execution-specs: every case through the model (Probe.lean,
# which calls runAt) and through the reference (run_reference.py, which builds the same call in
# the specification's types), compared row by row. See README.md.
#
#   conformance/evm/context/run.sh EXECUTION_SPECS_CHECKOUT OUT_DIR
#
# Run from a checkout whose Verify.Generic.Expected is built (lake build Verify.Generic.Expected).
# The execution-specs checkout needs its .venv (uv sync --frozen --no-dev) at the commit
# ../differential/differential.toml pins. Exits 1 if either side fails to observe a case, and
# unless the stated warmth matches the model on every row, the transaction warmth differs in the
# warm-set words, and every control is refused at the word it changes.
set -euo pipefail
specs=$(cd "$1" && pwd); out=$(mkdir -p "$2" && cd "$2" && pwd)
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
diff=$here/../differential
py=$specs/.venv/bin/python
python3 "$diff/check_reference.py" "$diff/differential.toml" "$specs" > /dev/null
# First pass: the reference names the slots each call writes, so the cases ask for them.
python3 -I "$here/generate.py" "$diff/runtimes.json" "$diff/differential.toml" "$out/first.jsonl"
"$py" -I "$here/run_reference.py" "$out/first.jsonl" "$out/first-reference.jsonl"
python3 -I "$here/generate.py" "$diff/runtimes.json" "$diff/differential.toml" "$out/cases.jsonl" \
  --written "$out/first-reference.jsonl"
lake env lean --run "$here/Probe.lean" "$out/cases.jsonl" "$out/model.jsonl"
"$py" -I "$here/run_reference.py" "$out/cases.jsonl" "$out/reference.jsonl"
"$py" -I "$here/run_reference.py" "$out/cases.jsonl" "$out/transaction.jsonl" --warmth transaction
status=0
python3 -I "$here/compare.py" "$out/cases.jsonl" "$out/model.jsonl" "$out/reference.jsonl" \
  "$out/gate.json" || status=1
python3 -I "$here/compare.py" "$out/cases.jsonl" "$out/model.jsonl" "$out/transaction.jsonl" \
  "$out/transaction.json" --expect differ --name transaction \
  --require balance-cost:caller --require balance-cost:self || status=1
# Each control and the environment word its change must show in.
controls=(value-zero:callvalue origin:origin balance:balance:caller no-transfer:selfbalance
  chain-id:chainid block-hash:blockhash:0 caller-nonce:extcodehash:caller)
for c in "${controls[@]}"; do
  m=${c%%:*} word=${c#*:}
  "$py" -I "$here/run_reference.py" "$out/cases.jsonl" "$out/control-$m.jsonl" --mutate "$m"
  python3 -I "$here/compare.py" "$out/cases.jsonl" "$out/model.jsonl" "$out/control-$m.jsonl" \
    "$out/control-$m.json" --expect differ --require "$word" --name "control:$m" || status=1
done
exit $status
