#!/usr/bin/env bash
# Run one tier of the EVM conformance job against an EthLib checkout whose bindings are built.
#
#   conformance/evm/run.sh ETHLIB_CHECKOUT OUT_DIR TIER FORKS FORMATS
#
# TIER is certified or all (select_cases.py), FORKS and FORMATS comma-separated, such as Osaka,Cancun
# and state_test. ETHLIB_ARCHIVES names the archive cache. Writes OUT_DIR/TIER-FORMATS.{jsonl,xml,
# json} and exits 1 unless every selected case passed (or failed as listed in out-of-scope.toml).
set -euo pipefail
ethlib=$(cd "$1" && pwd); out=$(mkdir -p "$2" && cd "$2" && pwd); tier=$3; forks=$4; formats=$5
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
py="$ethlib/.venv/bin/python"
name="$tier-${formats//,/-}"
root=$("$py" "$here/unpack.py" "$ethlib" fixtures/.meta/index.json)
mapfile -t paths < <("$py" -I "$here/select_cases.py" "$root" "$here/opcodes.json" /dev/null \
  --forks "$forks" --formats "$formats" --tier "$tier" --list-dirs)
root=$("$py" "$here/unpack.py" "$ethlib" "${paths[@]}")
"$py" -I "$here/select_cases.py" "$root" "$here/opcodes.json" "$out/$name.jsonl" \
  --forks "$forks" --formats "$formats" --tier "$tier" --minimums "$here/minimums.toml"
status=0
(cd "$ethlib" && CONFORMANCE_ETHLIB="$ethlib" CONFORMANCE_CASES="$out/$name.jsonl" \
  CONFORMANCE_TIER="$tier" "$py" -m pytest -c "$here/pytest.ini" --rootdir "$here" \
  "$here/test_evm_conformance.py" -n "${CONFORMANCE_JOBS:-auto}" -q -p no:warnings \
  --junitxml="$out/$name.xml") > "$out/$name.log" 2>&1 || status=$?
tail -3 "$out/$name.log"
python3 "$here/summarize.py" "$out/$name.json" "$out/$name.xml" --cases "$out/$name.jsonl" \
  --stats "$out/$name.jsonl.stats.json" --out-of-scope "$here/out-of-scope.toml" \
  --minimums "$here/minimums.toml" || status=1
exit $status
