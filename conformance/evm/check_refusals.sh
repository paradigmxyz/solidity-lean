#!/usr/bin/env bash
# Refusing controls for the runner, which need EthLib's bindings: each bad setup must fail.
#
#   conformance/evm/check_refusals.sh ETHLIB_CHECKOUT CASES_FILE
#
# CASES_FILE is a cases file of a passing run (select_cases.py output); its first case is used.
# ETHLIB_ARCHIVES names the archive cache. Exits 1 if any bad setup is accepted.
set -euo pipefail
ethlib=$(cd "$1" && pwd); cases=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
py="$ethlib/.venv/bin/python"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
bad=0

# run NAME DIR CASES [ENV...]: run the module in DIR on CASES; print its exit and output.
run() {
  local name=$1 dir=$2 file=$3; shift 3
  (cd "$ethlib" && env "$@" CONFORMANCE_ETHLIB="$ethlib" CONFORMANCE_CASES="$file" \
    "$py" -m pytest -c "$dir/pytest.ini" --rootdir "$dir" "$dir/test_evm_conformance.py" -q \
    -p no:warnings --junitxml="$tmp/$name.xml") > "$tmp/$name.log" 2>&1
}

# expect NAME NEEDLE COMMAND...: COMMAND must fail and its log must hold NEEDLE.
expect() {
  local name=$1 needle=$2; shift 2
  if "$@"; then
    echo "REFUSAL MISSING: $name was accepted"; bad=1
  elif ! grep -q -- "$needle" "$tmp/$name.log"; then
    echo "REFUSAL WRONG: $name failed without '$needle':"; tail -5 "$tmp/$name.log"; bad=1
  else
    echo "refused: $name"
  fi
}

head -1 "$cases" > "$tmp/one.jsonl"
one=$("$py" -c 'import json,sys; print(json.loads(open(sys.argv[1]).readline())["id"])' "$tmp/one.jsonl")
fork=$("$py" -c 'import json,sys; print(json.loads(open(sys.argv[1]).readline())["fork"])' "$tmp/one.jsonl")

# The baseline: the case passes, so each refusal below is the setup's doing.
if ! run baseline "$here" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"; then
  echo "baseline failed:"; tail -5 "$tmp/baseline.log"; exit 1
fi

expect no-archives "set ETHLIB_ARCHIVES" run no-archives "$here" "$tmp/one.jsonl" ETHLIB_ARCHIVES=
: > "$tmp/empty.jsonl"
expect no-cases "selects no case" run no-cases "$here" "$tmp/empty.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
sed 's/"format": "state_test"/"format": "blockchain_test_sync"/' "$tmp/one.jsonl" > "$tmp/sync.jsonl"
expect no-runner "has no runner" run no-runner "$here" "$tmp/sync.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"

# Copies of this directory with a bad out-of-scope list.
oos() {
  rm -rf "$tmp/c"; cp -r "$here" "$tmp/c"; printf '%s\n' "$1" > "$tmp/c/out-of-scope.toml"
}
oos "$(printf '[[case]]\nid = "%s"\nfork = "%s"\n' "$one" "$fork")"
expect no-reason "needs a reason and a source" run no-reason "$tmp/c" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
oos "$(printf '[[case]]\nid = "%s"\nfork = "%s"\nreason = "r"\nsource = "s"\n' "$one" "$fork")"
expect passing-out-of-scope "XPASS(strict)" run passing-out-of-scope "$tmp/c" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
oos "$(printf '[[case]]\nid = "not-a-case"\nfork = "%s"\nreason = "r"\nsource = "s"\n' "$fork")"
expect stale-out-of-scope "test_out_of_scope_entries_are_selected" run stale-out-of-scope "$tmp/c" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"

# unpack.py without the cache.
unpack_no_cache() { env ETHLIB_ARCHIVES= "$py" "$here/unpack.py" "$ethlib" fixtures/.meta/index.json > "$tmp/unpack.log" 2>&1; }
expect unpack "set ETHLIB_ARCHIVES" unpack_no_cache

exit $bad
