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
# Each expect call below must run and refuse: a run that checked fewer refusals than this fails.
want=18
refused=0

# run NAME DIR CASES [ENV...]: run the module in DIR on CASES; print its exit and output.
run() {
  local name=$1 dir=$2 file=$3; shift 3
  (cd "$ethlib" && env CONFORMANCE_TIER=refusal "$@" CONFORMANCE_ETHLIB="$ethlib" CONFORMANCE_CASES="$file" \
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
    echo "refused: $name"; refused=$((refused + 1))
  fi
}

# rows CASES OUT [FORMAT]: write the first case of CASES to OUT, with its format replaced if given,
# and print its id and fork.
rows() {
  "$py" -I - "$here" "$@" <<'EOF'
import sys
from dataclasses import replace
sys.path.insert(0, sys.argv[1])
from conformance_schema import CaseRow, dump_jsonl, load_jsonl
row = load_jsonl(CaseRow, sys.argv[2])[0]
if len(sys.argv) > 4:
    row = replace(row, format=sys.argv[4])
open(sys.argv[3], "w").write(dump_jsonl([row]))
print(row.id)
print(row.fork)
EOF
}
{ read -r one; read -r fork; } < <(rows "$cases" "$tmp/one.jsonl")

# The baseline: the case passes, so each refusal below is the setup's doing.
if ! run baseline "$here" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"; then
  echo "baseline failed:"; tail -5 "$tmp/baseline.log"; exit 1
fi

expect no-archives "set ETHLIB_ARCHIVES" run no-archives "$here" "$tmp/one.jsonl" ETHLIB_ARCHIVES=
: > "$tmp/empty.jsonl"
expect no-cases "selects no case" run no-cases "$here" "$tmp/empty.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
rows "$cases" "$tmp/sync.jsonl" blockchain_test_sync > /dev/null
expect no-runner "has no runner" run no-runner "$here" "$tmp/sync.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"

# Copies of this directory with a bad out-of-scope list.
oos() {
  rm -rf "$tmp/c"; cp -r "$here" "$tmp/c"; printf '%s\n' "$1" > "$tmp/c/out-of-scope.toml"
}
oos "$(printf '[[case]]\nid = "%s"\nfork = "%s"\ntier = "refusal"\n' "$one" "$fork")"
expect no-reason "missing key 'reason'" run no-reason "$tmp/c" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
oos "$(printf '[[case]]\nid = "%s"\nfork = "%s"\ntier = "refusal"\nreason = " "\nsource = "s"\n' "$one" "$fork")"
expect blank-reason "needs a reason and a source" run blank-reason "$tmp/c" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
oos "$(printf '[[case]]\nid = "%s"\nfork = "%s"\ntier = "refusal"\nreason = "r"\nsource = "s"\nseverity = "low"\n' "$one" "$fork")"
expect unknown-key "unknown keys \['severity'\]" run unknown-key "$tmp/c" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
oos "$(printf '[[case]]\nid = "%s"\nfork = "%s"\ntier = "refusal"\nreason = "r"\nsource = "s"\n' "$one" "$fork")"
expect passing-out-of-scope "XPASS(strict)" run passing-out-of-scope "$tmp/c" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
oos "$(printf '[[case]]\nid = "not-a-case"\nfork = "%s"\ntier = "refusal"\nreason = "r"\nsource = "s"\n' "$fork")"
expect stale-out-of-scope "test_out_of_scope_entries_are_selected" run stale-out-of-scope "$tmp/c" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"

# A failure that is not the fixture comparison's: EthLib's runner replaced by a planted
# AssertionError. The case's verdict is still a match, so the summary must call it unexplained and
# check_control must refuse it as a control, even though its id is the expected one.
planted() {
  rm -rf "$tmp/p"; cp -r "$here" "$tmp/p"
  sed -i 's/^        runners.runner(case)(ROOT, case)$/        raise AssertionError("planted")/' \
    "$tmp/p/test_evm_conformance.py"
  grep -q 'raise AssertionError("planted")' "$tmp/p/test_evm_conformance.py" || return 0
  run planted "$tmp/p" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES" && return 0
  "$py" -I - "$here" "$tmp/one.jsonl" "$tmp/one.stats.json" <<'EOF'
import sys
sys.path.insert(0, sys.argv[1])
from conformance_schema import CaseRow, Selection, SelectionRow, dump_json, load_jsonl
(row,) = load_jsonl(CaseRow, sys.argv[2])
sel = Selection("refusal", [SelectionRow(row.fork, row.format, 1, 1, 0)])
open(sys.argv[3], "w").write(dump_json(sel))
EOF
  printf '[[minimum]]\ntier = "refusal"\nfork = "%s"\nformat = "state_test"\ncases = 1\n' \
    "$fork" > "$tmp/one.min.toml"
  python3 "$here/summarize.py" "$tmp/planted.json" "$tmp/planted.xml" --cases "$tmp/one.jsonl" \
    --minimums "$tmp/one.min.toml" \
    --stats "$tmp/one.stats.json" --out-of-scope "$here/out-of-scope.toml" >> "$tmp/planted.log" 2>&1
  printf '%s\n' "$one" > "$tmp/planted.expect"
  python3 "$here/check_control.py" "$tmp/planted.json" "$tmp/planted.expect" >> "$tmp/planted.log" 2>&1
}
expect planted "failed without a fixture mismatch" planted

# unpack.py without the cache.
unpack_no_cache() { env ETHLIB_ARCHIVES= "$py" "$here/unpack.py" "$ethlib" fixtures/.meta/index.json > "$tmp/unpack.log" 2>&1; }
expect unpack "set ETHLIB_ARCHIVES" unpack_no_cache

# A run whose cases were all skipped is not a pass: the test module skipped by a planted marker.
all_skipped() {
  rm -rf "$tmp/s"; cp -r "$here" "$tmp/s"
  sed -i 's/^def test_case(case, request, record_property) -> None:$/@pytest.mark.skip(reason="planted")\n&/' \
    "$tmp/s/test_evm_conformance.py"
  grep -q 'reason="planted"' "$tmp/s/test_evm_conformance.py" || return 0
  run all-skipped "$tmp/s" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
  printf '[[minimum]]\ntier = "refusal"\nfork = "%s"\nformat = "state_test"\ncases = 1\n' \
    "$fork" > "$tmp/one.min.toml"
  python3 "$here/summarize.py" "$tmp/all-skipped.json" "$tmp/all-skipped.xml" \
    --cases "$tmp/one.jsonl" --stats "$tmp/one.stats.json" --minimums "$tmp/one.min.toml" \
    --out-of-scope "$here/out-of-scope.toml" >> "$tmp/all-skipped.log" 2>&1
}
expect all-skipped "every case was skipped" all_skipped

# A declared out-of-scope case whose runner raised an operational error, not a failed comparison.
# With the marker's raises= guard pytest reports it as a failure; without the guard (the variant
# "unguarded") pytest reports an expected failure, and the summary itself must refuse to excuse it.
oos_error() {
  local variant=$1 d="$tmp/o-$1"
  rm -rf "$d"; cp -r "$here" "$d"
  printf '[[case]]\nid = "%s"\nfork = "%s"\ntier = "refusal"\nreason = "r"\nsource = "s"\n' "$one" "$fork" \
    > "$d/out-of-scope.toml"
  sed -i 's/^        runners.runner(case)(ROOT, case)$/        raise RuntimeError("planted")/' \
    "$d/test_evm_conformance.py"
  grep -q 'raise RuntimeError("planted")' "$d/test_evm_conformance.py" || return 0
  if [ "$variant" = unguarded ]; then
    sed -i 's/^ *raises=(AssertionError, pytest.fail.Exception)))$/        ))/' \
      "$d/test_evm_conformance.py"
    grep -q 'raises=(AssertionError' "$d/test_evm_conformance.py" && return 0
  fi
  run "oos-$variant" "$d" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
  printf '[[minimum]]\ntier = "refusal"\nfork = "%s"\nformat = "state_test"\ncases = 1\n' \
    "$fork" > "$tmp/one.min.toml"
  python3 "$here/summarize.py" "$tmp/oos-$variant.json" "$tmp/oos-$variant.xml" \
    --cases "$tmp/one.jsonl" --stats "$tmp/one.stats.json" --minimums "$tmp/one.min.toml" \
    --out-of-scope "$d/out-of-scope.toml" >> "$tmp/oos-$variant.log" 2>&1
}
expect oos-guarded "state_test .*: unexplained" oos_error guarded
expect oos-unguarded "state_test .*: excused_error" oos_error unguarded

# Without a tier, out-of-scope entries could not be matched to their tier: refused.
expect no-tier "set CONFORMANCE_TIER" run no-tier "$here" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES" CONFORMANCE_TIER=

# An entry for the same id at another fork or another tier must not excuse the case: with the
# runner replaced by a planted AssertionError, the run must fail.
oos_scope() {
  local name=$1 efork=$2 etier=$3 d="$tmp/$1"
  rm -rf "$d"; cp -r "$here" "$d"
  printf '[[case]]\nid = "%s"\nfork = "%s"\ntier = "%s"\nreason = "r"\nsource = "s"\n' \
    "$one" "$efork" "$etier" > "$d/out-of-scope.toml"
  sed -i 's/^        runners.runner(case)(ROOT, case)$/        raise AssertionError("planted")/' \
    "$d/test_evm_conformance.py"
  grep -q 'raise AssertionError("planted")' "$d/test_evm_conformance.py" || return 0
  run "$name" "$d" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"
}
other_fork=Frontier; [ "$fork" = Frontier ] && other_fork=Homestead
expect oos-other-fork "AssertionError: planted" oos_scope oos-other-fork "$other_fork" refusal
expect oos-other-tier "AssertionError: planted" oos_scope oos-other-tier "$fork" another

# Out of scope is for state tests only: an entry naming a case of another format is refused.
rows "$cases" "$tmp/bc.jsonl" blockchain_test > /dev/null
oos "$(printf '[[case]]\nid = "%s"\nfork = "%s"\ntier = "refusal"\nreason = "r"\nsource = "s"\n' "$one" "$fork")"
expect oos-blockchain "out of scope only for state tests" run oos-blockchain "$tmp/c" "$tmp/bc.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES"

# A report of another tier does not score as this run's: the case run under tier "other",
# summarized against the "refusal" selection.
other_tier() {
  run other-tier "$here" "$tmp/one.jsonl" ETHLIB_ARCHIVES="$ETHLIB_ARCHIVES" CONFORMANCE_TIER=other \
    || return 0
  printf '[[minimum]]\ntier = "refusal"\nfork = "%s"\nformat = "state_test"\ncases = 1\n' \
    "$fork" > "$tmp/one.min.toml"
  python3 "$here/summarize.py" "$tmp/other-tier.json" "$tmp/other-tier.xml" \
    --cases "$tmp/one.jsonl" --stats "$tmp/one.stats.json" --minimums "$tmp/one.min.toml" \
    --out-of-scope "$here/out-of-scope.toml" >> "$tmp/other-tier.log" 2>&1 && return 0
  # The result must also cover nothing and fail its row; say so in the log only if it does.
  "$py" -I - "$here" "$tmp/other-tier.json" >> "$tmp/other-tier.log" 2>&1 <<'EOF'
import sys
sys.path.insert(0, sys.argv[1])
from conformance_schema import Summary, load_json
(row,) = load_json(Summary, sys.argv[2]).counts
if (row.passed, row.ran, row.wrong_tier, row.verdict) == (0, 0, 1, "fail"):
    print("other-tier row: nothing counted, row fails")
EOF
  return 1
}
expect other-tier "other-tier row: nothing counted, row fails" other_tier

if [ "$refused" -ne "$want" ]; then
  echo "refusals checked: $refused of $want"; bad=1
else
  echo "refusals checked: $refused of $want"
fi
exit $bad
