#!/usr/bin/env bash
# The axiom pass: elaborates the nine SolidCore/Refinement/Axioms files (one environment can hold
# only one of the w1, w4, c4 and mulx exports, which all declare SolarTV.Export.Main), then
# checks every #print axioms line and greps the files' import closure. Build the libraries first:
#   lake -KleanMemory=6000 build SolidCore SolidCoreSolarC4 SolidCoreSolarMulX SolidCoreSolarW4 \
#     SolidCoreSolarBankSource SolidCore.Refinement.Axioms.Audit \
#     ContractsCounter ContractsVC VerifyLoom VerifySpecTrustedBase
# The pass runs one Lean, named by the caller, never Lake's or PATH's, on a search path the caller
# gives, with an environment of those variables only:
#   AXIOM_TOOLCHAIN  the toolchain's directory (receipt.sh: the sealed copy), whose bin/lean runs
#   AXIOM_LEAN_PATH  the oleans' search path (receipt.sh: the one --replay-plan checked)
#   AXIOM_SRC_PATH   the sources' search path, for the closures (receipt.sh: lean-cap-check.py
#                    --src-path's, from the builds' compiles without Lake, each entry in the sealed
#                    workspace)
# Locally, from the checkout:
#   AXIOM_TOOLCHAIN=$(lean --print-prefix) AXIOM_LEAN_PATH=$(lake env printenv LEAN_PATH) \
#     AXIOM_SRC_PATH=$(lake env printenv LEAN_SRC_PATH) scripts/refinement/axiom-audit.sh
# AXIOM_OUT is the directory the per-file logs and closures go to (default .lake), so the pass
# can run in a checkout no one may write (receipt.sh's sealed copy). The pass fails when any Lean
# exits nonzero or axiom-closure.py finds a problem (it also requires each log to hold one result
# for each #print axioms of its file and one axiom sweep).
set -uo pipefail
cd "$(dirname "$0")/../.."
for v in AXIOM_TOOLCHAIN AXIOM_LEAN_PATH AXIOM_SRC_PATH; do
  [[ -n ${!v:-} ]] || { echo "error: $v is not set" >&2; exit 2; }
done
lean=$AXIOM_TOOLCHAIN/bin/lean
[[ $AXIOM_TOOLCHAIN == /* && -f $lean && -x $lean ]] || { echo "error: $lean: not an absolute path to an executable" >&2; exit 2; }
dir=${AXIOM_OUT:-.lake}
mkdir -p "$dir"
dir=$(realpath "$dir")
echo "lean: $lean ($(sha256sum < "$lean" | cut -c1-16))"
fail=0
logs=() closures=()
for part in Main C4 MulX W4 CounterGeneric Contracts Token VerifyCounter Lanes; do
  log=$dir/axiom-$part.log
  /usr/bin/env -i PATH=/usr/bin:/bin LANG=C.UTF-8 "LEAN_PATH=$AXIOM_LEAN_PATH" "LEAN_SRC_PATH=$AXIOM_SRC_PATH" \
    "AXIOM_OUT=$dir" ${LEAN_NUM_THREADS:+"LEAN_NUM_THREADS=$LEAN_NUM_THREADS"} \
    "$lean" -M "${AXIOM_MEMORY:-6000}" "SolidCore/Refinement/Axioms/$part.lean" > "$log" 2>&1
  rc=$?
  echo "$part: lean exit $rc"
  (( rc == 0 )) || fail=1
  logs+=("$log")
  part_lc=$(echo "$part" | tr '[:upper:]' '[:lower:]')
  closures+=("$dir/axiom-closure-$part_lc.txt")
done
python3 -I scripts/refinement/axiom-closure.py --toolchain "$AXIOM_TOOLCHAIN" --sources . "${logs[@]}" -- "${closures[@]}" || fail=1
(( fail == 0 )) || echo "AXIOM AUDIT FAILED"
exit "$fail"
