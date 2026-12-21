#!/usr/bin/env bash
# regen.sh: export StrategyVault's stages with solar and regenerate the backend proofs with
# certify.py --cut, in WORK_DIR; then copy the Lean files to Certified/c3_trace. Module names carry the
# Certified prefix (--gen-module Certified.c3_trace.gen.StrategyVault).
#
#   SOLAR_DIR=/path/to/solar [WORK_DIR=/tmp/c3_trace] Certified/c3_trace/pipeline/regen.sh
#
# SOLAR_DIR is a solar checkout at the commit Manifest.lean names, built with
# `cargo build --locked --bin solar` (what scripts/certify builds).
set -euo pipefail
: "${SOLAR_DIR:?set SOLAR_DIR to a solar checkout}"
export SOLAR_DIR
P=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPO=$(cd "$P/../../.." && pwd)
T=${WORK_DIR:-$REPO/.lake/regen/c3_trace}
S=$SOLAR_DIR/target/debug/solar
G=Certified/c3_trace/gen   # the export path Manifest.lean records, relative to $T/c3_trace
mkdir -p $T/c3_trace
cp $P/c3_trace.sol $T/c3_trace/
cd $T/c3_trace
$S c3_trace.sol -Ogas --evm-version osaka --emit=bin-runtime,abi,hashes > plain.json
rm -rf $G
$S c3_trace.sol -Ogas --evm-version osaka --emit=bin-runtime \
  -Zemit-lean-stages=$G -Zlean-stages-namespace=SolarTV.Export.c3_trace > export.json
python3 -c "import json;print(json.load(open('$G/StrategyVault/manifest.json'))['bytecode'])" > bytecode.hex
cd $T
rm -rf cut-proofs && mkdir -p cut-proofs
python3 $SOLAR_DIR/tools/certify/certify.py $T/c3_trace/$G/StrategyVault --gen-module Certified.c3_trace.gen.StrategyVault \
  --proof-dir cut-proofs/Proofs --proof-module Certified.c3_trace.Proofs \
  --namespace SolarTV.Milestone.C3Trace --label c3_trace --cut > cut-proofs/info.json
python3 $P/cf_cert.py c3_trace/$G/StrategyVault/Evm7.lean c3_trace/bytecode.hex > cf_cert.out
D=$REPO/Certified/c3_trace
mkdir -p $D/gen/StrategyVault $D/Proofs/Runs
cp c3_trace/$G/StrategyVault/*.lean $D/gen/StrategyVault/
cp cut-proofs/Proofs/Runs/*.lean $D/Proofs/Runs/
cp cut-proofs/Proofs/Stages.lean cut-proofs/Proofs/Assembly.lean $D/Proofs/
cp cut-proofs/Proofs.lean $D/Proofs.lean
