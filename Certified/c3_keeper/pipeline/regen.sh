#!/usr/bin/env bash
# regen.sh: export Harvester's stages with solar and regenerate the backend proofs with certify.py
# --cut (each run proof at 8000000 heartbeats: the default 2000000 times out on Sched, seven functions
# and a two-CALL path), in WORK_DIR; then copy the Lean files to Certified/c3_keeper. Module names carry
# the Certified prefix (--gen-module Certified.c3_keeper.gen.Harvester), as for c3_trace.
#
#   SOLAR_DIR=/path/to/solar [WORK_DIR=/tmp/c3_keeper] Certified/c3_keeper/pipeline/regen.sh
#
# SOLAR_DIR is a solar checkout at the commit Manifest.lean names, built with
# `cargo build --locked --bin solar` (what scripts/certify builds).
set -euo pipefail
: "${SOLAR_DIR:?set SOLAR_DIR to a solar checkout}"
export SOLAR_DIR
P=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPO=$(cd "$P/../../.." && pwd)
T=${WORK_DIR:-$REPO/.lake/regen/c3_keeper}
S=$SOLAR_DIR/target/debug/solar
G=Certified/c3_keeper/gen   # the export path Manifest.lean records, relative to $T/c3_keeper
mkdir -p $T/c3_keeper
cp $P/c3_keeper.sol $T/c3_keeper/
cd $T/c3_keeper
$S c3_keeper.sol -Ogas --evm-version osaka --emit=bin-runtime,abi,hashes > plain.json 2> plain.err
rm -rf $G
$S c3_keeper.sol -Ogas --evm-version osaka --emit=bin-runtime \
  -Zemit-lean-stages=$G -Zlean-stages-namespace=SolarTV.Export.c3_keeper > export.json 2> export.err
python3 -c "import json;print(json.load(open('$G/Harvester/manifest.json'))['bytecode'])" > bytecode.hex
cd $T
rm -rf cut-proofs && mkdir -p cut-proofs
python3 $SOLAR_DIR/tools/certify/certify.py $T/c3_keeper/$G/Harvester --gen-module Certified.c3_keeper.gen.Harvester \
  --proof-dir cut-proofs/Proofs --proof-module Certified.c3_keeper.Proofs \
  --namespace SolarTV.Milestone.C3Keeper --label c3_keeper --cut --heartbeats 8000000 > cut-proofs/info.json
# The final EVM IR is the last stage certify.py reports (info.json "last": evm5 for Harvester, whose
# pipeline has fewer EVM IR stages than StrategyVault's).
LAST=$(python3 -c "import json;print(json.load(open('cut-proofs/info.json'))['last'].capitalize())")
python3 $P/cf_cert.py c3_keeper/$G/Harvester/$LAST.lean c3_keeper/bytecode.hex > cf_cert.out
D=$REPO/Certified/c3_keeper
mkdir -p $D/gen/Harvester $D/Proofs/Runs
cp c3_keeper/$G/Harvester/*.lean $D/gen/Harvester/
cp cut-proofs/Proofs/Runs/*.lean $D/Proofs/Runs/
cp cut-proofs/Proofs/Stages.lean cut-proofs/Proofs/Assembly.lean $D/Proofs/
cp cut-proofs/Proofs.lean $D/Proofs.lean
