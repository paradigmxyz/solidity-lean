#!/usr/bin/env bash
# gen_ast.sh: write Certified/c3_keeper/Source/Ast.lean, SolidCore's source AST of c3_keeper.sol from
# solc 0.8.35's AST, by scripts/solc_ast_to_lean_source.py (as scripts/refinement/gen.sh writes
# Source/NAME.lean).
set -euo pipefail
# SOLC: a solc 0.8.35 binary.
: "${SOLC:?set SOLC to a solc 0.8.35 binary}"
cd "$(dirname "${BASH_SOURCE[0]}")/../../.."
D=Certified/c3_keeper
{
echo "-- Generated from $D/pipeline/c3_keeper.sol with solc 0.8.35 by scripts/solc_ast_to_lean_source.py (--contract Harvester --body-only), the way scripts/refinement/gen.sh writes Source/NAME.lean. Do not edit."
echo
echo "import SolidCore.Solidity.Checked"
echo
echo "open SolidCore.Solidity"
echo
python3 scripts/solc_ast_to_lean_source.py $D/pipeline/c3_keeper.sol --contract Harvester \
  --solc "$SOLC" --namespace SolarTV.Export.c3_keeper.Harvester.SourceAst --body-only \
  | sed "s|^def importedSourceName : String := .*$|def importedSourceName : String := \"$D/pipeline/c3_keeper.sol\"|"
} > $D/Source/Ast.lean
