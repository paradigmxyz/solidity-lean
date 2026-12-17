import Certify.Translation.Explain

/-! Keep diagnostics on the failing path and out of the checked statement. -/

namespace Certify.Tests.Explain
open SolidCore.Refinement.Generic SolidCore.Solidity.Source Certify.Translation.Explain

private def env : EraseEnv := { fields := [], events := [], tbl := [] }
private def here : SymState := { scopes := [[("x", .lit 0)]], writes := [], logs := [] }

private def test : Stmt :=
  .block [.skip, .assign (.var "x") (.word 1), .ifElse (.var "x") (.block [.skip, .break]) .continue]

#guard (eraseStmt env 40 test here).isNone
#guard statement env 8 40 test here == "[2].then[1]: Stmt.break"
#guard statement env 8 40 (.block [.skip, .captureReturn [] .continue]) here ==
  "[1].capture: Stmt.continue"
#guard statement env 8 0 test here == "statement depth exhausted"

end Certify.Tests.Explain
