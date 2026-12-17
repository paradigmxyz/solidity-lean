import SolidCore.Refinement.Generic.SourceStmt

/-!
The untaken recursive arm may fail to erase. The decision needs a
constant at the point of use, not just one concrete call that reaches it.
In particular, a failed arithmetic check is not a false condition.
-/

namespace SolidCore.Refinement.Generic.SourceChoiceTests
open SolidCore.Solidity.Source

private def frame (e : WExpr) : SymState :=
  { scopes := [[("count", e)]], writes := [], logs := [] }

private def zero : Expr := .binary .eq (.var "count") (.word 0)
private def tick : WExpr := .bin .sub (.lit 1) (.lit 1)
private def unsafeTest : Expr := .binary .eq (.binary .sub (.word 0) (.word 1)) (.word 0)

private def partialArm : Stmt → SymState → Option Br
  | .skip, s => some (.leaf (.normal s))
  | _, _ => none

#guard knownCond [] (frame tick) zero == some true
#guard knownCond [] (frame (.lit (2 ^ 256))) zero == some true
#guard knownCond [] (frame (.lit 7)) zero == some false
#guard (knownCond [] (frame (.arg 0)) zero).isNone
#guard (knownCond [] (frame tick) unsafeTest).isNone
#guard (eraseChoice [] (frame tick) zero .skip (.panic 0) partialArm).isSome
#guard (eraseChoice [] (frame (.lit 1)) zero .skip (.panic 0) partialArm).isNone
#guard (eraseChoice [] (frame (.arg 0)) zero .skip (.panic 0) partialArm).isNone
#guard (eraseChoice [] (frame (.arg 0)) zero .skip .skip partialArm).isSome

end SolidCore.Refinement.Generic.SourceChoiceTests
