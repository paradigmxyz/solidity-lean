import Certify.Translation.PairAssertions

/-! Small tests of the untrusted proposals, not proof of a translation. -/

namespace Certify.Tests.ProgressFacts
open SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant Verify.LoopSource.Equiv Certify.Translation

private def plus (k : Nat) : WExpr := .bin .add (.arg k) (.lit 1)

private def writes : List (Facts × Out) := [([], .back [.init 4, .lit 0])]
private def guardBit : WExpr := .un .iszero (.bin .eq (.arg 2) (.lit 0))
private def back (bit : Nat) : Facts × Out :=
  ([(guardBit, true)], .back [plus 1, .lit bit])

#guard Paired.deferredStores 1 2 writes [back 1] [.arg 1] ==
  [.or (.not (.eq (.arg 2) (.lit 0))) (.eq (.arg 1) (.init 4))]
#guard (Paired.deferredStores 1 2 writes [back 1, back 0] [.arg 1]).isEmpty
#guard (Paired.deferredStores 1 2 writes [back 1] [.arg 0]).isEmpty

private def state (x y : WExpr) : SymState :=
  { scopes := [[("x", x), ("y", y)]], writes := [], logs := [] }
private def loop : WhileData :=
  { S1 := state (.lit 0) (.init 4), slots := [], k := 0, c := .bin .lt (.arg 1) (.arg 0),
    gs := [.bin .lt (plus 1) (.arg 1), .bin .lt (plus 2) (.arg 2)],
    S2 := state (plus 1) (plus 2), exit := [] }

#guard Policy.progressFacts 1 loop ==
  [.le (.arg 1) (.arg 0), .lin (.arg 2) (.init 4) (.arg 1) (.lit 0)]
#guard Policy.progressFacts 1 { loop with gs := loop.gs.take 1 } == [.le (.arg 1) (.arg 0)]
#guard (Policy.progressFacts 1 { loop with gs := [] }).isEmpty
#guard (Policy.progressFacts 1 { loop with c := .bin .lt (.arg 1) (.arg 2) }).isEmpty
#guard (Policy.progressFacts 1 { loop with S1 := state (.lit 1) (.init 4) }).isEmpty

end Certify.Tests.ProgressFacts
