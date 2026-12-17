import Certify.Stages.Cut.Infer
import Certify.Translation.PairSearch

/-!
Regression checks for loop headers where the two stages keep different
values. These tests exercise discovery; the stage simulations and
universal sequents, not these examples, justify the resulting equations.
-/

namespace Certify.Tests.LoopHeaders
open Certify.Stages.Cut Certify.Translation.Paired
open SolidCore.Refinement.Generic Verify.LoopSource.Equiv

/-- The live word at offset 4 is recomputed on the target. Its dead
neighbor and its sibling with a nonliteral offset provide no equation. -/
private def input : SolarTV.MIR.Lowered.Function :=
  { blocks :=
      [⟨[], [.effect (some 1) .calldataload [.const 4],
             .effect (some 2) .calldataload [.const 36],
             .effect (some 3) .calldataload [.value 1]], .jump 1⟩,
       ⟨[], [.pure 4 .lt [.value 3, .value 1]], .branch (.value 4) 1 2⟩,
       ⟨[], [], .stop⟩] }

#guard rematerialized input 1 [.v 3] == [(.env "env" 1, .calldata 4)]
#guard rematerialized input 1 [.v 1] == []
#guard rematerialized input 0 [] == []
#guard rematerialized input 2 [] == []

private def shifted : WExpr := .bin .sub (.lit 0) (.arg 0)

private def init : List (Facts × Out) := [([], .back [shifted])]
private def body (step : Nat) : List (Facts × Out) :=
  [([(.un .iszero (.bin .eq (.arg 1) (.lit 0)), true)],
    .back [.bin .add (.arg 1) (.lit step)])]

private def left : WExpr := .bin .sub (.lit 0) (.arg 1)

#guard offsets 1 init (body 1) == [(.bin .sub (.arg 0) left, .le left (.arg 0))]
#guard offsets 1 init (body 2) == []
#guard offsets 1 [([], .back [.arg 0])] (body 1) == []

end Certify.Tests.LoopHeaders
