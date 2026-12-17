import Certify.Translation.Cost

/-! The quote uses the final scheduled program and counts actual blocks.
A long search must not price the unused budget, or accept a back edge as a halt. -/

namespace Certify.Tests.Cost
open SolarTV Machine SolidCore.Refinement.Universal

private def blocks (p : EVM.Program.Program) (cap : Nat) : Option Nat :=
  let call : Call := ⟨.empty, 0, []⟩
  Translation.Cost.count (EVM.Program.block (oracleFrom 0) call p) cap
    (0, [], State.initial call) 0

private def jump : EVM.Program.Program := ⟨[[.jump 2], [.invalid], [.stop]]⟩

example : blocks jump 1 = none := by rfl
example : blocks jump 2 = some 2 := by rfl
example : blocks jump 1000 = some 2 := by rfl
example : blocks ⟨[[.jump 0]]⟩ 8 = none := by rfl
example : blocks ⟨[[], [.stop]]⟩ 2 = some 2 := by rfl
example : blocks ⟨[[.invalid]]⟩ 1 = some 1 := by rfl

end Certify.Tests.Cost
