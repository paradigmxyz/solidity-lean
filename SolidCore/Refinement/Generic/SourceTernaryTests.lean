import SolidCore.Refinement.Generic.Source

/-!
The inactive arm must not panic even when its check holds. Also check
that earlier failures retain their panic code on the selected path.
-/

namespace SolidCore.Refinement.Generic.SourceTernaryTests
open SolidCore.Solidity.Source

private def s : SymState :=
  { scopes := [[("c", .arg 0), ("x", .arg 1), ("y", .arg 2)]], writes := [], logs := [] }

private def expr : Expr :=
  .ternary (.var "c") (.binary .div (.var "x") (.var "y"))
    (.binary .add (.var "x") (.var "y"))

private def observe (e : Expr) (c x y : Nat) : Option (Except Nat Nat) := do
  let (gs, w) ← eraseExpr [] s e
  let ρ : Val := ⟨[c, x, y], fun _ => 0, fun _ _ => 0, 0⟩
  if gs.any (fun g => g.eval ρ != 0) then return .error (failCode ρ gs)
  return .ok (w.eval ρ)

example : observe expr 1 7 0 = some (.error 0x12) := by rfl
example : observe expr 0 7 0 = some (.ok 7) := by rfl
example : observe expr 0 (wordSize - 1) 1 = some (.error 0x11) := by rfl
example : observe expr 1 (wordSize - 1) 1 = some (.ok (wordSize - 1)) := by rfl

private def failure : Expr :=
  .ternary (.binary .div (.word 1) (.var "c"))
    (.binary .sub (.word 0) (.word 1)) (.binary .sub (.word 1) (.word 2))

example : observe failure 0 0 0 = some (.error 0x12) := by rfl
example : observe failure 1 0 0 = some (.error 0x11) := by rfl

/-- info: 'SolidCore.Refinement.Generic.Conditional.eval_choice_expr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Conditional.eval_choice_expr

end SolidCore.Refinement.Generic.SourceTernaryTests
