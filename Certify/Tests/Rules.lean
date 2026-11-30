import Certify.Rules

/-! Tests of `certify_vc` on goals outside a run: a leaf closes by the rule set `certify`, the
extra lemmas `certify_vc [..]` names reach the leaf, and a goal that does not hold fails. -/

namespace Certify.Tests.Rules

example (x : Nat) (h : x < 3) : x < 5 := by certify_vc

example (x y : Nat) (h : x + y < 3) (hy : 1 ≤ y) : x < 2 ∧ y < 3 := by certify_vc

/-- A constant the leaf's rules cannot see through without its equation. -/
@[irreducible] def three : Nat := 3

example : three + 1 = 4 := by certify_vc [three]

/-- error: certify_vc: certify_leaf does not prove the goal -/
#guard_msgs (substring := true) in
example : three + 1 = 4 := by certify_vc

/-- error: certify_vc: certify_leaf does not prove the goal -/
#guard_msgs (substring := true) in
example (x : Nat) (h : x < 3) : x < 2 := by certify_vc

end Certify.Tests.Rules
