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

/-! `certify.maxHeartbeats` only lowers the limit. Set above the enclosing `maxHeartbeats`, a goal
that needs more than what is left of the enclosing limit still runs out at it; the same goal within
the enclosing limit is proved; and set below it, the option is the limit. -/

/-- error: certify_vc: certify_leaf ran out of its budget (certify.maxHeartbeats 100000, lowered to what is left of maxHeartbeats 100) -/
#guard_msgs (substring := true) in
set_option certify.maxHeartbeats 100000 in
set_option maxHeartbeats 100 in
example (x0 x1 x2 x3 x4 : Nat) (h0 : x0 < x1) (h1 : x1 < x2) (h2 : x2 < x3) (h3 : x3 < x4) :
    x0 + 4 ≤ x4 := by certify_vc

set_option certify.maxHeartbeats 100000 in
example (x0 x1 x2 x3 x4 : Nat) (h0 : x0 < x1) (h1 : x1 < x2) (h2 : x2 < x3) (h3 : x3 < x4) :
    x0 + 4 ≤ x4 := by certify_vc

/-- error: certify_vc: certify_leaf ran out of its budget (certify.maxHeartbeats 1) -/
#guard_msgs (substring := true) in
set_option certify.maxHeartbeats 1 in
example (x0 x1 x2 x3 x4 : Nat) (h0 : x0 < x1) (h1 : x1 < x2) (h2 : x2 < x3) (h3 : x3 < x4) :
    x0 + 4 ≤ x4 := by certify_vc


/-! Run out of recursion depth inside a generator, the error names that limit, `maxRecDepth`, and not
the heartbeat budget, which was not reached. -/

/-- error: certify_vc: certify_leaf ran out of its budget (maxRecDepth 14) -/
#guard_msgs (substring := true) in
set_option maxRecDepth 14 in
example (x : Nat) (h : x < 3) : x < 5 := by certify_vc

end Certify.Tests.Rules
