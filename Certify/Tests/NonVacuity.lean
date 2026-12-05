import Certify.Audit.NonVacuity

/-! # Tests of the non-vacuity walk (Certify/Audit/NonVacuity.lean)

`certify_sat% S` is the instance of `S`'s hypotheses. Each case checks the instance's exact form
(`expect` prints it) and that it is what a companion must prove: the satisfiable twin has a proof,
the unsatisfiable control has none (its negation is proved). -/

namespace Certify.Tests.NonVacuity

open Lean Meta Certify.Audit.NonVacuity

/-- The instance of NAME's value, printed, must be WANT. -/
def expect (n : Name) (want : String) : MetaM Unit := do
  let some (.defnInfo d) := (← getEnv).find? n | throwError "no definition {n}"
  let got := toString (← ppExpr (← instanceOf d.value))
  unless got == want do throwError "{n}: instance {got}, expected {want}"

/-- The walk refuses NAME's value. -/
def expectThrows (n : Name) (needle : String) : MetaM Unit := do
  let some (.defnInfo d) := (← getEnv).find? n | throwError "no definition {n}"
  let r ← try let i ← instanceOf d.value; pure (some (toString (← ppExpr i))) catch e => do
    let m ← e.toMessageData.toString
    unless (m.splitOn needle).length > 1 do throwError "{n}: refused, but not for {needle}: {m}"
    pure none
  if let some i := r then throwError "{n}: expected a refusal, got {i}"

-- A statement with no hypothesis: True.
def h0 : Prop := 1 = 1 ∧ ¬ (∀ k : Nat, k < 3 → False)
#eval expect ``h0 "True"
-- ∀ and → become ∃ and ∧, over the same variables.
def h1 : Prop := ∀ k : Nat, k < 3 → k + 0 = k
#eval expect ``h1 "∃ k, k < 3"
def h1Sat : Prop := certify_sat% h1
theorem h1_sat : h1Sat := ⟨0, by decide⟩
-- Every hypothesis together, the later ones included.
def h2 : Prop := ∀ k : Nat, k < 3 → ∀ j : Nat, j < k → j < 3
#eval expect ``h2 "∃ k, k < 3 ∧ ∃ j, j < k"
-- Both sides of a conjunction, with the same outer variables.
def h3 : Prop := ∀ k : Nat, (k < 2 → True) ∧ (k > 0 → True)
#eval expect ``h3 "∃ k, k < 2 ∧ k > 0"
-- An existential witness is pinned by its claims.
def h4 : Prop := ∃ c : Nat, c = 5 ∧ ∀ x : Nat, x < c → x < 5
#eval expect ``h4 "∃ c, c = 5 ∧ ∃ x, x < c"
-- A hypothesis inside a Prop structure's field.
structure Both (P : Nat → Prop) : Prop where
  inhabited : ∃ n, P n
  all : ∀ n, P n → n < 10
def h5 : Prop := Both (· < 4)
#eval expect ``h5 "∃ n, n < 4"
-- Definitions unfold.
def Guarded (k : Nat) : Prop := k > 7 → k > 6
def h6 : Prop := ∀ k : Nat, Guarded k
#eval expect ``h6 "∃ k, k > 7"
-- The unsatisfiable control: no k < 0, so the companion is false and no proof of it exists.
def u1 : Prop := ∀ k : Nat, k < 0 → False
#eval expect ``u1 "∃ k, k < 0"
def u1Sat : Prop := certify_sat% u1
theorem u1_unsat : ¬ u1Sat := fun ⟨_, h⟩ => Nat.not_lt_zero _ h
-- Jointly unsatisfiable hypotheses, each satisfiable alone.
def u2 : Prop := ∀ k : Nat, k > 5 → k < 3 → False
def u2Sat : Prop := certify_sat% u2
theorem u2_unsat : ¬ u2Sat := fun ⟨_, h1, h2⟩ => by omega
-- A binder over an empty type: no hypothesis, but nothing to instantiate it with.
set_option linter.unusedVariables false in
def e1 : Prop := ∀ x : Empty, False
#eval expect ``e1 "∃ x, True"
def e1Sat : Prop := certify_sat% e1
theorem e1_unsat : ¬ e1Sat := fun ⟨x, _⟩ => x.elim
-- Its twin: an inhabited type.
def e2 : Prop := ∀ n : Nat, n = n
def e2Sat : Prop := certify_sat% e2
theorem e2_sat : e2Sat := ⟨0, trivial⟩
-- Nested existentials keep an outer variable's pin under the inner one.
def n1 : Prop := ∃ c : Nat, ∃ d : Nat, c = 5 ∧ ∀ x : Nat, x < c → x < d → True
#eval expect ``n1 "∃ c d, c = 5 ∧ ∃ x, x < c ∧ x < d"
-- Through a definition too.
def Inner (c : Nat) : Prop := ∃ d : Nat, c = 0 ∧ ∀ x : Nat, x < c → d = d
def n2 : Prop := ∃ c : Nat, Inner c
#eval expect ``n2 "∃ c d, c = 0 ∧ ∃ x, x < c"
def n2Sat : Prop := certify_sat% n2
theorem n2_unsat : ¬ n2Sat := fun ⟨_, _, hc, _, hx⟩ => by omega
-- A function with no parameters: its argument list has length 0, and the bound on its members
-- asks for none, so the instance has a proof.
def g0 : Prop := ∀ n : Nat, n = 0 → ∃ args : List Nat, args.length = n ∧ ∀ a ∈ args, a < 5
#eval expect ``g0 "∃ n, n = 0"
def g0Sat : Prop := certify_sat% g0
theorem g0_sat : g0Sat := ⟨0, rfl⟩
-- A disjunction with a hypothesis inside is refused.
def d1 : Prop := (∀ k : Nat, k < 0 → False) ∨ True
#eval expectThrows ``d1 "disjunction"

end Certify.Tests.NonVacuity
