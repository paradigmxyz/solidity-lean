import Verify.Gas.Loop.Test.Nonvacuous

/-!
# Control: hypotheses hidden behind a definition, with no companion

Neither theorem has an explicit hypothesis. `below_four`'s is behind the definition `BelowFour`
(unfolded one step: `∀ n, n < 3 → n < 4`), `bump_again`'s is the valid-call predicate of its
`Shapes.Certified`. Neither has a companion, so `#audit_nonvacuous` must fail this module, naming both.
Not imported by any module: it is built on its own, as a control that must fail.
-/

namespace Verify.Gas.Loop.Test.Control

/-- A definition hiding a hypothesis. -/
def BelowFour : Prop := ∀ n : Nat, n < 3 → n < 4

theorem below_four : BelowFour := fun _ h => Nat.lt_succ_of_lt h

/-- bump's per-call statement under another name, with no companion. -/
theorem bump_again : type_of% Verify.Gas.Loop.Test.Bump.bump_per_call :=
  Verify.Gas.Loop.Test.Bump.bump_per_call

end Verify.Gas.Loop.Test.Control

#audit_nonvacuous
