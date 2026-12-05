import Verify.Gas.Loop.Test.NonvacuousCheck
import Verify.Gas.Loop.Test.Bump

/-!
# The companion audit's refusal controls, in the build

Each control is a mutant the audit must refuse, audited alone by `#audit_one`, with the exact diagnostic
pinned by `#guard_msgs`: this module builds only while the audit refuses every one of them as pinned.
They are the standalone modules of `Test/Controls/` (which fail on their own, and stay) brought into the
build. `Test/Nonvacuous.lean` imports this module, and pins the dropped, swapped and unbound mutants
(`Test.Mutant`) the same way.

They live in `Verify.Gas.Loop.Test.Refused`, which `#audit_nonvacuous` skips (`Audit.refusedNs`): the main audit's table
is unchanged, and `extra`, the axiom one control rests on, is declared only here.
-/

namespace Verify.Gas.Loop.Test.Refused

/-- A definition hiding a hypothesis: `∀ n, n < 3 → n < 4`, unfolded one step. -/
def BelowFour : Prop := ∀ n : Nat, n < 3 → n < 4

/-- Its hypothesis is hidden behind `BelowFour`, and it has no companion. -/
theorem below_four : BelowFour := fun _ h => Nat.lt_succ_of_lt h

/-- bump's per-call statement under another name: its hypothesis is hidden in `Shapes.Certified`'s valid
calls, and it has no companion. -/
theorem bump_again : type_of% Verify.Gas.Loop.Test.Bump.bump_per_call :=
  Verify.Gas.Loop.Test.Bump.bump_per_call

theorem below_three (n : Nat) (h : n < 3) : n < 4 := Nat.lt_succ_of_lt h

/-- A companion of the right type, declared as a definition. -/
def below_three_nonvacuous : ∃ n : Nat, n < 3 := ⟨0, by decide⟩

/-- The axiom the next companion rests on (declared only here). -/
axiom extra : ∃ n : Nat, n < 3

theorem below_two (n : Nat) (h : n < 3) : n < 4 := Nat.lt_succ_of_lt h

/-- A companion of the right type, proved from `extra`. -/
theorem below_two_nonvacuous : ∃ n : Nat, n < 3 := extra

/-- A theorem, not a companion, proved from `extra`: it has no hypotheses, so only its own axioms can
fail it. -/
theorem from_extra : ∃ n : Nat, n < 3 := extra

end Verify.Gas.Loop.Test.Refused

/-- error: Verify.Gas.Loop.Test.Refused.below_four | 0 explicit, 1 hidden | MISSING Verify.Gas.Loop.Test.Refused.below_four_nonvacuous -/
#guard_msgs in
#audit_one Verify.Gas.Loop.Test.Refused.below_four

/-- error: Verify.Gas.Loop.Test.Refused.bump_again | 0 explicit, 1 hidden | MISSING Verify.Gas.Loop.Test.Refused.bump_again_nonvacuous -/
#guard_msgs in
#audit_one Verify.Gas.Loop.Test.Refused.bump_again

/-- error: Verify.Gas.Loop.Test.Refused.below_three | 1 explicit, 0 hidden | Verify.Gas.Loop.Test.Refused.below_three_nonvacuous: MISMATCH Verify.Gas.Loop.Test.Refused.below_three_nonvacuous is not a theorem -/
#guard_msgs in
#audit_one Verify.Gas.Loop.Test.Refused.below_three

/-- error: Verify.Gas.Loop.Test.Refused.below_two | 1 explicit, 0 hidden | Verify.Gas.Loop.Test.Refused.below_two_nonvacuous: MISMATCH Verify.Gas.Loop.Test.Refused.below_two_nonvacuous uses the axiom Verify.Gas.Loop.Test.Refused.extra -/
#guard_msgs in
#audit_one Verify.Gas.Loop.Test.Refused.below_two

/-- error: Verify.Gas.Loop.Test.Refused.from_extra | uses the axiom Verify.Gas.Loop.Test.Refused.extra -/
#guard_msgs in
#audit_one Verify.Gas.Loop.Test.Refused.from_extra
