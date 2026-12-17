import Verify.Gas.Loop.Test.Nonvacuous

/-!
# Control: a companion declared as a definition

`below_three_nonvacuous` has the right type but is a `def`, not a theorem: the audit must fail this
module with "is not a theorem". Not imported by any module: it is built on its own, as a control that
must fail.
-/

namespace Verify.Gas.Loop.Test.Control

theorem below_three (n : Nat) (h : n < 3) : n < 4 := Nat.lt_succ_of_lt h

def below_three_nonvacuous : ∃ n : Nat, n < 3 := ⟨0, by decide⟩

end Verify.Gas.Loop.Test.Control

#audit_nonvacuous
