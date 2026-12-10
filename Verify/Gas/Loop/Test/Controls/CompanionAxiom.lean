import Verify.Gas.Loop.Test.Nonvacuous

/-!
# Control: a companion resting on another axiom

`below_two_nonvacuous` is a theorem of the right type, proved from the declared axiom `extra`: the
audit must fail this module with "uses the axiom". Not imported by any module: it is built on its
own, as a control that must fail.
-/

namespace Verify.Gas.Loop.Test.Control

axiom extra : ∃ n : Nat, n < 3

theorem below_two (n : Nat) (h : n < 3) : n < 4 := Nat.lt_succ_of_lt h

theorem below_two_nonvacuous : ∃ n : Nat, n < 3 := extra

end Verify.Gas.Loop.Test.Control

#audit_nonvacuous
