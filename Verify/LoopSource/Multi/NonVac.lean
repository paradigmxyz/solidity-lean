import Verify.LoopSource.Multi.ExitU
import Verify.LoopSource.Invariant.Control

/-!
# Non-vacuity of the abstract-exit loop theorems' premises

Every headline theorem of the loop route comes with a concrete instance of its premises, checked by
the kernel. This module gives them for the source side of the abstract exit, on solar-verify's
`Control.ok_while` (`Verify/LoopSource/Invariant/Control.lean`: `while (i < n) { i++; } return i`, its
data `wd`, invariant `I` and measure `μ`, with `Invariant.Obl` proved):

* `runs_whileU_nonvacuous`: `runs_whileU`'s premises (`OblA`, the body fuel bound and `Invariant.check`)
  all hold of one loop, so its conclusion is not about an empty set of loops.

The function-level and call-level theorems (`bodyRunsA`, `runtime_run_cleanU`, `certified_of_srcShows`)
get theirs from the generator's first emitted contract, whose premises the kernel checks there.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop Verify.LoopSource.Invariant

/-- `Control.ok_while`'s loop meets `runs_whileU`'s premises. -/
theorem runs_whileU_nonvacuous :
    ∃ (E : EraseEnv) (wd : WhileData) (I : Val → Val → Prop) (μ : Val → Val → Nat) (n : Nat)
      (cnd : Expr) (body : Stmt),
      OblA E wd I μ ∧ wd.k + loopFuel ≤ n ∧ checkA E wd cnd body = true :=
  ⟨Control.env [] [], Control.wd, Control.I, Control.μ, Control.wd.k + loopFuel, Control.cnd,
    Control.body, OblA.of_obl (Control.obl [] []), le_refl _, rfl⟩

/-- info: 'Verify.LoopSource.Multi.runs_whileU_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runs_whileU_nonvacuous

end Verify.LoopSource.Multi
