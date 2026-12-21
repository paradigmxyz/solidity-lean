import Certify.Translation.SpecVC
import Certify.Translation.Cycles

/-!
# A specification on a loop exit

The same cut and inductive invariant used for translation also establish
the selector's summary for the policy checker. There is no unrolling here:
the loop may run for a number of steps determined by the input. Check the
nonzero-value path separately.
-/

namespace Certify.Translation.Policy
open SolarTV SolarTV.Machine SolidCore.Solidity SolidCore.Refinement
open SolidCore.Refinement.Universal SolidCore.Refinement.Generic
open SolidCore.Spec Verify.LoopSource.Equiv

def checkExit (s : Subject) (f : FnSpec) (t exit : Tree) : Bool :=
  rejectsValue s f && (onCaller exit).beq t

theorem loopEntry (s : Subject) (b : Bundle) (f : FnSpec) (w : Witness) (t : Tree)
    (C : Cut) (T : Tree) {le li : List (Facts × Out)} {I : List Inv.F} {μ : WExpr}
    (key : identifies s f = true) (exampleOk : w.check b f = true)
    (reached : w.succeeds t = true) (ok : checkExit s f t T = true)
    (leaves : C.check .off s.w.path.first f.selector f.params.length = some (le, li))
    (invariant : Obl (fun _ => Inv.recOf I μ) id (fun _ => True) (fun _ => True)
      f.params.length C.cases T le li)
    (post : TreeMeetsFrom b f f.params.length t) (paid : ValueRefuses b f) : Entry s b f := by
  obtain ⟨reject, same⟩ := Bool.and_eq_true_iff.mp ok
  refine entryOf s b f w t key exampleOk reached ?_ reject post paid
  intro a ha hs xs σ len hw
  have fact := callFactsFrom f.selector hs xs hw σ a
  rw [len] at fact
  rw [← Tree.eq_of_beq same, eval_onCaller fact.ok ha]
  exact loop_mir_runs leaves invariant fact.at len trivial (oracleFrom a) (EnvAsk.off _ _)

/-- info: 'Certify.Translation.Policy.loopEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loopEntry

end Certify.Translation.Policy
