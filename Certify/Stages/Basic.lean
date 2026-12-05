import Lean
import W1Proofs.Tactic
import Certify.Rules
import SolarTV.Composition
import W1Proofs.Stage
import Certify.WP.Refine

/-! # The stage proofs' tactic hook, and a pair of runs as a WP refinement

`certify_stage` is the one tactic every generated stage proof closes with: the run proofs (a
program ends, two programs end alike) state a goal of one fixed shape and leave its proof to
this hook. It is the rule set's entry `certify_vc` (`Certify.Rules`), whose generator for a run goal
is the symbolic execution the driver ran (`sym_exec`): a path on which the two runs end differently
is its error.

`refines_of_runs` is `W1.stage_of_runs` one level down: two runs that end alike at fixed fuels
are a WP refinement, so the stages the run proofs give compose through
`SolarTV.WP.mir_to_evmir_refines`. -/

namespace Certify.Stages

/-- The tactic that closes a generated stage proof's goal (a run that ends, or two runs that end
alike, on every call). -/
syntax (name := certifyStage) "certify_stage" : tactic

macro_rules | `(tactic| certify_stage) => `(tactic| certify_vc)

/-- The same hook for a cut-point segment obligation (`Certify.Stages.Cut`): the cut tests'
equations, then the relation lemmas a pair of cut points closes by. -/
syntax (name := certifyStageSeg) "certify_stage " "[" Lean.Parser.Tactic.simpLemma,* "]" " [" ident,* "]" : tactic

macro_rules | `(tactic| certify_stage [$us,*] [$ms,*]) => `(tactic| certify_vc [$us,*] with [$ms,*])

open SolarTV SolarTV.Machine

/-- Two runs that end alike at fixed fuels, the first ending on every call in scope, certify the
second against the first. -/
theorem certified_of_runs {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog}
    {scope : Call → Prop} (n m : Nat)
    (ends : ∀ call, scope call → (A.run o p call n).isSome = true)
    (same : ∀ call, scope call → A.run o p call n = B.run o q call m) :
    Certified A B o p q scope := by
  intro call inScope r ran
  obtain ⟨r0, h0⟩ := Option.isSome_iff_exists.mp (ends call inScope)
  have e : r = r0 := A.ends_unique ran ⟨n, h0⟩
  subst e
  refine ⟨r, ⟨m, ?_⟩, Agree.refl r⟩
  rw [← same call inScope]
  exact h0

/-- The same pair of runs as a WP refinement. -/
theorem refines_of_runs {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog}
    {scope : Call → Prop} (n m : Nat)
    (ends : ∀ call, scope call → (A.run o p call n).isSome = true)
    (same : ∀ call, scope call → A.run o p call n = B.run o q call m) :
    WP.Refines A B o p q scope :=
  WP.refines_iff_certified.mpr (certified_of_runs n m ends same)

end Certify.Stages
