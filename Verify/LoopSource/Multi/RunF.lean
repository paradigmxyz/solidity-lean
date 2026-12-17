import Verify.LoopSource.Equiv.Run

/-!
# A checked cut-point certificate runs the loop to any observable its leaves show

`Equiv.Obl` (`Cut.lean`) and `loop_mir_runs` (`Run.lean`) take the loop's result as a tree `T` at the call
valuation: every exit leaf shows `(T.eval ρ).obs`. A loop whose source exit has no closed form shows the
source's result at the source's own exit valuation, which no tree over the call's words names. This
module uses a relation `R : Val → Observable → Prop` instead. An exit leaf must establish
it for the actual observable. This allows a matching source execution to serve as the
witness, even on paths where the source takes an arithmetic panic. In particular:

* `OblF`: `Obl` with exit leaves showing `F ρ` (the entry run) and `F (trunc n σ)` (the iteration run);
  `OblF.of_obl` gives it from `Obl` with `F := fun ρ => (T.eval ρ).obs`.
* `loop_mir_runsF` specializes `loop_mir_runsR` to the graph of a function.

The loop's measure, the cut's check and the leaves' soundness are `Run.lean`'s, unchanged.
-/

namespace Verify.LoopSource.Multi
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered SolidCore.Refinement.Generic
open Verify.LoopSource.Interface Verify.LoopSource.Equiv

/-- **The obligations of the leaves over a relation on the call and its outcome.** -/
structure OblR (L : Val → LoopRecord) (toSrc : Val → Val) (X : Val → Prop) (A : Val → Prop)
    (n : Nat) (cases : List Facts) (R : Val → Observable → Prop) (le li : List (Facts × Out)) : Prop where
  entry : ∀ ρ : Val, ρ.args.length = n → ρ.Ok → A ρ → ∀ p ∈ le, p.1.Hold ρ →
    match p.2 with
    | .exit T' => R ρ (T'.eval ρ).obs
    | .back hs => (L ρ).P (toSrc (nextVal n ρ hs)) ∧ X (nextVal n ρ hs)
  iter : ∀ σ : Val, n ≤ σ.args.length → σ.Ok → A (trunc n σ) → (L (trunc n σ)).P (toSrc σ) → X σ →
    ∀ p ∈ li, p.1.Hold σ →
    match p.2 with
    | .exit T' => R (trunc n σ) (T'.eval σ).obs
    | .back hs => (L (trunc n σ)).Step (toSrc σ) (toSrc (nextVal n σ hs)) ∧ X (nextVal n σ hs)
  facts : ∀ σ : Val, n ≤ σ.args.length → σ.Ok → A (trunc n σ) → (L (trunc n σ)).P (toSrc σ) → X σ →
    ∃ F ∈ cases, F.Hold σ

/-- Fixed observables are relations with one element per input. -/
abbrev OblF (L : Val → LoopRecord) (toSrc : Val → Val) (X : Val → Prop) (A : Val → Prop)
    (n : Nat) (cases : List Facts) (F : Val → Observable) (le li : List (Facts × Out)) : Prop :=
  OblR L toSrc X A n cases (fun ρ out => out = F ρ) le li

/-- The tree's obligations are the observable's, for the tree's observable. -/
theorem OblF.of_obl {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop} {n : Nat}
    {cases : List Facts} {T : Tree} {le li : List (Facts × Out)}
    (h : Obl L toSrc X A n cases T le li) :
    OblF L toSrc X A n cases (fun ρ => (T.eval ρ).obs) le li :=
  ⟨h.entry, h.iter, h.facts⟩

/-- **The iterations**, as `iter_runs`, for a relation on observables. -/
theorem iter_runsR {C : Cut} {ev : EnvFlags} {m : Module} {sel n : Nat} {le li : List (Facts × Out)}
    {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop}
    {R : Val → Observable → Prop} (hobl : OblR L toSrc X A n C.cases R le li) {call : Call} {o : Oracle}
    {blk : Block} (hblk : C.header m = some blk) (hI : iterLeaves C ev m sel n blk C.cases = some li)
    {ρ : Val} (hc : CallFactsAt (.w (.lit 0)) sel n ρ call) (henv : EnvAsk ev o ρ) (hA : A ρ)
    (σ : Val) (x : SolarTV.MIR.Lowered.Frame) (hρ : trunc n σ = ρ) (hl : n ≤ σ.args.length)
    (hP : (L ρ).P (toSrc σ)) (hX : X σ) (hx : AtHead C n blk σ call o m x) :
    ∃ k r, iterate (moduleBlock o call m) k x = some r ∧ R ρ (observe call r.2 r.1) := by
  subst hρ
  obtain ⟨env, s, hlead, he, hs⟩ := hx
  have hc' := callFactsAt_trunc hl hc
  obtain ⟨G, hFm, hFh⟩ := hobl.facts σ hl hc'.ok hA hP hX
  obtain ⟨B, l, hB, hli, hsub⟩ := iterLeaves_mem hI G hFm
  obtain ⟨p, hpm, hph, hleaf⟩ := leaves_sound hblk hl B G _ hli hFh
    (cutRun_sound hc' o (envAsk_trunc henv) m C.fn C.head C.fuel _ _ _ _ _ _ B hB env s he hs hFh
      (template_frame C n))
  have hob := hobl.iter σ hl hc'.ok hA hP hX p (hsub p hpm) hph
  revert hleaf hob
  cases p.2 with
  | exit T' => exact fun ⟨k, r, hk, hr⟩ hob => (hlead k r hk).imp fun _ hk' => ⟨r, hk', hr.symm ▸ hob⟩
  | back hs' =>
    intro ⟨env', s', hlead', he', hst'⟩ ⟨hstep, hX'⟩
    exact iter_runsR hobl hblk hI hc henv hA _ x (trunc_nextVal hl hs') (by rw [nextVal_len hl]; omega)
      hstep.2.2.1 hX' ⟨env', s', hlead.trans hlead', he', hst'⟩
termination_by (L (trunc n σ)).m (toSrc σ)
decreasing_by rw [trunc_nextVal hl]; exact hstep.2.2.2

/-- **A checked loop has an outcome in the relation**, as `loop_mir_runs`. -/
theorem loop_mir_runsR {C : Cut} {ev : EnvFlags} {m : Module} {sel n : Nat}
    {le li : List (Facts × Out)} (hchk : C.check ev m sel n = some (le, li))
    {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop} {R : Val → Observable → Prop}
    (hobl : OblR L toSrc X A n C.cases R le li) {ρ : Val} {call : Call}
    (hc : CallFactsAt (.w (.lit 0)) sel n ρ call) (hlen : ρ.args.length = n) (hA : A ρ) (o : Oracle)
    (henv : EnvAsk ev o ρ) :
    ∃ out, (moduleSem o).run m call = some out ∧ R ρ out := by
  obtain ⟨blk, E, hblk, hE, hle, hI⟩ := check_parts hchk
  have hl : n ≤ ρ.args.length := hlen.ge
  obtain ⟨p, hpm, hph, hleaf⟩ := leaves_sound hblk hl E [] _ hle (fun _ h => absurd h List.not_mem_nil)
    (cutRun_sound hc o henv m C.fn C.head C.fuel _ _ _ _ _ _ E hE (fun _ => 0) _
      (fun _ => by simp [SV.Rel, WExpr.eval]) ((StRel.initial call hc.store hc.ok).entryStart m)
      (fun _ h => absurd h List.not_mem_nil) (entry_frame m))
  have hob := hobl.entry ρ hlen hc.ok hA p hpm hph
  obtain ⟨k, r, hk, hr⟩ : ∃ k r, Module.run o m call k = some r ∧ R ρ (observe call r.2 r.1) := by
    revert hleaf hob
    cases p.2 with
    | exit T' => exact fun ⟨k, r, hk, hr⟩ hob => ⟨k, r, hk, hr.symm ▸ hob⟩
    | back hs =>
      exact fun hx ⟨hP, hX⟩ => iter_runsR hobl hblk hI hc henv hA _ _
        (by rw [trunc_nextVal hl, trunc_self hlen]) (by rw [nextVal_len hl]; omega) hP hX hx
  refine ⟨_, ?_, hr⟩
  show (moduleLayer.result o m call).map _ = _
  rw [moduleLayer.result_of_ends ⟨k, hk⟩]
  rfl

/-- info: 'Verify.LoopSource.Multi.loop_mir_runsR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loop_mir_runsR

/-- Iterations in the fixed-observable special case. -/
theorem iter_runsF {C : Cut} {ev : EnvFlags} {m : Module} {sel n : Nat} {le li : List (Facts × Out)}
    {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop}
    {F : Val → Observable} (hobl : OblF L toSrc X A n C.cases F le li) {call : Call} {o : Oracle}
    {blk : Block} (hblk : C.header m = some blk) (hI : iterLeaves C ev m sel n blk C.cases = some li)
    {ρ : Val} (hc : CallFactsAt (.w (.lit 0)) sel n ρ call) (henv : EnvAsk ev o ρ) (hA : A ρ)
    (σ : Val) (x : SolarTV.MIR.Lowered.Frame) (hρ : trunc n σ = ρ) (hl : n ≤ σ.args.length)
    (hP : (L ρ).P (toSrc σ)) (hX : X σ) (hx : AtHead C n blk σ call o m x) :
    ∃ k r, iterate (moduleBlock o call m) k x = some r ∧ observe call r.2 r.1 = F ρ :=
  iter_runsR hobl hblk hI hc henv hA σ x hρ hl hP hX hx

/-- **A checked loop runs to the observable**, as `loop_mir_runs`. -/
theorem loop_mir_runsF {C : Cut} {ev : EnvFlags} {m : Module} {sel n : Nat}
    {le li : List (Facts × Out)} (hchk : C.check ev m sel n = some (le, li))
    {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop} {F : Val → Observable}
    (hobl : OblF L toSrc X A n C.cases F le li) {ρ : Val} {call : Call}
    (hc : CallFactsAt (.w (.lit 0)) sel n ρ call) (hlen : ρ.args.length = n) (hA : A ρ) (o : Oracle)
    (henv : EnvAsk ev o ρ) :
    (moduleSem o).run m call = some (F ρ) := by
  obtain ⟨out, hit, same⟩ := loop_mir_runsR hchk hobl hc hlen hA o henv
  exact hit.trans (congrArg some same)

/-- info: 'Verify.LoopSource.Multi.loop_mir_runsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loop_mir_runsF

end Verify.LoopSource.Multi
