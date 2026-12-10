import SolidCore.Refinement.Trace.Replay

/-!
# Call traces: the whole fold replays the run (slice 1)

* `Gen σ H`: the history `H` was answered by `σ`, step by step: each attempt's outcome is what the
  source sees of `σ`'s reply to it, given the attempts before it;
* `gen_fold`: folding an interaction tree under `ansOf σ` keeps the history answered by `σ` (only
  external calls are attempts; resource reads and creations add nothing to it);
* `attemptsS_gen`: the source's attempts under `σ` were answered by `σ`;
* `replay_follows`: **under the run's strategy, a source history whose requests and sent worlds
  agree with the run's, step by step, follows the run's prefix**: every reply was the run's own
  outcome, never the default; `replay_complete`: with as many attempts as the run, it follows the
  whole run (exact consumption).
-/

namespace SolidCore.Refinement.Trace

open SolidCore.Solidity SolidCore.Solidity.Source EvmCompiler.Simulation SolidCore.Refinement

theorem histOf_append : ∀ (a b : List Interaction.Exchange), histOf (a ++ b) = histOf a ++ histOf b
  | [], _ => rfl
  | ⟨.resource _, _⟩ :: a, b => histOf_append a b
  | ⟨.external _ (.call _), _⟩ :: a, b => by
    simp only [List.cons_append, histOf, histOf_append a b]
  | ⟨.external _ (.create _), _⟩ :: a, b => by
    simp only [List.cons_append, histOf, histOf_append a b]

/-- The history `H` was answered by `σ`, step by step. -/
inductive Gen (σ : Strategy) : Hist → Prop where
  | nil : Gen σ []
  | snoc {H : Hist} {r : TReq} {s : World'} :
      Gen σ H → Gen σ (H ++ [(r, s, TOut.seen r s (σ H r s))])

/-- Folding under `ansOf σ` keeps the history answered by `σ`. -/
theorem gen_fold (σ : Strategy) {α : Type} : ∀ (t : SolI α) (h : List Interaction.Exchange)
    (a : α) (h' : List Interaction.Exchange),
    Gen σ (histOf h) → foldAnsT (ansOf σ) h t = some (a, h') → Gen σ (histOf h') := by
  intro t
  induction t with
  | done r =>
    intro h a h' hg e
    cases r with
    | ok v =>
      simp only [foldAnsT, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.2]; exact hg
    | error _ => simp [foldAnsT] at e
  | request q k ih =>
    intro h a h' hg e
    cases q with
    | resource r =>
      simp only [foldAnsT, ansOf] at e
      refine ih _ _ a h' ?_ e
      rw [histOf_append]; simpa [histOf] using hg
    | external world req =>
      cases req with
      | call request =>
        simp only [foldAnsT, ansOf] at e
        refine ih _ _ a h' ?_ e
        rw [histOf_append]
        have hs := Gen.snoc (r := TReq.ofCall request) (s := world) hg
        simpa [TOut.seen, TReq.ofCall_not_create, histOf] using hs
      | create request =>
        simp only [foldAnsT, ansOf] at e
        refine ih _ _ a h' ?_ e
        rw [histOf_append]
        have hs := Gen.snoc (r := TReq.ofCreate request) (s := world) hg
        simpa [TOut.seen, TReq.ofCreate_create, histOf] using hs

theorem callAnsT_gen (σ : Strategy) {fuel : Nat} {table : FunctionTable} {context : Context}
    {function : FunctionDef} {state : State} {args : List Value}
    {p : CallResult × List Interaction.Exchange}
    (e : Source.callAnsT (ansOf σ) fuel table context function state args = some p) :
    Gen σ (histOf p.2) := by
  unfold Source.callAnsT at e
  obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp e
  exact gen_fold σ t [] p.1 p.2 Gen.nil (by simpa using ht)

open SolidCore.Solidity.Source.ABI in
theorem callHist_gen (σ : Strategy) {fuel : Nat} {contract : Contract}
    {base : Context} {state : State} {self sender value : SolidCore.Solidity.Source.Word}
    {calldata : Bytes} {H : Hist}
    (e : Source.callHist (ansOf σ) fuel contract base state self sender value calldata = some H) :
    Gen σ H := by
  unfold Source.callHist at e
  simp only at e
  repeat' split at e
  all_goals first
    | (obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp e; exact callAnsT_gen σ hp)
    | (cases e; exact Gen.nil)

/-- **The source's attempts under `σ` were answered by `σ`.** -/
theorem attemptsS_gen {w : W0} {σ : Strategy} {fuel : Nat} {c : TypeCheck.CheckedContract} {call : Call}
    {H : Hist} (e : Source.attemptsS w σ fuel c call = some H) : Gen σ H := by
  unfold Source.attemptsS at e
  simp only at e
  split at e
  · exact callHist_gen σ e
  · cases e

/-- The requests and sent worlds of `H` agree with the run's, step by step. -/
def StepsAgree (H P : Hist) : Prop :=
  ∀ (k : Nat) (e : TReq × World' × TOut), H[k]? = some e →
    ∃ e' : TReq × World' × TOut, P[k]? = some e' ∧ e.1 = e'.1 ∧ SentAgree e.2.1 e'.2.1

/-- **Replaying the run follows the run.** -/
theorem replay_follows {P : Hist} : ∀ {H : Hist}, Gen (runStrategy P) H → StepsAgree H P →
    Follows H (P.take H.length)
  | _, .nil, _ => by simp only [List.length_nil, List.take_zero]; trivial
  | _, .snoc (H := H) (r := r) (s := s) hg, hs => by
    have hpre : StepsAgree H P := fun k e he =>
      hs k e (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]; exact he)
    have ih := replay_follows hg hpre
    obtain ⟨⟨r', s', o'⟩, he', hr, hsa⟩ :=
      hs H.length (r, s, TOut.seen r s (runStrategy P H r s)) (by simp)
    have hlt : H.length < P.length := (List.getElem?_eq_some_iff.mp he').1
    have hd : P.drop H.length = (r', s', o') :: P.drop (H.length + 1) := by
      rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.mp he').2]
    simp only at hr hsa
    subst hr
    obtain ⟨hreply, hf⟩ := replay_step ih hd hsa
    rw [hreply, List.length_append, List.length_singleton]
    exact hf

/-- **With as many attempts as the run, the replay follows the whole run**: it consumed exactly the
run's attempts, and every reply was the run's own. -/
theorem replay_complete {P H : Hist} (hg : Gen (runStrategy P) H) (hs : StepsAgree H P)
    (hlen : H.length = P.length) : Follows H P := by
  have h := replay_follows hg hs
  rwa [hlen, List.take_of_length_le (Nat.le_refl _)] at h

/-- info: 'SolidCore.Refinement.Trace.replay_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replay_complete

/-- info: 'SolidCore.Refinement.Trace.attemptsS_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms attemptsS_gen

end SolidCore.Refinement.Trace
