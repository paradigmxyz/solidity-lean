import Certify.Translation.StateOnly
import Certify.Translation.Initialize

/-!
# Carry an invariant from the creation frame through successive calls

On entry the client must discharge any function-specific requirements.
It need **not** assume a contract invariant on any call. A failed call
rolls back even if it had no applicable spec. A successful call must be
covered by at least one spec; a property on one method is not a property
of another method that can change the storage.

The distinction between gas scopes matters. At a sufficient budget
all clauses apply, including succeeds-if. At any other gas budget
the only additional outcome is an inert failure.
-/

namespace Certify.Translation.Policy
open SolidCore.Solidity.TypeCheck SolidCore.Spec SolidCore.Verify.AnyCaller
open SolidCore.Refinement SolarTV

def Carries (s : Subject) (c : CheckedContract) (b : Bundle) : Prop :=
  OnCalls c fun a call => ∀ f ∈ b.spec.specs, ∀ args pre,
    Pre b f (ctxOfCallFrom a call) pre call args →
      ∃ o, SourceResult c a call o ∧ Post b f (ctxOfCallFrom a call) pre pre.ghost o args ∧
        (∀ r ∈ s.stages, rowResult r a call o) ∧
        ∃ n, ∀ gas ≥ n, Final.Target.runWithFrom a gas s.bytes call = some o

def before (e : Interaction) : State :=
  ⟨slotValue e.call.storage, Ghost.zero, (ctxOfCallFrom e.sender e.call).timestamp⟩

def Guard (b : Bundle) (e : Interaction) (f : FnSpec) (args : List Int) : Prop :=
  Decodes f e.call args ∧
    b.satAll f.requires (mkEnv (ctxOfCallFrom e.sender e.call) args [] (before e) (before e))

def Covered (b : Bundle) (es : List Interaction) : Prop :=
  ∀ e ∈ es, e.result.success = true → ∃ f ∈ b.spec.specs, ∃ args, Guard b e f args

def Satisfies (b : Bundle) (e : Interaction) : Prop :=
  ∀ f ∈ b.spec.specs, ∀ args, Guard b e f args →
    Post b f (ctxOfCallFrom e.sender e.call) (before e) Ghost.zero e.result args

/-- For every allowed history, without a gas premise, the state
invariants hold before and after every transaction. This includes failed
calls and calls with different senders. For histories above their gas
threshold the fallback to inert failure is not needed. -/
def Tracked (s : Subject) (x : Option CreationInput) (c : CheckedContract) (b : Bundle) : Prop :=
  b.spec.invariants.all stateOnly = true → ∀ init, x = some init → ∃ obs,
    ethLib.run init.bytes deployCall = some obs ∧ obs.success = true ∧ HoldsAt b obs.storage ∧
    ∀ es, Covered b es →
      (History c (AnyGas s.bytes) obs.storage es → ∀ e ∈ es,
        HoldsAt b (slotValue e.call.storage) ∧ HoldsAt b e.result.storage ∧
        (Satisfies b e ∨ Shapes.Inert e.call e.result)) ∧
      ((∃ n, History c (Above s.bytes n) obs.storage es) →
        ∀ e ∈ es, Satisfies b e)

variable {s : Subject} {x : Option CreationInput} {c : CheckedContract}
  {b : Bundle} {es : List Interaction} {σ : Storage} {e : Interaction}

private theorem rollback (hit : e.Holds (SourceResult c)) (failed : e.result.success = false) :
    e.result.storage = slotValue e.call.storage := by
  obtain ⟨fuel, ran⟩ := hit
  simp only [SolidCore.Refinement.Generic.Loop.runtimeRunFrom, Option.map_eq_some_iff] at ran
  obtain ⟨out, _, eq⟩ := ran
  have bad : out.success = false := (congrArg Observable.success eq).trans failed
  rw [← eq]
  simp [SolidCore.Refinement.Source.observe, bad]

private theorem applySpec (hc : Carries s c b) (inScope : e.Allowed c)
    (start : HoldsAt b (slotValue e.call.storage)) (ran : e.Holds (SourceResult c)) :
    Satisfies b e := by
  intro f hf args guard
  have hp : Pre b f (ctxOfCallFrom e.sender e.call) (before e) e.call args :=
    ⟨guard.1, rfl, Int.le_refl _, guard.2, start _ _ _ _ rfl⟩
  obtain ⟨o, hit, post, _⟩ := hc _ inScope.1 inScope.2.1 _ inScope.2.2 f hf args (before e) hp
  exact SourceResult.unique hit ran ▸ post

private theorem afterCall (hc : Carries s c b) (stable : b.spec.invariants.all stateOnly = true)
    (start : HoldsAt b (slotValue e.call.storage)) (inScope : e.Allowed c)
    (specified : e.result.success = true → ∃ f ∈ b.spec.specs, ∃ args, Guard b e f args)
    (ran : e.Holds (MayFail (SourceResult c))) : HoldsAt b e.result.storage := by
  rcases ran with src | inert
  · cases ok : e.result.success with
    | false => rwa [rollback src ok]
    | true =>
      obtain ⟨f, hf, args, guard⟩ := specified ok
      obtain ⟨_, _, _, post⟩ := (applySpec hc inScope start src _ hf _ guard).1 ok
      exact holdsAt stable post
  · rwa [inert.2.1]

private theorem consecutive (hc : Carries s c b) (stable : b.spec.invariants.all stateOnly = true)
    (start : HoldsAt b σ) (covered : Covered b es)
    (ran : History c (MayFail (SourceResult c)) σ es) :
    ∀ e ∈ es, HoldsAt b (slotValue e.call.storage) ∧ HoldsAt b e.result.storage := by
  induction es generalizing σ with
  | nil => simp
  | cons e es ih =>
    obtain ⟨link, hits⟩ := ran
    rw [Linked] at link
    have pre : HoldsAt b (slotValue e.call.storage) := link.1.symm ▸ start
    obtain ⟨inScope, outcome⟩ := hits _ List.mem_cons_self
    have post := afterCall hc stable pre inScope (covered _ List.mem_cons_self) outcome
    intro t mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨pre, post⟩
    · exact ih post (fun _ h => covered _ (List.mem_cons_of_mem _ h))
        ⟨link.2, fun _ h => hits _ (List.mem_cons_of_mem _ h)⟩ _ later

theorem tracked (g : s.Guarantee) (decl : CheckedInput.contract s.unit s.contract = .ok c)
    (first : Initialized s x b) (hc : Carries s c b) : Tracked s x c b := by
  intro stable init chosen
  obtain ⟨_, d, o, _, installed, same, sat, _⟩ := first.2 init chosen
  obtain ⟨_, _, _, ran, ok, _⟩ := installed
  have start : HoldsAt b o.storage := same ▸ holdsAt stable sat
  refine ⟨o, ran, ok, start, ?_⟩
  intro es cover
  constructor
  · intro actual e mem
    have hist := g.1.anyGas decl actual
    obtain ⟨pre, post⟩ := consecutive hc stable start cover hist e mem
    exact ⟨pre, post, (hist.2 e mem).2.imp_left (applySpec hc (hist.2 e mem).1 pre)⟩
  · intro paid e mem
    have src := (g.history decl).mpr paid
    have extra : History c (MayFail (SourceResult c)) o.storage es :=
      ⟨src.1, fun u hu => ⟨(src.2 u hu).1, .inl (src.2 u hu).2⟩⟩
    exact applySpec hc (src.2 e mem).1 (consecutive hc stable start cover extra e mem).1 (src.2 e mem).2

/-- info: 'Certify.Translation.Policy.tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tracked

end Certify.Translation.Policy
