import Certify.Translation.Histories
import Verify.Generic.Expected
import Verify.ShapeSpecExport
import Verify.Spec.TreeFrom

/-!
# The user property of a checked translation

A policy is the actual exported bundle, not a verifier verdict. Keep all
the runtime and deployment conclusions of a plain translation. Add the
meaning of every function specification on the independent dispatcher,
every exported stage and the bytecode. A clause's precondition never
narrows the domain of translation.

For each specified function require a successful source execution and an
ABI-typed counterexample to its postcondition as a *predicate*. The latter
is a hypothetical bad output, not a counterexample to the program.
Neither a contradictory requirement nor a tautology will do. A missing
succeeds-if clause leaves the universal postcondition conditional on
success. It does not excuse a function that always reverts.
-/

namespace Certify.Translation.Policy
open SolarTV SolidCore.Refinement SolidCore.Refinement.Universal SolidCore.Refinement.Generic
open SolidCore.Solidity.TypeCheck SolidCore.Spec SolidCore.Verify.AnyCaller

/-- The two witnesses share the same concrete call and pre-state. -/
def Active (c : CheckedContract) (b : Bundle) (f : FnSpec) : Prop :=
  ∃ call args pre, Certificate.valid c call ∧ Pre b f (ctxOfCallFrom callerAddress call) pre call args ∧
    (∃ o, SourceResult c callerAddress call o ∧ o.success = true) ∧
    b.satAll f.succeedsIf (mkEnv (ctxOfCallFrom callerAddress call) args [] pre pre) ∧
    ∃ (bad : List Nat) (ret : List Int) (σ : List (Nat × Nat)), bad.length = f.rets.length ∧
      (∀ w ∈ bad, w < 2 ^ 256) ∧ decodeWords f.rets bad = some ret ∧
      ¬ b.satAll f.ensures (mkEnv (ctxOfCallFrom callerAddress call) args ret pre
        { pre with storage := slotValue σ, time := (ctxOfCallFrom callerAddress call).timestamp })

def Coverage (c : CheckedContract) (b : Bundle) : Prop :=
  b.spec.specs ≠ [] ∧ ∀ f ∈ b.spec.specs, Active c b f

/-- The scope of this automatic route. Unsupported ghost transitions
and opaque functions must not turn into uninterpreted assumptions. -/
def supported (b : Bundle) : Bool :=
  b.WF && (b.spec.ctor.all fun cs =>
    Term.ClosedList b.spec.fns b.fuel cs.requires && Term.ClosedList b.spec.fns b.fuel cs.ensures) &&
    b.spec.ghosts.isEmpty && b.spec.fns.all (fun f => !f.isOpaque) &&
    b.spec.specs.all (fun f => f.ghostSets.isEmpty && !f.payable)

def Establishes (c : CheckedContract) (b : Bundle) (f : FnSpec) : Prop :=
  OnCalls c fun a call => ∀ args pre, Pre b f (ctxOfCallFrom a call) pre call args →
    ∃ o, SourceResult c a call o ∧ Post b f (ctxOfCallFrom a call) pre pre.ghost o args

/-- The VC for a given selector can be solved using any proof method. -/
def Entry (s : Subject) (b : Bundle) (f : FnSpec) : Prop :=
  ∀ c, CheckedInput.contract s.unit s.contract = .ok c → s.Preserves →
    Active c b f ∧ Establishes c b f

/-- Reuse the ordinary certification target for every resource bound
published by the translation. The semantics receives the whole storage. -/
def AtBound (s : Subject) (c : CheckedContract) (b : Bundle) (g : Nat) : Prop :=
  ∀ ctx : SolidCore.Verify.Generic.Context, ctx.Ok →
    SolidCore.Verify.Generic.CertifiedAt (Loop.solidCoreRuntimeFrom ctx.caller s.w.fuel) c ctx s.bytes
      (Certificate.valid c) (Shapes.bundleAllowed b (ctxOfCallFrom ctx.caller))
      (Shapes.bundlePost b (ctxOfCallFrom ctx.caller) Shapes.idStep) (fun _ => g)

def Statement (s : Subject) (x : Option CreationInput) (b : Bundle) : Prop :=
  s.Claim x ∧ (supported b = true ∧ Initialized s x b) ∧
    ∃ c, CheckedInput.contract s.unit s.contract = .ok c ∧ Coverage c b ∧
      Carries s c b ∧ Tracked s x c b ∧ ∀ g, s.bound = some g → AtBound s c b g

def Scope (s : Subject) (x : Option CreationInput) (b : Bundle) : Prop :=
  s.Scope x ∧ Initialized s x b ∧ ∃ c, CheckedInput.contract s.unit s.contract = .ok c ∧ Coverage c b

variable {s : Subject} {c : CheckedContract} {b : Bundle} {x : Option CreationInput}

theorem covered (h : Statement s x b) : Scope s x b := by
  obtain ⟨claim, ⟨_, init⟩, c, checked, alive, _⟩ := h
  exact ⟨Subject.Claim.inhabited s x claim, init, c, checked, alive⟩

/-- This is an actual successful call, not just a model of the input conditions.
It succeeds in the independent semantics and every exported row, as well as
at every sufficiently large gas budget in the selected runtime. -/
def Realized (s : Subject) (c : CheckedContract) (b : Bundle) (f : FnSpec) : Prop :=
  ∃ call args pre, ∃ o : Observable, Certificate.valid c call ∧
    Pre b f (ctxOfCallFrom callerAddress call) pre call args ∧
    b.satAll f.succeedsIf (mkEnv (ctxOfCallFrom callerAddress call) args [] pre pre) ∧
    o.success = true ∧ SourceResult c callerAddress call o ∧
    Post b f (ctxOfCallFrom callerAddress call) pre pre.ghost o args ∧
    (∀ r ∈ s.stages, rowResult r callerAddress call o) ∧
    ∃ n, ∀ g ≥ n, Final.Target.runWithFrom callerAddress g s.bytes call = some o

theorem realized (h : Statement s x b) (decl : CheckedInput.contract s.unit s.contract = .ok c) :
    ∀ f ∈ b.spec.specs, Realized s c b f := by
  obtain ⟨_, _, d, hd, ⟨_, live⟩, holds, _⟩ := h
  cases hd.symm.trans decl
  intro f hf
  obtain ⟨call, args, pre, valid, hp, ⟨o, src, ok⟩, trigger, _⟩ := live f hf
  obtain ⟨t, ht, post, every, paid⟩ :=
    holds callerAddress (by decide) (by decide) call valid f hf args pre hp
  cases SourceResult.unique src ht
  exact ⟨call, args, pre, o, valid, hp, trigger, ok, src, post, every, paid⟩

/-- info: 'Certify.Translation.Policy.realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realized

theorem carry (h : s.Preserves) (hc : CheckedInput.contract s.unit s.contract = .ok c)
    (hs : ∀ f ∈ b.spec.specs, Establishes c b f) : Carries s c b := by
  obtain ⟨d, hd, _, _, every, endToEnd⟩ := h
  cases hd.symm.trans hc
  intro a ha hn call valid f hf args pre hp
  obtain ⟨o, src, post⟩ := hs f hf a ha hn call valid args pre hp
  exact ⟨o, src, post, fun r mem => (every r mem a ha hn call valid o).mp src,
    (endToEnd a ha hn call valid o).1 src⟩

theorem atBound (h : s.Guarantee) (hc : CheckedInput.contract s.unit s.contract = .ok c)
    (hs : ∀ f ∈ b.spec.specs, Establishes c b f)
    (g : Nat) (hg : s.bound = some g) : AtBound s c b g := by
  obtain ⟨d, hd, _, tr, run, _, bounds⟩ := (h.2.2 g hg).1
  cases hd.symm.trans hc
  simp only [Subject.Resources, hg] at bounds
  obtain ⟨rfl, compiled, _⟩ := bounds
  rintro ⟨a⟩ ⟨ha, hn⟩
  have spec : Holds (Loop.solidCoreRuntimeFrom a s.w.fuel) c (Certificate.valid c) b
      (ctxOfCallFrom a) Shapes.idStep := by
    intro f hf call v args pre hp
    obtain ⟨o, src, post⟩ := hs f hf a ha hn call v args pre hp
    obtain ⟨t, hit, _⟩ := run a ha hn call v
    exact ⟨o, hit.trans (congrArg some (SourceResult.unique ⟨s.w.fuel, hit⟩ src)), post⟩
  refine ⟨⟨tr.inhabited, ?_, ?_, ?_⟩, Shapes.allowed_of_holds (fun _ h => h) spec,
    Shapes.meets_of_bundle (fun _ h => h) spec⟩
  · intro gas _ call valid obs target
    obtain ⟨out, hr, _, _, _, back⟩ := run a ha hn call valid
    exact (back gas obs target).imp (fun e => hr.trans (congrArg some e.symm)) And.left
  · exact fun call valid => (run a ha hn call valid).imp fun _ h => ⟨h.1, trivial⟩
  · intro call valid
    obtain ⟨_, src, _, _, paid, _⟩ := run a ha hn call valid
    exact ⟨(compiled.resources call valid).1, fun gas ge _ => (paid gas ge).trans src.symm⟩

theorem compose (s : Subject) (x : Option CreationInput) (b : Bundle)
    (translation : s.Claim x) (ok : supported b = true) (init : Initialized s x b)
    (nonempty : b.spec.specs ≠ []) (all : ∀ f ∈ b.spec.specs, Entry s b f) :
    Statement s x b := by
  have keep := translation.1.1.1
  obtain ⟨c, checked, _⟩ := keep
  have proof := fun f hf => all f hf c checked translation.1.1.1
  have hs := fun f hf => (proof f hf).2
  have hc := carry translation.1.1.1 checked hs
  exact ⟨translation, ⟨ok, init⟩, c, checked, ⟨nonempty, fun f hf => (proof f hf).1⟩,
    hc, tracked translation.1.1 checked init hc, atBound translation.1.1 checked hs⟩

theorem nil (s : Subject) (b : Bundle) : ∀ f ∈ ([] : List FnSpec), Entry s b f := by simp

theorem cons (s : Subject) (b : Bundle) (f : FnSpec) (fs : List FnSpec)
    (h : Entry s b f) (t : ∀ x ∈ fs, Entry s b x) : ∀ x ∈ f :: fs, Entry s b x := by
  simpa [h] using t

/-- info: 'Certify.Translation.Policy.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered
/-- info: 'Certify.Translation.Policy.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compose
/-- info: 'Certify.Translation.Policy.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cons

end Certify.Translation.Policy
