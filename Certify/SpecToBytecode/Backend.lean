import Certify.WP.Refine
import SolarTV.Composition

/-! # The backend chain in WP form

solar-tv's stage files prove each pass of the backend as one run equation: at fuels the kernel's
evaluation reaches, the pass's input and output give the same result on every call
(`sched_run`, `evm1_run`, …, and `stage0_ends` for the first lowered MIR). Today each contract's
`Proofs/Stages.lean` chains them through `stage_of_runs`, `ends_of_runs` and `mir_to_evmir`, as
generated text. Here the chain is data (`Chain`: the programs and their fuels), its run equations
are one proposition (`Chain.Runs`), and the composition is proved once:

* `refines_of_runs` turns one run equation into WP refinement (`SolarTV.WP.Refines`): every
  `Agree`-closed postcondition the input guarantees, the output guarantees;
* `layerRuns_steps` chains a layer's passes into `RefinesSteps`;
* `Chain.Runs.refines` composes the MIR passes, scheduling and the EVM IR passes with
  `SolarTV.WP.mir_to_evmir_refines`: the composition happens in WP form;
* `Chain.Runs.stage` reads it back as today's `Stage` (`SolarTV.WP.stage_of_refines`, which is
  `refines_iff_certified` then `stage_of_certified`), and `Chain.Runs.final_ends` gives the final EVM IR's
  fuel, which the gas bound reads;
* `Chain.Runs.spec` is `SolarTV.WP.Refines.spec` through the chain: a property of the observable the
  first lowered MIR guarantees, the final EVM IR's run has.

A contract's proof gives `Chain.Runs` as the tuple of its run lemmas; nothing else of the chain is
per contract. -/

namespace Certify.SpecToBytecode

open SolarTV SolarTV.Machine SolarTV.WP

/-- **One pass from its run equation, in WP form**: when `p` ends at fuel `n` on every call of the
scope and gives there what `q` gives at fuel `m`, `q` WP-refines `p` (exactly: the ends are equal,
so the closure of the postcondition is not used). -/
theorem refines_of_runs {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog}
    {scope : Call → Prop} {n m : Nat}
    (ends : ∀ call, scope call → (A.run o p call n).isSome = true)
    (same : ∀ call, scope call → A.run o p call n = B.run o q call m) :
    Refines A B o p q scope := by
  intro call inScope Q _ ⟨r, hr, hq⟩
  obtain ⟨r0, h0⟩ := Option.isSome_iff_exists.mp (ends call inScope)
  have e : r = r0 := A.ends_unique hr ⟨n, h0⟩
  subst e
  exact ⟨r, ⟨m, (same call inScope) ▸ h0⟩, hq⟩

/-- **One pass from its certificate, in WP form**: a pass the stage files prove as SolarTV's
`Certified` on every call (cut-point passes: segment simulations, any number of loop iterations)
is WP refinement on every scope (`refines_iff_certified`). A backend mixes such passes with
`refines_of_runs` ones freely in one `RefinesSteps` tuple for `mir_to_evmir_refines`. -/
theorem refines_of_certified {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog}
    (h : Certified A B o p q (fun _ => True)) (scope : Call → Prop) : Refines A B o p q scope :=
  refines_iff_certified.mpr fun call _ => h call trivial

/-- WP refinement holds on any narrower scope. -/
theorem refines_mono {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog}
    {scope narrower : Call → Prop} (h : Refines A B o p q scope)
    (within : ∀ call, narrower call → scope call) : Refines A B o p q narrower :=
  fun call inScope => h call (within call inScope)

/-- The last program of a chain and its fuel. -/
def lastOf {α : Type} (x : α × Nat) (rest : List (α × Nat)) : α × Nat :=
  (x :: rest).getLast (List.cons_ne_nil _ _)

theorem lastOf_cons {α : Type} (x y : α × Nat) (rest : List (α × Nat)) :
    lastOf x (y :: rest) = lastOf y rest := by
  simp only [lastOf, List.getLast_cons_cons]

theorem getLast_fst {α : Type} : ∀ (x : α × Nat) (rest : List (α × Nat)),
    (x.1 :: rest.map Prod.fst).getLast (List.cons_ne_nil _ _) = (lastOf x rest).1
  | _, [] => rfl
  | x, y :: rest => by
    rw [lastOf_cons, ← getLast_fst y rest]
    simp only [List.map_cons, List.getLast_cons_cons]

/-- Each program of a layer's chain, at its fuel, runs every call as the one before it at its own:
the run lemmas of the chain's passes, one conjunct each. -/
def LayerRuns (L : Layer) (o : Oracle) (call : Call) : L.Prog × Nat → List (L.Prog × Nat) → Prop
  | _, [] => True
  | (p, n), (q, m) :: rest => L.run o p call n = L.run o q call m ∧ LayerRuns L o call (q, m) rest

/-- **A layer's chain of passes in WP form**, and the first program's run as the last's. -/
theorem layerRuns_steps {L : Layer} {o : Oracle} {scope : Call → Prop} :
    ∀ (x : L.Prog × Nat) (rest : List (L.Prog × Nat)),
      (∀ call, (L.run o x.1 call x.2).isSome = true) → (∀ call, LayerRuns L o call x rest) →
      RefinesSteps L o scope (x.1 :: rest.map Prod.fst) ∧
        (∀ call, L.run o x.1 call x.2 = L.run o (lastOf x rest).1 call (lastOf x rest).2) ∧
        ∀ call, (L.run o (lastOf x rest).1 call (lastOf x rest).2).isSome = true
  | x, [], ends, _ => ⟨trivial, fun _ => rfl, ends⟩
  | (p, n), (q, m) :: rest, ends, runs => by
    have hq : ∀ call, (L.run o q call m).isSome = true := fun call => (runs call).1 ▸ ends call
    obtain ⟨steps, eq, last⟩ := layerRuns_steps (scope := scope) (q, m) rest hq (fun call => (runs call).2)
    refine ⟨⟨refines_of_runs (n := n) (m := m) (fun call _ => ends call)
      (fun call _ => (runs call).1), steps⟩, fun call => ?_, fun call => ?_⟩
    · rw [lastOf_cons]
      exact (runs call).1.trans (eq call)
    · rw [lastOf_cons]
      exact last call

/-- **The backend of one contract, as data**: the first lowered MIR and its fuel, each MIR pass's
output with its fuel, the scheduled EVM IR with its fuel and each EVM IR pass's output with its
fuel. -/
structure Chain where
  mir : MIR.Lowered.Module
  mirFuel : Nat
  mirPasses : List (MIR.Lowered.Module × Nat) := []
  sched : EVM.Program.Program
  schedFuel : Nat
  passes : List (EVM.Program.Program × Nat)

/-- The final EVM IR and its fuel. -/
def Chain.final (ch : Chain) : EVM.Program.Program × Nat :=
  lastOf (ch.sched, ch.schedFuel) ch.passes

/-- The MIR the backend schedules and its fuel. -/
def Chain.scheduledFrom (ch : Chain) : MIR.Lowered.Module × Nat :=
  lastOf (ch.mir, ch.mirFuel) ch.mirPasses

/-- The chain as solar-tv's `Compilation`. -/
def Chain.compilation (ch : Chain) : Compilation :=
  ⟨ch.mir, ch.mirPasses.map Prod.fst, ch.sched, ch.passes.map Prod.fst⟩

/-- **The run lemmas of the chain under one oracle**: the first lowered MIR ends at its fuel, and
each pass's output runs every call as its input. These are exactly the stage files' `*_ends` and
`*_run` theorems. -/
structure Chain.Runs (ch : Chain) (o : Oracle) : Prop where
  ends : ∀ call, (MIR.Lowered.Module.run o ch.mir call ch.mirFuel).isSome = true
  mirPasses : ∀ call, LayerRuns MIR.Lowered.moduleLayer o call (ch.mir, ch.mirFuel) ch.mirPasses
  sched : ∀ call, MIR.Lowered.Module.run o ch.scheduledFrom.1 call ch.scheduledFrom.2 =
    EVM.Program.run o ch.sched call ch.schedFuel
  passes : ∀ call, LayerRuns EVM.Program.layer o call (ch.sched, ch.schedFuel) ch.passes

theorem Chain.compilation_scheduledFrom (ch : Chain) :
    ch.compilation.scheduledFrom = ch.scheduledFrom.1 :=
  getLast_fst (ch.mir, ch.mirFuel) ch.mirPasses

theorem Chain.compilation_evmir (ch : Chain) : ch.compilation.evmir = ch.final.1 :=
  getLast_fst (ch.sched, ch.schedFuel) ch.passes

theorem Chain.Runs.mir_ends {ch : Chain} {o : Oracle} (h : ch.Runs o) :
    ∀ call, (MIR.Lowered.Module.run o ch.scheduledFrom.1 call ch.scheduledFrom.2).isSome = true := by
  exact (layerRuns_steps (scope := fun _ => True) _ _ h.ends h.mirPasses).2.2

theorem Chain.Runs.sched_ends {ch : Chain} {o : Oracle} (h : ch.Runs o) :
    ∀ call, (EVM.Program.run o ch.sched call ch.schedFuel).isSome = true := by
  intro call
  rw [← h.sched call]
  exact h.mir_ends call

/-- **The backend in WP form**: the final EVM IR WP-refines the first lowered MIR on every scope,
composed pass by pass by `mir_to_evmir_refines`. -/
theorem Chain.Runs.refines {ch : Chain} {o : Oracle} (h : ch.Runs o) (scope : Call → Prop) :
    Refines MIR.Lowered.moduleLayer EVM.Program.layer o ch.mir ch.final.1 scope := by
  obtain ⟨msteps, -, -⟩ := layerRuns_steps (scope := scope) _ _ h.ends h.mirPasses
  obtain ⟨esteps, -, -⟩ := layerRuns_steps (scope := scope) _ _ h.sched_ends h.passes
  have hsched : Refines MIR.Lowered.moduleLayer EVM.Program.layer o ch.compilation.scheduledFrom
      ch.compilation.scheduled scope := by
    rw [Chain.compilation_scheduledFrom]
    exact refines_of_runs (n := ch.scheduledFrom.2) (m := ch.schedFuel)
      (fun call _ => h.mir_ends call) (fun call _ => h.sched call)
  have := mir_to_evmir_refines o scope ch.compilation msteps hsched esteps
  rwa [Chain.compilation_evmir] at this

/-- The backend as today's `Stage`, read off its WP form. -/
theorem Chain.Runs.stage {ch : Chain} {o : Oracle} (h : ch.Runs o) (scope : Call → Prop) :
    Stage (mirSem o) (evmirSem o) ch.mir ch.final.1 scope :=
  stage_of_refines (h.refines scope)

/-- The final EVM IR ends within its fuel on every call. -/
theorem Chain.Runs.final_ends {ch : Chain} {o : Oracle} (h : ch.Runs o) :
    ∀ call, (EVM.Program.run o ch.final.1 call ch.final.2).isSome = true := by
  exact (layerRuns_steps (scope := fun _ => True) _ _ h.sched_ends h.passes).2.2

/-- **Specification transfer through the backend** (`SolarTV.WP.Refines.spec`): a property of the
observable the first lowered MIR guarantees on a call, the final EVM IR's run has. -/
theorem Chain.Runs.spec {ch : Chain} {o : Oracle} (h : ch.Runs o) {scope : Call → Prop} {call : Call}
    (inScope : scope call) {P : Observable → Prop}
    (src : LWp MIR.Lowered.moduleLayer o ch.mir call (fun r => P (observe call r.2 r.1))) :
    ∃ obs, (EVM.Program.layer.sem o).run ch.final.1 call = some obs ∧ P obs :=
  (h.refines scope).spec inScope src

/-- info: 'Certify.SpecToBytecode.Chain.Runs.refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chain.Runs.refines

end Certify.SpecToBytecode
