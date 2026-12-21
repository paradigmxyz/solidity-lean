import Certify.Translation.Compiler

/-!
# Universal arbitrary-property certification on emitted EVM bytecode

Translation validation (`Certify.Translation.Implements`) establishes exact semantic
agreement between the independent SolidCore source semantics (`SourceResult`) and
the emitted EVM runtime bytecode (`Final.Target.runWithFrom`) without baking in any
specification DSL.

This module lifts `Implements.transfer` to three general, axiom-clean certification
interfaces for **any** Lean proposition:

1. **Single-call arbitrary properties (`CertifiedProperty`):** Transfer any Lean proof
   of `P a call out` on `SourceResult` to exact bytecode guarantees at `gas ≥ g`
   (including guaranteed termination and exact result), at arbitrary gas for every
   succeeding run, and with the `Shapes.Inert` low-gas disjunction at arbitrary gas.
2. **Relational / hyperproperties (`CertifiedRelation`, `CertifiedHyperproperty`):**
   Transfer any 2-call relation `R a₁ call₁ out₁ a₂ call₂ out₂` (monotonicity,
   commutativity, non-interference, scaling laws, caller independence) — or any
   `ι`-indexed family of calls — directly from `SourceResult` to the exact bytecode.
3. **Multi-call inductive state invariants (`CertifiedTraceInvariant`,
   `CertifiedTraceRelation`):** Execute an arbitrary finite transaction trace
   `List (Nat × Call × Nat)` step-by-step on `Final.Target.runWithFrom`, threading
   each step's post-storage into the next call's storage. Any storage invariant
   `Inv : (Nat → Nat) → Prop` (or reflexive-transitive transition relation) preserved
   by `SourceResult` holds inductively after **any** finite sequence of calls at **any**
   gas budgets — even below the gas bound, because low-gas failures are `Shapes.Inert`
   and leave storage unchanged.
-/

namespace Certify.Translation
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal
open SolidCore.Refinement.Generic SolarTV

section Helpers

variable {unit : SourceUnit} {name : String} {bytes : ByteArray} {g : Nat}
  {c : TypeCheck.CheckedContract} {a : Nat} {call : Call}

/-- Recover `SourceResult` from any bytecode run that either has adequate gas
(`g ≤ gas`) or succeeds (`out.success = true`), directly via `Implements.transfer`. -/
theorem Implements.sourceResult_of_run (hx : Implements unit name bytes g)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (ha : a < 2 ^ 160) (hne : a ≠ selfAddress) (hc : Certificate.valid c call)
    {gas : Nat} {out : Observable}
    (run : Final.Target.runWithFrom a gas bytes call = some out)
    (budget : g ≤ gas ∨ out.success = true) : SourceResult c a call out :=
  hx.transfer decl ha hne hc (SourceResult c) (fun _ h => h) run budget

/-- At any adequate gas budget (`g ≤ gas`), the exact emitted bytecode produces
`some out` if and only if the independent source semantics produces `out`. -/
theorem Implements.run_iff_sourceResult (hx : Implements unit name bytes g)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (ha : a < 2 ^ 160) (hne : a ≠ selfAddress) (hc : Certificate.valid c call)
    {gas : Nat} (hgas : g ≤ gas) {out : Observable} :
    Final.Target.runWithFrom a gas bytes call = some out ↔ SourceResult c a call out := by
  constructor
  · intro run
    exact hx.sourceResult_of_run decl ha hne hc run (Or.inl hgas)
  · intro src
    obtain ⟨_, _, hdecl, _, every⟩ := hx
    cases hdecl.symm.trans decl
    obtain ⟨obs, hsrc, hhi, _⟩ := every a ha hne call hc
    rw [src.unique hsrc]
    exact hhi gas hgas

/-- A reverting call in the independent SolidCore source semantics preserves storage. -/
theorem SourceResult.storage_of_revert {c : TypeCheck.CheckedContract} {a : Nat}
    {call : Call} {out : Observable}
    (hs : SourceResult c a call out) (hrev : out.success = false) :
    out.storage = slotValue call.storage := by
  obtain ⟨fuel, hrun⟩ := hs
  simp only [Loop.runtimeRunFrom, Option.map_eq_some_iff] at hrun
  obtain ⟨res, _, rfl⟩ := hrun
  simp only [Source.observe] at hrev ⊢
  funext slot
  simp [hrev]

end Helpers

/-! ## 1. Single-call arbitrary property certificate -/

/-- Exact bytecode certification of an arbitrary single-call Lean property `P`
against emitted runtime bytes `bytes` with uniform gas bound `g`. -/
structure CertifiedProperty (c : TypeCheck.CheckedContract) (bytes : ByteArray) (g : Nat)
    (P : Nat → Call → Observable → Prop) : Prop where
  /-- The uniform gas bound fits in 64-bit EVM gas. -/
  bound_lt : g < 2 ^ 64
  /-- The valid call domain is inhabited (rules out vacuous certificates). -/
  inhabited : ∃ call, Certificate.valid c call
  /-- Guaranteed termination and exact source result at every `gas ≥ g`, satisfying `P`. -/
  terminates : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
    ∃ obs, SourceResult c a call obs ∧ P a call obs ∧
      ∀ gas ≥ g, Final.Target.runWithFrom a gas bytes call = some obs
  /-- Every bytecode execution at `gas ≥ g` satisfies `P`. -/
  adequate : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
    ∀ gas out, g ≤ gas → Final.Target.runWithFrom a gas bytes call = some out → P a call out
  /-- Every succeeding bytecode execution at arbitrary `gas` (even below `g`) satisfies `P`. -/
  succeeding : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
    ∀ gas out, Final.Target.runWithFrom a gas bytes call = some out →
      out.success = true → P a call out
  /-- At arbitrary `gas`, any bytecode run either satisfies `P` or is an inert low-gas failure. -/
  at_any_gas : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
    ∀ gas out, Final.Target.runWithFrom a gas bytes call = some out →
      P a call out ∨ (Shapes.Inert call out ∧ gas < g)

/-- Combine `adequate` and `succeeding` in the same disjunctive shape as `Implements.transfer`. -/
theorem CertifiedProperty.of_adequate_or_succeeding {c : TypeCheck.CheckedContract}
    {bytes : ByteArray} {g : Nat} {P : Nat → Call → Observable → Prop}
    (hp : CertifiedProperty c bytes g P)
    {a : Nat} (ha : a < 2 ^ 160) (hne : a ≠ selfAddress)
    {call : Call} (hc : Certificate.valid c call)
    {gas : Nat} {out : Observable}
    (run : Final.Target.runWithFrom a gas bytes call = some out)
    (budget : g ≤ gas ∨ out.success = true) : P a call out :=
  budget.elim (fun hge => hp.adequate a ha hne call hc gas out hge run)
    (fun hok => hp.succeeding a ha hne call hc gas out run hok)

/-- Transport ANY single-call Lean property `P` proved on `SourceResult` to the exact
emitted EVM bytecode from `Implements`. -/
theorem Implements.certifyProperty {unit : SourceUnit} {name : String} {bytes : ByteArray}
    {g : Nat} {c : TypeCheck.CheckedContract}
    (hx : Implements unit name bytes g)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (P : Nat → Call → Observable → Prop)
    (source : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      ∀ out, SourceResult c a call out → P a call out) :
    CertifiedProperty c bytes g P := by
  obtain ⟨hbound, _, hdecl, hinh, every⟩ := hx
  cases hdecl.symm.trans decl
  have hx' : Implements unit name bytes g := ⟨hbound, c, decl, hinh, every⟩
  refine ⟨hbound, hinh, ?_, ?_, ?_, ?_⟩
  · intro a ha hne call hc
    obtain ⟨obs, hsrc, hhi, _⟩ := every a ha hne call hc
    exact ⟨obs, hsrc, source a ha hne call hc obs hsrc, hhi⟩
  · intro a ha hne call hc gas out hge run
    exact hx'.transfer decl ha hne hc P (source a ha hne call hc) run (Or.inl hge)
  · intro a ha hne call hc gas out run hok
    exact hx'.transfer decl ha hne hc P (source a ha hne call hc) run (Or.inr hok)
  · intro a ha hne call hc gas out run
    obtain ⟨obs, hsrc, _, hback⟩ := every a ha hne call hc
    rcases hback gas out run with rfl | hfail
    · exact Or.inl (source a ha hne call hc out hsrc)
    · exact Or.inr hfail

/-- End-to-end single-call property certification directly from a checked `Subject`. -/
theorem Subject.certifyProperty (s : Subject) (hcheck : s.check = true)
    {g : Nat} (hbound : s.bound = some g)
    {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (P : Nat → Call → Observable → Prop)
    (source : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      ∀ out, SourceResult c a call out → P a call out) :
    CertifiedProperty c s.bytes g P :=
  (Subject.implements (Subject.of_check s hcheck) hbound).certifyProperty decl P source

/-! ## 2. Relational and general hyperproperty certificates -/

/-- Exact bytecode certification of an arbitrary 2-call relational property / hyperproperty `R`
(e.g., monotonicity, commutativity, non-interference, scaling laws, caller independence)
against emitted runtime bytes `bytes` with uniform gas bound `g`. -/
structure CertifiedRelation (c : TypeCheck.CheckedContract) (bytes : ByteArray) (g : Nat)
    (R : Nat → Call → Observable → Nat → Call → Observable → Prop) : Prop where
  /-- The uniform gas bound fits in 64-bit EVM gas. -/
  bound_lt : g < 2 ^ 64
  /-- The valid call domain is inhabited. -/
  inhabited : ∃ call, Certificate.valid c call
  /-- Both valid calls terminate at `gas ≥ g` with their exact source observables satisfying `R`. -/
  terminates :
    ∀ a₁, a₁ < 2 ^ 160 → a₁ ≠ selfAddress →
    ∀ a₂, a₂ < 2 ^ 160 → a₂ ≠ selfAddress →
    ∀ call₁, Certificate.valid c call₁ →
    ∀ call₂, Certificate.valid c call₂ →
    ∃ obs₁ obs₂, SourceResult c a₁ call₁ obs₁ ∧ SourceResult c a₂ call₂ obs₂ ∧
      R a₁ call₁ obs₁ a₂ call₂ obs₂ ∧
      (∀ gas₁ ≥ g, Final.Target.runWithFrom a₁ gas₁ bytes call₁ = some obs₁) ∧
      (∀ gas₂ ≥ g, Final.Target.runWithFrom a₂ gas₂ bytes call₂ = some obs₂)
  /-- Any two bytecode executions at `gas₁ ≥ g` and `gas₂ ≥ g` satisfy `R`. -/
  adequate :
    ∀ a₁, a₁ < 2 ^ 160 → a₁ ≠ selfAddress →
    ∀ a₂, a₂ < 2 ^ 160 → a₂ ≠ selfAddress →
    ∀ call₁, Certificate.valid c call₁ →
    ∀ call₂, Certificate.valid c call₂ →
    ∀ gas₁ gas₂ out₁ out₂, g ≤ gas₁ → g ≤ gas₂ →
      Final.Target.runWithFrom a₁ gas₁ bytes call₁ = some out₁ →
      Final.Target.runWithFrom a₂ gas₂ bytes call₂ = some out₂ →
      R a₁ call₁ out₁ a₂ call₂ out₂
  /-- Any two succeeding bytecode executions at arbitrary gas budgets satisfy `R`. -/
  succeeding :
    ∀ a₁, a₁ < 2 ^ 160 → a₁ ≠ selfAddress →
    ∀ a₂, a₂ < 2 ^ 160 → a₂ ≠ selfAddress →
    ∀ call₁, Certificate.valid c call₁ →
    ∀ call₂, Certificate.valid c call₂ →
    ∀ gas₁ gas₂ out₁ out₂,
      Final.Target.runWithFrom a₁ gas₁ bytes call₁ = some out₁ →
      Final.Target.runWithFrom a₂ gas₂ bytes call₂ = some out₂ →
      out₁.success = true → out₂.success = true →
      R a₁ call₁ out₁ a₂ call₂ out₂
  /-- Mixed budgets: whenever each run either has adequate gas or succeeds, `R` holds. -/
  at_any_gas :
    ∀ a₁, a₁ < 2 ^ 160 → a₁ ≠ selfAddress →
    ∀ a₂, a₂ < 2 ^ 160 → a₂ ≠ selfAddress →
    ∀ call₁, Certificate.valid c call₁ →
    ∀ call₂, Certificate.valid c call₂ →
    ∀ gas₁ gas₂ out₁ out₂,
      Final.Target.runWithFrom a₁ gas₁ bytes call₁ = some out₁ →
      Final.Target.runWithFrom a₂ gas₂ bytes call₂ = some out₂ →
      (g ≤ gas₁ ∨ out₁.success = true) →
      (g ≤ gas₂ ∨ out₂.success = true) →
      R a₁ call₁ out₁ a₂ call₂ out₂

/-- Transport ANY 2-call relation `R` proved on `SourceResult` to the exact emitted EVM
bytecode from `Implements`. -/
theorem Implements.certifyRelation {unit : SourceUnit} {name : String} {bytes : ByteArray}
    {g : Nat} {c : TypeCheck.CheckedContract}
    (hx : Implements unit name bytes g)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (R : Nat → Call → Observable → Nat → Call → Observable → Prop)
    (source :
      ∀ a₁, a₁ < 2 ^ 160 → a₁ ≠ selfAddress →
      ∀ a₂, a₂ < 2 ^ 160 → a₂ ≠ selfAddress →
      ∀ call₁, Certificate.valid c call₁ →
      ∀ call₂, Certificate.valid c call₂ →
      ∀ out₁ out₂, SourceResult c a₁ call₁ out₁ → SourceResult c a₂ call₂ out₂ →
        R a₁ call₁ out₁ a₂ call₂ out₂) :
    CertifiedRelation c bytes g R := by
  obtain ⟨hbound, _, hdecl, hinh, every⟩ := hx
  cases hdecl.symm.trans decl
  have hx' : Implements unit name bytes g := ⟨hbound, c, decl, hinh, every⟩
  have hmixed :
      ∀ a₁, a₁ < 2 ^ 160 → a₁ ≠ selfAddress →
      ∀ a₂, a₂ < 2 ^ 160 → a₂ ≠ selfAddress →
      ∀ call₁, Certificate.valid c call₁ →
      ∀ call₂, Certificate.valid c call₂ →
      ∀ gas₁ gas₂ out₁ out₂,
        Final.Target.runWithFrom a₁ gas₁ bytes call₁ = some out₁ →
        Final.Target.runWithFrom a₂ gas₂ bytes call₂ = some out₂ →
        (g ≤ gas₁ ∨ out₁.success = true) →
        (g ≤ gas₂ ∨ out₂.success = true) →
        R a₁ call₁ out₁ a₂ call₂ out₂ := by
    intro a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂ gas₁ gas₂ out₁ out₂ run₁ run₂ b₁ b₂
    have hs₁ := hx'.sourceResult_of_run decl ha₁ hne₁ hc₁ run₁ b₁
    have hs₂ := hx'.sourceResult_of_run decl ha₂ hne₂ hc₂ run₂ b₂
    exact source a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂ out₁ out₂ hs₁ hs₂
  refine ⟨hbound, hinh, ?_, ?_, ?_, hmixed⟩
  · intro a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂
    obtain ⟨obs₁, hs₁, hhi₁, _⟩ := every a₁ ha₁ hne₁ call₁ hc₁
    obtain ⟨obs₂, hs₂, hhi₂, _⟩ := every a₂ ha₂ hne₂ call₂ hc₂
    exact ⟨obs₁, obs₂, hs₁, hs₂,
      source a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂ obs₁ obs₂ hs₁ hs₂, hhi₁, hhi₂⟩
  · intro a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂ gas₁ gas₂ out₁ out₂ hg₁ hg₂ run₁ run₂
    exact hmixed a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂ gas₁ gas₂ out₁ out₂
      run₁ run₂ (Or.inl hg₁) (Or.inl hg₂)
  · intro a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂ gas₁ gas₂ out₁ out₂ run₁ run₂ hok₁ hok₂
    exact hmixed a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂ gas₁ gas₂ out₁ out₂
      run₁ run₂ (Or.inr hok₁) (Or.inr hok₂)

/-- End-to-end 2-call relational / hyperproperty certification directly from a checked `Subject`. -/
theorem Subject.certifyRelation (s : Subject) (hcheck : s.check = true)
    {g : Nat} (hbound : s.bound = some g)
    {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (R : Nat → Call → Observable → Nat → Call → Observable → Prop)
    (source :
      ∀ a₁, a₁ < 2 ^ 160 → a₁ ≠ selfAddress →
      ∀ a₂, a₂ < 2 ^ 160 → a₂ ≠ selfAddress →
      ∀ call₁, Certificate.valid c call₁ →
      ∀ call₂, Certificate.valid c call₂ →
      ∀ out₁ out₂, SourceResult c a₁ call₁ out₁ → SourceResult c a₂ call₂ out₂ →
        R a₁ call₁ out₁ a₂ call₂ out₂) :
    CertifiedRelation c s.bytes g R :=
  (Subject.implements (Subject.of_check s hcheck) hbound).certifyRelation decl R source

/-- Arbitrary `ι`-indexed hyperproperty certificate (e.g., 3-call, 4-call, or `k`-ary laws
such as associativity or multi-step commutativity) on the exact emitted EVM bytecode. -/
structure CertifiedHyperproperty {ι : Type*} (c : TypeCheck.CheckedContract)
    (bytes : ByteArray) (g : Nat)
    (H : (ι → Nat) → (ι → Call) → (ι → Observable) → Prop) : Prop where
  bound_lt : g < 2 ^ 64
  inhabited : ∃ call, Certificate.valid c call
  at_any_gas :
    ∀ (a : ι → Nat) (call : ι → Call) (gas : ι → Nat) (out : ι → Observable),
      (∀ i, a i < 2 ^ 160 ∧ a i ≠ selfAddress ∧ Certificate.valid c (call i)) →
      (∀ i, Final.Target.runWithFrom (a i) (gas i) bytes (call i) = some (out i)) →
      (∀ i, g ≤ gas i ∨ (out i).success = true) →
      H a call out

/-- Transport ANY `ι`-indexed hyperproperty `H` proved on `SourceResult` to the exact
emitted EVM bytecode. -/
theorem Implements.certifyHyperproperty {ι : Type*} {unit : SourceUnit} {name : String}
    {bytes : ByteArray} {g : Nat} {c : TypeCheck.CheckedContract}
    (hx : Implements unit name bytes g)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (H : (ι → Nat) → (ι → Call) → (ι → Observable) → Prop)
    (source : ∀ (a : ι → Nat) (call : ι → Call) (out : ι → Observable),
      (∀ i, a i < 2 ^ 160 ∧ a i ≠ selfAddress ∧ Certificate.valid c (call i)) →
      (∀ i, SourceResult c (a i) (call i) (out i)) →
      H a call out) :
    CertifiedHyperproperty c bytes g H := by
  obtain ⟨hbound, _, hdecl, hinh, every⟩ := hx
  cases hdecl.symm.trans decl
  have hx' : Implements unit name bytes g := ⟨hbound, c, decl, hinh, every⟩
  refine ⟨hbound, hinh, ?_⟩
  intro a call gas out hvalid hrun hbudget
  exact source a call out hvalid fun i =>
    hx'.sourceResult_of_run decl (hvalid i).1 (hvalid i).2.1 (hvalid i).2.2 (hrun i) (hbudget i)

/-- End-to-end `ι`-indexed hyperproperty certification directly from a checked `Subject`. -/
theorem Subject.certifyHyperproperty {ι : Type*} (s : Subject) (hcheck : s.check = true)
    {g : Nat} (hbound : s.bound = some g)
    {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (H : (ι → Nat) → (ι → Call) → (ι → Observable) → Prop)
    (source : ∀ (a : ι → Nat) (call : ι → Call) (out : ι → Observable),
      (∀ i, a i < 2 ^ 160 ∧ a i ≠ selfAddress ∧ Certificate.valid c (call i)) →
      (∀ i, SourceResult c (a i) (call i) (out i)) →
      H a call out) :
    CertifiedHyperproperty c s.bytes g H :=
  (Subject.implements (Subject.of_check s hcheck) hbound).certifyHyperproperty decl H source

/-! ## 3. Multi-call inductive state-invariant and transition certificates -/

/-- A finite transaction trace `List (Nat × Call × Nat)` — each entry `(sender, call, gas)` —
executing the exact emitted EVM bytecode `bytes` step-by-step from pre-storage `σ` to
post-storage `σ'`. Each step runs `Final.Target.runWithFrom sender gas bytes call = some out`
on a valid call whose storage represents the current state (`slotValue call.storage = σ`),
threading `out.storage` into the next step.

Gas budgets are completely arbitrary (may be above or below the uniform bound): low-gas
reverting calls remain valid trace steps and preserve storage via `Shapes.Inert`. -/
inductive BytecodeTrace (c : TypeCheck.CheckedContract) (bytes : ByteArray) :
    (Nat → Nat) → List (Nat × Call × Nat) → (Nat → Nat) → Prop
  | nil (σ : Nat → Nat) : BytecodeTrace c bytes σ [] σ
  | cons {σ σ'' : Nat → Nat} {a : Nat} {call : Call} {gas : Nat}
      {out : Observable} {rest : List (Nat × Call × Nat)}
      (ha : a < 2 ^ 160) (hne : a ≠ selfAddress) (hvalid : Certificate.valid c call)
      (hlink : slotValue call.storage = σ)
      (hrun : Final.Target.runWithFrom a gas bytes call = some out)
      (hrest : BytecodeTrace c bytes out.storage rest σ'') :
      BytecodeTrace c bytes σ ((a, call, gas) :: rest) σ''

/-- A single bytecode step as a 1-element `BytecodeTrace`. -/
theorem BytecodeTrace.single {c : TypeCheck.CheckedContract} {bytes : ByteArray}
    {σ : Nat → Nat} {a : Nat} {call : Call} {gas : Nat} {out : Observable}
    (ha : a < 2 ^ 160) (hne : a ≠ selfAddress) (hvalid : Certificate.valid c call)
    (hlink : slotValue call.storage = σ)
    (hrun : Final.Target.runWithFrom a gas bytes call = some out) :
    BytecodeTrace c bytes σ [(a, call, gas)] out.storage :=
  .cons ha hne hvalid hlink hrun (.nil out.storage)

/-- Sequential composition of two bytecode transaction traces. -/
theorem BytecodeTrace.append {c : TypeCheck.CheckedContract} {bytes : ByteArray}
    {σ₁ σ₂ σ₃ : Nat → Nat} {t₁ t₂ : List (Nat × Call × Nat)}
    (h₁ : BytecodeTrace c bytes σ₁ t₁ σ₂) (h₂ : BytecodeTrace c bytes σ₂ t₂ σ₃) :
    BytecodeTrace c bytes σ₁ (t₁ ++ t₂) σ₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons ha hne hvalid hlink hrun _ ih =>
    exact .cons ha hne hvalid hlink hrun (ih h₂)

/-- Multi-call inductive state-invariant certificate against the exact emitted EVM bytecode
`bytes`. Holds after **any** finite sequence of calls at **any** gas budgets (including
below `g`, because failing low-gas calls are `Shapes.Inert` and preserve storage). -/
structure CertifiedTraceInvariant (c : TypeCheck.CheckedContract) (bytes : ByteArray) (g : Nat)
    (Inv : (Nat → Nat) → Prop) : Prop where
  /-- The uniform gas bound fits in 64-bit EVM gas. -/
  bound_lt : g < 2 ^ 64
  /-- The valid call domain is inhabited. -/
  inhabited : ∃ call, Certificate.valid c call
  /-- Single-step preservation at **arbitrary** gas (above or below `g`). -/
  step : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
    Inv (slotValue call.storage) →
    ∀ gas out, Final.Target.runWithFrom a gas bytes call = some out → Inv out.storage
  /-- Non-vacuity / liveness: every valid call from an invariant state terminates at `gas ≥ g`
  with an observable satisfying `Inv`. -/
  step_adequate : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
    Inv (slotValue call.storage) →
    ∃ obs, SourceResult c a call obs ∧ Inv obs.storage ∧
      ∀ gas ≥ g, Final.Target.runWithFrom a gas bytes call = some obs
  /-- Inductive preservation across **any** finite transaction trace at **any** gas budgets. -/
  preserved : ∀ σ trace σ', BytecodeTrace c bytes σ trace σ' → Inv σ → Inv σ'

/-- Transport ANY storage invariant `Inv : (Nat → Nat) → Prop` preserved by `SourceResult`
to an inductive multi-call bytecode invariant across arbitrary traces and gas budgets. -/
theorem Implements.certifyTraceInvariant {unit : SourceUnit} {name : String} {bytes : ByteArray}
    {g : Nat} {c : TypeCheck.CheckedContract}
    (hx : Implements unit name bytes g)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (Inv : (Nat → Nat) → Prop)
    (source : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      Inv (slotValue call.storage) → ∀ out, SourceResult c a call out → Inv out.storage) :
    CertifiedTraceInvariant c bytes g Inv := by
  obtain ⟨hbound, _, hdecl, hinh, every⟩ := hx
  cases hdecl.symm.trans decl
  have hstep : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      Inv (slotValue call.storage) →
      ∀ gas out, Final.Target.runWithFrom a gas bytes call = some out → Inv out.storage := by
    intro a ha hne call hc hinv gas out hrun
    obtain ⟨obs, hsrc, _, hback⟩ := every a ha hne call hc
    rcases hback gas out hrun with rfl | ⟨hinert, _⟩
    · exact source a ha hne call hc hinv out hsrc
    · rw [hinert.2.1]
      exact hinv
  refine ⟨hbound, hinh, hstep, ?_, ?_⟩
  · intro a ha hne call hc hinv
    obtain ⟨obs, hsrc, hhi, _⟩ := every a ha hne call hc
    exact ⟨obs, hsrc, source a ha hne call hc hinv obs hsrc, hhi⟩
  · intro σ trace σ' htrace hinv
    induction htrace with
    | nil _ => exact hinv
    | cons ha hne hvalid hlink hrun _ ih =>
      exact ih (hstep _ ha hne _ hvalid (hlink.symm ▸ hinv) _ _ hrun)

/-- End-to-end multi-call inductive state-invariant certification directly from a checked `Subject`. -/
theorem Subject.certifyTraceInvariant (s : Subject) (hcheck : s.check = true)
    {g : Nat} (hbound : s.bound = some g)
    {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (Inv : (Nat → Nat) → Prop)
    (source : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      Inv (slotValue call.storage) → ∀ out, SourceResult c a call out → Inv out.storage) :
    CertifiedTraceInvariant c s.bytes g Inv :=
  (Subject.implements (Subject.of_check s hcheck) hbound).certifyTraceInvariant decl Inv source

/-- Convenience variant: since reverting `SourceResult` calls always preserve storage
(`SourceResult.storage_of_revert`), it suffices to prove `Inv` is preserved on succeeding
source calls (`out.success = true`). -/
theorem Implements.certifyTraceInvariant_of_success {unit : SourceUnit} {name : String}
    {bytes : ByteArray} {g : Nat} {c : TypeCheck.CheckedContract}
    (hx : Implements unit name bytes g)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (Inv : (Nat → Nat) → Prop)
    (source : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      Inv (slotValue call.storage) → ∀ out, SourceResult c a call out →
      out.success = true → Inv out.storage) :
    CertifiedTraceInvariant c bytes g Inv := by
  refine hx.certifyTraceInvariant decl Inv ?_
  intro a ha hne call hc hinv out hsrc
  cases hok : out.success with
  | true => exact source a ha hne call hc hinv out hsrc hok
  | false =>
    rw [hsrc.storage_of_revert hok]
    exact hinv

/-- End-to-end multi-call state-invariant certification from a checked `Subject`, requiring
only a proof on succeeding source calls. -/
theorem Subject.certifyTraceInvariant_of_success (s : Subject) (hcheck : s.check = true)
    {g : Nat} (hbound : s.bound = some g)
    {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (Inv : (Nat → Nat) → Prop)
    (source : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      Inv (slotValue call.storage) → ∀ out, SourceResult c a call out →
      out.success = true → Inv out.storage) :
    CertifiedTraceInvariant c s.bytes g Inv :=
  (Subject.implements (Subject.of_check s hcheck) hbound).certifyTraceInvariant_of_success
    decl Inv source

/-- Multi-call reflexive-transitive storage relation certificate (e.g., storage monotonicity
`σ 0 ≤ σ' 0` or conservation laws `σ 0 + σ 1 = σ' 0 + σ' 1` across arbitrary transaction
traces at arbitrary gas budgets). -/
structure CertifiedTraceRelation (c : TypeCheck.CheckedContract) (bytes : ByteArray) (g : Nat)
    (Rel : (Nat → Nat) → (Nat → Nat) → Prop) : Prop where
  bound_lt : g < 2 ^ 64
  inhabited : ∃ call, Certificate.valid c call
  step : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
    ∀ gas out, Final.Target.runWithFrom a gas bytes call = some out →
      Rel (slotValue call.storage) out.storage
  preserved : ∀ σ trace σ', BytecodeTrace c bytes σ trace σ' → Rel σ σ'

/-- Transport any reflexive-transitive storage transition relation `Rel` proved on
`SourceResult` to arbitrary finite bytecode traces at arbitrary gas budgets. -/
theorem Implements.certifyTraceRelation {unit : SourceUnit} {name : String} {bytes : ByteArray}
    {g : Nat} {c : TypeCheck.CheckedContract}
    (hx : Implements unit name bytes g)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (Rel : (Nat → Nat) → (Nat → Nat) → Prop)
    (hrefl : ∀ σ, Rel σ σ)
    (htrans : ∀ σ₁ σ₂ σ₃, Rel σ₁ σ₂ → Rel σ₂ σ₃ → Rel σ₁ σ₃)
    (source : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      ∀ out, SourceResult c a call out → Rel (slotValue call.storage) out.storage) :
    CertifiedTraceRelation c bytes g Rel := by
  obtain ⟨hbound, _, hdecl, hinh, every⟩ := hx
  cases hdecl.symm.trans decl
  have hstep : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      ∀ gas out, Final.Target.runWithFrom a gas bytes call = some out →
        Rel (slotValue call.storage) out.storage := by
    intro a ha hne call hc gas out hrun
    obtain ⟨obs, hsrc, _, hback⟩ := every a ha hne call hc
    rcases hback gas out hrun with rfl | ⟨hinert, _⟩
    · exact source a ha hne call hc out hsrc
    · rw [hinert.2.1]
      exact hrefl _
  refine ⟨hbound, hinh, hstep, ?_⟩
  intro σ trace σ' htrace
  induction htrace with
  | nil σ => exact hrefl σ
  | cons ha hne hvalid hlink hrun _ ih =>
    exact htrans _ _ _ (hlink ▸ hstep _ ha hne _ hvalid _ _ hrun) ih

/-- End-to-end reflexive-transitive trace relation certification directly from a checked `Subject`. -/
theorem Subject.certifyTraceRelation (s : Subject) (hcheck : s.check = true)
    {g : Nat} (hbound : s.bound = some g)
    {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (Rel : (Nat → Nat) → (Nat → Nat) → Prop)
    (hrefl : ∀ σ, Rel σ σ)
    (htrans : ∀ σ₁ σ₂ σ₃, Rel σ₁ σ₂ → Rel σ₂ σ₃ → Rel σ₁ σ₃)
    (source : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      ∀ out, SourceResult c a call out → Rel (slotValue call.storage) out.storage) :
    CertifiedTraceRelation c s.bytes g Rel :=
  (Subject.implements (Subject.of_check s hcheck) hbound).certifyTraceRelation
    decl Rel hrefl htrans source

/-! ## Axiom audit -/

/-- info: 'Certify.Translation.Implements.sourceResult_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.sourceResult_of_run

/-- info: 'Certify.Translation.Implements.run_iff_sourceResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.run_iff_sourceResult

/-- info: 'Certify.Translation.SourceResult.storage_of_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SourceResult.storage_of_revert

/-- info: 'Certify.Translation.Implements.certifyProperty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.certifyProperty

/-- info: 'Certify.Translation.Subject.certifyProperty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.certifyProperty

/-- info: 'Certify.Translation.Implements.certifyRelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.certifyRelation

/-- info: 'Certify.Translation.Subject.certifyRelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.certifyRelation

/-- info: 'Certify.Translation.Implements.certifyHyperproperty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.certifyHyperproperty

/-- info: 'Certify.Translation.Subject.certifyHyperproperty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.certifyHyperproperty

/-- info: 'Certify.Translation.Implements.certifyTraceInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.certifyTraceInvariant

/-- info: 'Certify.Translation.Subject.certifyTraceInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.certifyTraceInvariant

/-- info: 'Certify.Translation.Subject.certifyTraceInvariant_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.certifyTraceInvariant_of_success

/-- info: 'Certify.Translation.Subject.certifyTraceRelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.certifyTraceRelation

end Certify.Translation
