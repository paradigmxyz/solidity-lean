import SolidCore.Refinement.Universal.From
import SolidCore.Refinement.Universal.Path
import SolidCore.Refinement.Universal.Lower

/-!
# A generic, executable source-to-bytes checker

The source chooses the scope, not the certificate producer. We check all its selectors,
including calls with a nonzero value. The caller ranges over all 160-bit accounts but
the contract itself. An empty interface is rejected. Runtime storage is
arbitrary. A separate corollary covers every log-free source deployment on any arguments
when the call supplies all nonzero deployed slots. An example, when named, must return.
`sound` gives translation and the result of **each** row for every call in scope, for
arbitrary source, programs and bytes. `compiled` additionally requires a usable bound.
 Neither theorem assumes a specification or a verified optimizer.

This is a sufficient test, not a claim that the test accepts arbitrary Solidity. In
particular the source edge currently ends at lowered MIR; the semantic MIR passes before
that are checked only as part of that composite edge.
-/

namespace SolidCore.Refinement.Universal
open SolarTV SolidCore.Solidity SolidCore.Refinement.Abi SolidCore.Refinement.Generic

/-- An ABI word for every parameter. The lowering checker must validate this interpretation. -/
def selectors (c : TypeCheck.CheckedContract) : List Fn :=
  c.core.functions.filterMap fun f =>
    f.selector?.map fun s => { sel := s, params := f.params.map fun _ => .uint 256 }

structure Certificate where
  fuel : Nat
  blocks : Nat
  activation : Option (List Nat)
  path : Path
  assembly : Assembly

namespace Certificate

/-- The runtime theorem receives the full storage. No slot is reserved for a constructor. -/
def valid (c : TypeCheck.CheckedContract) : Call → Prop :=
  Shapes.genericValid (selectors c) []

/-- The optional witness is positive evidence of a log-free constructor return.
It cannot narrow the runtime claim or select which deployments the proof covers. -/
def active (fuel : Nat) (c : TypeCheck.CheckedContract) (args : List Nat) : Bool :=
  match Source.deployArgs? fuel args c with
  | some (.returned d _) => d.events.isEmpty
  | _ => false

def Activation (w : Certificate) (c : TypeCheck.CheckedContract) : Prop :=
  match w.activation with
  | none => True
  | some ws => ∃ d, Loop.LoadDeployed w.fuel c ws d ∧
      ∃ call, valid c call ∧ Loop.CoversLoad d call.storage

theorem inhabited_at {c : TypeCheck.CheckedContract} (ne : (selectors c).isEmpty = false)
    {d : Source.State} {fuel : Nat} {ws : List Nat} (hd : Loop.LoadDeployed fuel c ws d) :
    ∃ call, valid c call ∧ Loop.CoversLoad d call.storage := by
  have full : ∃ call, Shapes.genericValid (selectors c) d.storage.toList call := by
    cases h : selectors c with
    | nil => simp [h] at ne
    | cons f fs => exact Shapes.genericValid_inhabited f fs _
  obtain ⟨call, σ, v, cov, scope⟩ := full
  have he : call.storage = σ := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := scope
    rfl
  refine ⟨call, ⟨σ, v, by simp [Covers], scope⟩, ?_⟩
  rw [he]
  exact Loop.coversLoad_of (args := Verify.Lifecycle.wordArgs ws)
    (c := c) (fuel := fuel) ⟨hd.cons, rfl, hd.events⟩ cov

theorem activation_of {c : TypeCheck.CheckedContract} {w : Certificate}
    (ne : (selectors c).isEmpty = false)
    (h : w.activation.all (active w.fuel c) = true) : w.Activation c := by
  unfold Activation
  cases ha : w.activation with
  | none => trivial
  | some ws =>
    rw [ha] at h
    change active _ _ _ = true at h
    unfold active at h
    split at h <;> try contradiction
    rename_i d vs ok
    have hd : Loop.LoadDeployed w.fuel c ws d := ⟨⟨vs, ok⟩, List.isEmpty_iff.mp h⟩
    exact ⟨d, hd, inhabited_at ne hd⟩

def trace (w : Certificate) (f : Fn) : Bool :=
  w.path.check ⟨f.sel, f.params.length, false, .allSym, w.blocks⟩ &&
  w.path.check ⟨f.sel, f.params.length, true, .allSym, w.blocks⟩

def check (w : Certificate) (c : TypeCheck.CheckedContract) (code : ByteArray) : Bool :=
  !(selectors c).isEmpty &&
  w.activation.all (active w.fuel c) &&
  (selectors c).all (lowerFn w.fuel w.blocks c w.path.first) &&
  checkValue w.blocks c.core w.path.first (selectors c) .allSym &&
  (selectors c).all w.trace &&
  (!w.assembly.cert.reads && w.assembly.check w.path.last code)

def gas (w : Certificate) : Nat := w.assembly.bound w.blocks

/-- The same claim for every caller and every row. A low-gas execution is
allowed to fail without effects, never to succeed with a different result. -/
def Preserves (w : Certificate) (c : TypeCheck.CheckedContract) (code : ByteArray) : Prop :=
  ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, valid c call → ∃ obs,
    (Loop.solidCoreRuntimeFrom a w.fuel).run c call = some obs ∧
    (∀ ws d, Loop.LoadDeployed w.fuel c ws d → Loop.CoversLoad d call.storage →
      (solidCoreFromArgs a w.fuel ws).run c call = some obs) ∧
    (∀ row ∈ Row.mir w.path.first :: w.path.tail, row.run (oracleFrom a) call = some obs) ∧
    (∀ g ≥ w.gas, Final.Target.runWithFrom a g code call = some obs) ∧
    ∀ g out, Final.Target.runWithFrom a g code call = some out →
      out = obs ∨ (Shapes.Inert call out ∧ g < w.gas)

variable {w : Certificate} {c : TypeCheck.CheckedContract} {code : ByteArray}

theorem runs {a : Nat} (ha : a < 2 ^ 160) (hl : ∀ f ∈ selectors c, f.sel < 2 ^ 32)
    (ht : (selectors c).all w.trace = true) :
    ∀ call, valid c call → w.path.Runs (oracleFrom a) call w.blocks := by
  rintro _ ⟨σ, v, _, hv, f, hf, args, hlen, hargs, rfl⟩
  have hs := hl f hf
  have t := List.all_eq_true.mp ht f hf
  simp only [trace, Bool.and_eq_true, ← hlen] at t
  have he := (fromOk ha).envAsk ha args (slotValue σ)
  by_cases hv0 : v = 0
  · subst v
    exact Path.sound (q := ⟨f.sel, args.length, false, .allSym, w.blocks⟩)
      (callFactsFrom f.sel hs args hargs σ a) he t.1
  · exact Path.sound (q := ⟨f.sel, args.length, true, .allSym, w.blocks⟩)
      (callFactsFromValue f.sel hs args hargs σ a hv0 hv) he t.2

/-- This is the contract-independent implication that a checker must establish once;
the proof for each input reduces to checking data. -/
theorem sound (h : w.check c code = true) :
    Shapes.Translated (Loop.solidCoreRuntime w.fuel) c code (valid c) ∧ w.Preserves c code ∧ w.Activation c := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hne, hd⟩, hl⟩, hv⟩, ht⟩, noReads, ha⟩ := h
  have inh : ∃ call, valid c call := by
    unfold valid
    cases e : selectors c with
    | nil => simp [e] at hne
    | cons f fs => exact Shapes.genericValid_inhabited f fs _
  have bounds := fun f hf => (lowered (List.all_eq_true.mp hl f hf)).1
  have keep : w.Preserves c code := by
    intro a hlt hne call hc
    obtain ⟨obs, hs, first⟩ := runtime_agree hlt (fromOk hlt) hl hv call hc
    obtain ⟨r, hit, same⟩ := runs hlt bounds ht call hc
    have hm := same (.mir w.path.first) List.mem_cons_self
    have eq : some obs = some (Machine.observe call r.2 r.1) := first.symm.trans hm
    refine ⟨_, hs.trans eq, fun _ _ dep cov =>
      (runtime_deployed hlt (fromOk hlt) hl hv hc dep cov).trans (hs.trans eq), same,
      fun _ hg => Assembly.forward_from hlt hne noReads ha (n := w.blocks) hit hg, ?_⟩
    intro g out hr
    by_cases low : g < w.gas
    · exact (Assembly.backward_from hlt hne noReads ha (n := w.blocks) hit hr).imp id
        (fun fail => ⟨fail, low⟩)
    · left
      exact Option.some.inj (hr.symm.trans
        (Assembly.forward_from hlt hne noReads ha (n := w.blocks) hit (Nat.le_of_not_lt low)))
  refine ⟨⟨inh, ?_, ?_⟩, keep, activation_of hne hd⟩
  · intro gas call hc obs hr
    obtain ⟨_, hs, _, _, _, back⟩ := keep callerAddress (by decide) (by decide) call hc
    rw [Final.Target.runWithFrom_callerAddress] at back
    rcases back gas obs hr with rfl | hfail
    · exact Or.inl hs
    · exact Or.inr hfail.1
  · intro call hc obs hr
    obtain ⟨_, hs, _, _, enough, _⟩ := keep callerAddress (by decide) (by decide) call hc
    rw [Final.Target.runWithFrom_callerAddress] at enough
    exact ⟨w.gas, fun g ge => (enough g ge).trans (hs.symm.trans hr)⟩

/-- Only the stronger status insists on the resource ceiling. `Shapes.Compiled.certified`
can then add an arbitrary property proved on the independent source semantics. -/
theorem compiled (h : w.check c code = true) (hg : w.gas < 2 ^ 64) :
    Shapes.Compiled (Loop.solidCoreRuntime w.fuel) c code (valid c) (fun _ => w.gas) := by
  obtain ⟨ht, hp, _⟩ := sound h
  specialize hp callerAddress (by decide) (by decide)
  rw [Final.Target.runWithFrom_callerAddress] at hp
  have hr : Shapes.Resources (Loop.solidCoreRuntime w.fuel) c code (valid c) (fun _ => w.gas) := by
    intro call hc
    obtain ⟨_, hs, _, _, enough, _⟩ := hp call hc
    exact ⟨hg, fun g ge _ => (enough g ge).trans hs.symm⟩
  refine ⟨ht.inhabited, Shapes.equivG_of ht.equiv hr, ?_, hr⟩
  intro call hc
  obtain ⟨obs, hs, _⟩ := hp call hc
  exact ⟨obs, hs, trivial⟩

def deployedValid (c : TypeCheck.CheckedContract) (d : Source.State) (call : Call) : Prop :=
  valid c call ∧ Loop.CoversLoad d call.storage

/-- The usual resource guarantee for every source deployment, including the old
no-argument case. No Solidity initcode execution is asserted here. -/
theorem compiled_at (h : w.check c code = true) (hg : w.gas < 2 ^ 64)
    {ws : List Nat} {d : Source.State} (hd : Loop.LoadDeployed w.fuel c ws d) :
    Shapes.Compiled (solidCoreFromArgs callerAddress w.fuel ws) c code
      (deployedValid c d) (fun _ => w.gas) := by
  obtain ⟨ht, hp, _⟩ := sound h
  specialize hp callerAddress (by decide) (by decide)
  rw [Final.Target.runWithFrom_callerAddress] at hp
  have ne : (selectors c).isEmpty = false := by
    simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.1.1
  have eq : ∀ call, deployedValid c d call →
      (solidCoreFromArgs callerAddress w.fuel ws).run c call =
        (Loop.solidCoreRuntime w.fuel).run c call := by
    rintro call ⟨hc, cov⟩
    obtain ⟨_, hs, hd', _⟩ := hp call hc
    exact (hd' ws d hd cov).trans hs.symm
  have full : Shapes.Translated (solidCoreFromArgs callerAddress w.fuel ws) c code (deployedValid c d) := by
    refine ⟨inhabited_at ne hd, ?_, ?_⟩
    · exact fun g call hc obs hr => (ht.backward g call hc.1 obs hr).imp ((eq call hc).trans ·) id
    · exact fun call hc obs hr => ht.forward call hc.1 obs ((eq call hc).symm.trans hr)
  have hr : Shapes.Resources (solidCoreFromArgs callerAddress w.fuel ws)
      c code (deployedValid c d) (fun _ => w.gas) := by
    rintro call ⟨hc, cov⟩
    obtain ⟨_, _, hd', _, enough, _⟩ := hp call hc
    exact ⟨hg, fun g ge _ => (enough g ge).trans (hd' ws d hd cov).symm⟩
  refine ⟨full.inhabited, Shapes.equivG_of full.equiv hr, ?_, hr⟩
  rintro call ⟨hc, cov⟩
  obtain ⟨obs, _, hd', _⟩ := hp call hc
  exact ⟨obs, hd' ws d hd cov, trivial⟩

/-- info: 'SolidCore.Refinement.Universal.Certificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sound

/-- info: 'SolidCore.Refinement.Universal.Certificate.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled

/-- info: 'SolidCore.Refinement.Universal.Certificate.compiled_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_at

end Certificate
end SolidCore.Refinement.Universal
