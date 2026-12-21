import Certify.Translation.Traces
import Certify.Translation.Storage
import Verify.Lifecycle.CreationFrame

/-!
# Joining creation to the runtime

Creation is a second, explicit obligation. The checked bytes are exactly
the selected init code plus the selected ABI words. Run the independent
constructor in IR initialization order. Require EthLib to return the
runtime of this same subject, the same logs in order and the same value at
every storage key. A runtime proof alone cannot close a creation claim.
-/

namespace Certify.Translation
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Generic
open Verify.Lifecycle SolarTV SolidCore.Refinement.Universal

/-- The proposed creation bytes before the arguments, and the actual
argument words. Neither a proof, a result nor a storage map is input. -/
structure CreationInput where
  init : ByteArray
  words : List Nat

namespace CreationInput

def bytes (x : CreationInput) := initArgs x.init x.words

/-- A bound on the search, not a premise about how the constructor ran.
The creation frame checks the actual charged gas independently. -/
def fuel : Nat := 4096

def canonical (x : CreationInput) (c : TypeCheck.CheckedContract) : Bool :=
  match c.program.constructorFunctionFor? c.decl .perContract with
  | none => false
  | some fn =>
    match widthsOfT fn.params fn.paramAbiCleanups with
    | none => false
    | some ws => x.words.all (· < 2 ^ 256) && x.words.length == fn.params.length &&
      argsClean ws x.words

/-- Match the fixed, no-value creation context of the audited EVM frame.
Do not infer a constructor argument from a runtime call. -/
def source (x : CreationInput) (c : TypeCheck.CheckedContract) :=
  c.constructWithContext? fuel (Wide.ctxOf c) Source.State.empty callerAddress 0
    (wordArgs x.words) .perContract

def logs (d : Source.State) :=
  (d.logEntries selfAddress).map fun entry => (entry.topics, entry.data)

def installed (x : CreationInput) (c : TypeCheck.CheckedContract) (code : ByteArray)
    (d : Source.State) (obs : Observable) : Prop :=
  x.canonical c = true ∧ ∃ vs,
    x.source c = some (.returned d vs) ∧
    ethLib.run x.bytes deployCall = some obs ∧ obs.success = true ∧
    obs.output = code.data.toList.map (·.toNat) ∧
    obs.logs = logs d ∧ (∀ k, obs.storage k = d.loadSlot k) ∧ wordsOk d.storage.toList = true

def check (x : CreationInput) (c : TypeCheck.CheckedContract) (code : ByteArray) : Bool :=
  x.canonical c && match x.source c with
  | some (.returned d _) =>
    let entries := d.storage.toList
    wordsOk entries && match Creation.run x.bytes fuel Creation.initCfg with
    | some (out, ws, price, emitted) => decide (price ≤ 10000000) &&
      out.toList.map (·.toNat) == code.data.toList.map (·.toNat) &&
      Creation.keysOk ws entries && Creation.obsLogs emitted == logs d
    | none => false
  | _ => false

theorem sound {x : CreationInput} {c : TypeCheck.CheckedContract} {code : ByteArray}
    (ok : x.check c code = true) : ∃ d obs, x.installed c code d obs := by
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨canonical, ok⟩ := ok
  split at ok
  · rename_i d vs hsource
    simp only [Bool.and_eq_true] at ok
    obtain ⟨stored, ok⟩ := ok
    split at ok
    · rename_i out ws price emitted hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      obtain ⟨⟨⟨paid, equal⟩, keys⟩, events⟩ := ok
      obtain ⟨o, ran, success, returned, slots, hl⟩ := Creation.observes fuel hx paid
      exact ⟨d, o, canonical, vs, hsource, ran, success, returned.trans equal, hl.trans events, fun k =>
        (slots k).trans ((Creation.keysOk_slot keys k).trans (loads_of_wordsOk d stored k)), stored⟩
    · contradiction
  · contradiction

end CreationInput

namespace Subject

/-- If the input contains creation code, the claim must include that
specific deployment. This field is derived from the request, not chosen
by proof search. -/
def Installs (s : Subject) (x : CreationInput) : Prop :=
  ∃ c d obs, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧
    x.installed c s.bytes d obs ∧
    -- Join histories at the *computed* storage, rather than assuming that
    -- an unspecified initial state happens to have the right values.
    ∀ steps, (History c (SourceResult c) d.loadSlot steps ↔
        ∃ n, History c (Above s.bytes n) obs.storage steps) ∧
      ∀ r ∈ s.stages, History c (SourceResult c) d.loadSlot steps ↔
        History c (rowResult r) obs.storage steps

def installCheck (s : Subject) (x : CreationInput) : Bool :=
  match TypeCheck.CheckedInput.contract s.unit s.contract with
  | .ok c => x.check c s.bytes
  | .error _ => false

def Claim (s : Subject) (creation : Option CreationInput) : Prop :=
  s.RuntimeCorrect ∧ ∀ x, creation = some x → s.Installs x

/-- The call scope is inhabited. For an actual deployment, at least one
call is in scope *at exactly the storage left by the constructor*. -/
def Scope (s : Subject) (creation : Option CreationInput) : Prop :=
  s.InhabitedScope ∧ ∀ x, creation = some x →
    ∃ c d vs call, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧
      x.source c = some (.returned d vs) ∧ Certificate.valid c call ∧
      ∀ k, d.loadSlot k = slotValue call.storage k

theorem runtimeClaim (s : Subject) (h : s.RuntimeCorrect) : s.Claim none :=
  ⟨h, by simp⟩

theorem creationClaim (s : Subject) (x : CreationInput) (h : s.RuntimeCorrect)
    (ok : s.installCheck x = true) : s.Claim (some x) := by
  refine ⟨h, ?_⟩
  intro y eq
  cases eq
  unfold installCheck at ok
  split at ok
  · rename_i c hc
    obtain ⟨d, obs, deployed⟩ := CreationInput.sound ok
    refine ⟨c, d, obs, hc, deployed, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, eq, _⟩ := deployed
    intro steps
    rw [show obs.storage = d.loadSlot from funext eq]
    exact ⟨h.1.history hc, fun _ hr => h.1.1.history hc hr⟩
  · contradiction

theorem Claim.inhabited (s : Subject) (x : Option CreationInput) (h : s.Claim x) :
    s.Scope x := by
  obtain ⟨c, hc, call, hv⟩ := RuntimeCorrect.inhabited s h.1
  refine ⟨⟨c, hc, call, hv⟩, ?_⟩
  intro y hy
  obtain ⟨c', d, _, hc', ⟨_, vs, deployed, _, _, _, _, _, words⟩, _⟩ := h.2 y hy
  cases hc.symm.trans hc'
  obtain ⟨σ, v, _, hword, fn, hf, args, len, clean, rfl⟩ := hv
  refine ⟨c, d, vs, _, hc, deployed,
    ⟨d.storage.toList, v, ?_, hword, fn, hf, args, len, clean, rfl⟩, ?_⟩
  · intro kv mem; cases mem
  · exact fun k => (loads_of_wordsOk d words k).symm

/-- The creation frame and *any* first transaction compose. The runtime
is exactly the returned bytes; there is no caller-chosen relation between
the source and the installed storage. Transaction logs are separate. -/
theorem Claim.first {s : Subject} {x : CreationInput} (h : s.Claim (some x)) :
    ∃ c d vs obs, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧
      x.source c = some (.returned d vs) ∧ ethLib.run x.bytes deployCall = some obs ∧
      obs.success = true ∧ obs.output = s.bytes.data.toList.map (·.toNat) ∧
      obs.logs = CreationInput.logs d ∧ (∀ k, obs.storage k = d.loadSlot k) ∧
      OnCalls c fun a call => (∀ k, obs.storage k = slotValue call.storage k) →
        s.AgreesAt c a call {d with events := []} := by
  obtain ⟨c, d, o, hc, ⟨_, vs, deployed, ran, success, code, logs, storage, _⟩, _⟩ := h.2 x rfl
  refine ⟨c, d, vs, o, hc, deployed, ran, success, code, logs, storage, ?_⟩
  intro a ha hn call valid loads
  exact h.1.after hc ha hn valid d fun k => (storage k).symm.trans (loads k)

/-- Transfer any independently proved property about construction logs,
initial storage and a finite sequence of calls. No proof is requested for
states the source constructor never reaches. No assertion about a user
specification follows without the independent source proof. -/
theorem Claim.transfer {s : Subject} {x : CreationInput} (h : s.Claim (some x))
    {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (P : List (List Nat × List Nat) → (Nat → Nat) → List Interaction → Prop)
    (source : ∀ d vs, x.source c = some (.returned d vs) →
      ∀ steps, History c (SourceResult c) d.loadSlot steps →
        P (CreationInput.logs d) d.loadSlot steps)
    {obs : Observable} (ran : ethLib.run x.bytes deployCall = some obs)
    (steps : List Interaction) (history : ∃ n, History c (Above s.bytes n) obs.storage steps) :
    P obs.logs obs.storage steps := by
  obtain ⟨_, d, _, hc, ⟨_, vs, hs, hit, _, _, hl, he, _⟩, same⟩ := h.2 x rfl
  cases hc.symm.trans decl
  cases Option.some.inj (hit.symm.trans ran)
  rw [hl, funext he]
  exact source d vs hs steps ((same steps).1.mpr history)

/-- info: 'Certify.Translation.Subject.Claim.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Claim.transfer

/-- info: 'Certify.Translation.Subject.creationClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms creationClaim

/-- info: 'Certify.Translation.Subject.Claim.inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Claim.inhabited

/-- info: 'Certify.Translation.Subject.Claim.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Claim.first

end Subject
end Certify.Translation
