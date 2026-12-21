import Certify.Translation.LinkClaim
import Certify.Translation.SourceFile

/-!
# An arbitrary compiler, checked against the literal source

The backend only proposes bytes and evidence. It cannot select the source
AST, the contract, the observation relation or the set of entry points.
Compilation here means translation only, not satisfaction of NatSpec.
A separate, stricter claim is required for files with specifications.

There are two ways to obtain the same uniform runtime guarantee.
`translate` checks the data-only, finite symbolic path. `atFile` consumes
a replayed claim and also covers proof-producing paths. When there is no
uniform budget, `execution` still gives the per-call guarantee.
-/

namespace Certify.Translation.SourceFile
open SolidCore.Solidity.TypeCheck SolidCore.Spec SolidCore.Refinement
open SolidCore.Refinement.Universal SolarTV

def AtFile (file : List Nat) (code : ByteArray) (gas : Nat) : Prop :=
  ∃ r, resolve file = some r ∧ Translation.Implements r.unit r.contract code gas

def translate {Ω : Type} (backend : List Nat → Ω → Option Proposal)
    (file : List Nat) (opts : Ω) : Option (ByteArray × Nat) := do
  let r ← resolve file
  compileWith (fun _ _ o => backend file o) r.unit r.contract opts

variable {file : List Nat} {s : Subject} {x : Option CreationInput} {b : Bundle}
  {code : ByteArray} {gas : Nat}

theorem translate_correct {Ω : Type} {backend : List Nat → Ω → Option Proposal} {opts : Ω}
    (hit : translate backend file opts = some (code, gas)) : AtFile file code gas := by
  obtain ⟨r, read, ok⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨r, read, compileWith_correct ok⟩

theorem atFile (same : resolve file = some (expected s b)) (claim : s.Claim x)
    (cap : s.bound = some gas) : AtFile file s.bytes gas := by
  exact ⟨_, same, Subject.implements (claim.1.1.2.2 gas cap).1 cap⟩

/-- No AST, pass budget, IR or witness is an input to this conclusion.
The source can return or revert. The gas threshold can depend on the call. -/
def Execution (file : List Nat) (code : ByteArray) : Prop :=
  ∃ r c, resolve file = some r ∧ CheckedInput.contract r.unit r.contract = .ok c ∧
    (∃ call, Certificate.valid c call) ∧ OnCalls c fun a call =>
      ∃ o, SourceResult c a call o ∧ AtLimit code a call o ∧
        ∀ gas out, Final.Target.runWithFrom a gas code call = some out →
          out = o ∨ Shapes.Inert call out

theorem execution (same : resolve file = some (expected s b)) (claim : s.Claim x) :
    Execution file s.bytes := by
  obtain ⟨c, hc, _, live, _⟩ := claim.1.1.1
  refine ⟨_, c, same, hc, live, ?_⟩
  intro a ha hn call valid
  obtain ⟨o, _, g, src, _, _, high, low⟩ := claim.1.2.2 c hc a ha hn call valid
  exact ⟨o, src, ⟨g, high⟩, fun g' out run => (low g' out run).imp_right And.left⟩

theorem Statement.execution (h : Statement file s x b) : Execution file s.bytes :=
  SourceFile.execution h.1 h.2.1.1

theorem Statement.atFile (h : Statement file s x b) (cap : s.bound = some gas) :
    AtFile file s.bytes gas :=
  SourceFile.atFile h.1 h.2.1.1 cap

/-- Change the question from the outcome of a single call to any
property of arbitrary finite histories, without imposing a spec language.
The first storage is unconstrained; later calls use the actual result. -/
theorem Execution.histories (ok : Execution file code) :
    ∃ r c, resolve file = some r ∧ CheckedInput.contract r.unit r.contract = .ok c ∧
      (∃ call, Certificate.valid c call) ∧
      ∀ start es, History c (SourceResult c) start es ↔
        ∃ n, History c (Above code n) start es := by
  obtain ⟨r, c, hr, hc, live, calls⟩ := ok
  have link : Edge c (SourceResult c) (AtLimit code) := by
    intro caller ha hn call valid out
    obtain ⟨x, src, ⟨n, run⟩, _⟩ := calls caller ha hn call valid
    constructor
    · intro src'
      exact src.unique src' ▸ (show AtLimit code caller call x from ⟨n, run⟩)
    · rintro ⟨k, hit⟩
      have eq := Option.some.inj ((hit _ (Nat.le_max_left k n)).symm.trans
        (run _ (Nat.le_max_right k n)))
      exact eq.symm ▸ src
  exact ⟨r, c, hr, hc, live, fun _ _ => link.history.trans History.atLimit⟩

theorem Execution.transfer (ok : Execution file code)
    (P : Storage → List Interaction → Prop) {r : Contents} {c : CheckedContract}
    (read : resolve file = some r) (check : CheckedInput.contract r.unit r.contract = .ok c) :
    (∀ start es, History c (SourceResult c) start es → P start es) ↔
      (∀ start es, (∃ n, History c (Above code n) start es) → P start es) := by
  obtain ⟨_, _, hr, hc, _, same⟩ := ok.histories
  cases Option.some.inj (hr.symm.trans read)
  cases hc.symm.trans check
  simp only [same]

/-- Two successful translations of the same literal bytes have the same
histories at sufficient gas. Compiler, optimization, proof path and gas
consumption can differ. -/
theorem Execution.agree {other : ByteArray} (a : Execution file code) (b : Execution file other) :
    ∃ r c, resolve file = some r ∧ CheckedInput.contract r.unit r.contract = .ok c ∧
      (∃ call, Certificate.valid c call) ∧
      ∀ start es, (∃ n, History c (Above code n) start es) ↔
        ∃ m, History c (Above other m) start es := by
  obtain ⟨r, c, hr, hc, live, left⟩ := a.histories
  obtain ⟨t, d, ht, hd, _, right⟩ := b.histories
  cases Option.some.inj (hr.symm.trans ht)
  cases hc.symm.trans hd
  exact ⟨r, c, hr, hc, live, fun σ es => (left σ es).symm.trans (right σ es)⟩

/-- A G0 method without tags contributes an empty skeleton. This predicate
checks *every* member, not just the length of the function list. -/
def unannotated (b : Bundle) : Bool :=
  b.spec.invariants.isEmpty && b.spec.ctor.isNone && b.spec.ghosts.isEmpty &&
    b.spec.fns.isEmpty && b.spec.specs.all fun f =>
      f.requires.isEmpty && f.ensures.isEmpty && f.succeedsIf.isEmpty && f.ghostSets.isEmpty

namespace Plain

def Linked (file : List Nat) (s : Subject) : Prop :=
  ∃ b, resolve file = some (expected s b) ∧ unannotated b = true

def Statement (file : List Nat) (s : Subject) (x : Option CreationInput) : Prop :=
  Linked file s ∧ s.Claim x ∧ Execution file s.bytes ∧
    ∀ g, s.bound = some g → AtFile file s.bytes g

def Scope (file : List Nat) (s : Subject) (x : Option CreationInput) : Prop :=
  Linked file s ∧ s.Scope x

theorem compose (file : List Nat) (s : Subject) (x : Option CreationInput) (b : Bundle)
    (link : resolve file = some (expected s b)) (none : unannotated b = true)
    (h : s.Claim x) : Statement file s x :=
  ⟨⟨b, link, none⟩, h, execution link h, fun _ cap => atFile link h cap⟩

theorem covered (file : List Nat) (s : Subject) (x : Option CreationInput)
    (h : Statement file s x) : Scope file s x :=
  ⟨h.1, Subject.Claim.inhabited s x h.2.1⟩

/-- In the linked case the file still fixes the entire unit and ABI.
Use the deployed semantics rather than an empty binding map. -/
def Deployment (file : List Nat) (s : Subject) (x : Option CreationInput) (l : Link.Plan) : Prop :=
  Linked file s ∧ Link.Statement s x l

theorem deployment (file : List Nat) (s : Subject) (x : Option CreationInput) (l : Link.Plan)
    (b : Bundle) (same : resolve file = some (expected s b)) (none : unannotated b = true)
    (ok : Link.Statement s x l) : Deployment file s x l :=
  ⟨⟨b, same, none⟩, ok⟩

theorem active (file : List Nat) (s : Subject) (x : Option CreationInput) (l : Link.Plan)
    (h : Deployment file s x l) : Scope file s x :=
  ⟨h.1, Link.inhabited s x l h.2⟩

end Plain

/-- info: 'Certify.Translation.SourceFile.translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms translate_correct
/-- info: 'Certify.Translation.SourceFile.Execution.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Execution.transfer
/-- info: 'Certify.Translation.SourceFile.Execution.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Execution.agree
/-- info: 'Certify.Translation.SourceFile.Plain.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plain.compose
/-- info: 'Certify.Translation.SourceFile.Plain.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plain.covered

end Certify.Translation.SourceFile
