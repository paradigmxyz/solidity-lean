import Certify.Translation.Literal

/-!
An observation theorem for a *pair* of optimized deployments.

The two images need not even take the same proof route. Do not identify
runtime code with its zero-filled template, or compare two runs with an
arbitrary common post-deployment storage. Use the independent constructor
and its complete immutable map, then compare histories at the two prices.

The scope of an interaction is exactly OnCalls. Creation is the existing
no-value creation frame, not a general transaction-inclusion theorem.
-/

namespace Certify.Translation.Images

open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal
open SolidCore.Refinement.Generic SolarTV

structure Job where
  file : List Nat
  name : String
  args : List Nat

structure Image where
  init : ByteArray
  template : ByteArray
  runtime : ByteArray
  gas : Nat

def octets (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat

def Job.creation (q : Job) (i : Image) : CreationInput := ⟨i.init, q.args⟩

structure PathData where
  unit : SourceUnit
  abi : List (Nat × Nat)
  w : Certificate

/-- The prover cannot replace any byte field, user selection or gas claim. -/
def PathData.bind (p : PathData) (q : Job) (i : Image) : Subject :=
  ⟨p.unit, q.name, p.abi, p.w, i.runtime, some i.gas⟩

/-- The three positive literal-source propositions in Binding.Leaf.statement.
A receipt, hash, AST-only theorem, counterexample, unbounded price or proof
about a different installed image is not a constructor. -/
inductive Checked (q : Job) (i : Image) (p : PathData) : Prop where
  | plain (same : octets i.template = octets i.runtime)
      (proof : SourceFile.Plain.Statement q.file (p.bind q i) (some (q.creation i)))
  | annotated (same : octets i.template = octets i.runtime)
      (b : SolidCore.Spec.Bundle)
      (proof : SourceFile.Statement q.file (p.bind q i) (some (q.creation i)) b)
  | linked (l : Link.Plan) (same : l.template = octets i.template)
      (proof : SourceFile.Plain.Deployment q.file (p.bind q i) (some (q.creation i)) l)

variable {q : Job} {i j : Image} {p : PathData}
  {c c' : TypeCheck.CheckedContract} {d d' : Source.State}

theorem Checked.scope (h : Checked q i p) : (p.bind q i).Scope (some (q.creation i)) :=
  match h with
  | .plain _ pf => (SourceFile.Plain.covered _ _ _ pf).2
  | .annotated _ _ pf => (SourceFile.covered _ _ _ _ pf).2.1
  | .linked _ _ pf => (SourceFile.Plain.active _ _ _ _ pf).2

def resultState : Option TypeCheck.CoreCallResult → Option Source.State
  | some (.returned st _) => some st
  | _ => none

/-- The independent constructor does not inspect target init code. -/
def start (q : Job) (c : TypeCheck.CheckedContract) : Option Source.State :=
  resultState ((⟨ByteArray.empty, q.args⟩ : CreationInput).source c)

def Reads (q : Job) (c : TypeCheck.CheckedContract) : Prop :=
  ∃ r, SourceFile.resolve q.file = some r ∧ r.contract = q.name ∧
    TypeCheck.CheckedInput.contract r.unit q.name = .ok c

theorem Reads.unique (a : Reads q c) (b : Reads q c') : c = c' :=
  let ⟨r, hr, _, cr⟩ := a
  let ⟨t, ht, _, ct⟩ := b
  let equal : r = t := Option.some.inj (hr.symm.trans ht)
  let atR : TypeCheck.CheckedInput.contract r.unit q.name = .ok c' :=
    Eq.mpr (congrArg (fun x : SourceFile.Contents =>
      TypeCheck.CheckedInput.contract x.unit q.name = .ok c') equal) ct
  Except.ok.inj (cr.symm.trans atR)

/-- This statement has no stage budget, function whitelist, source fuel,
proof recipe, compiler, solver, optimizer flags or caller-selected oracle. -/
def Runs (c : TypeCheck.CheckedContract) (d : Source.State)
    (code : ByteArray) (price : Nat) : Prop :=
  OnCalls c fun a call => ∃ out, Link.source c d a call out ∧ Above code price a call out ∧
    ∀ g actual, Final.Target.runWithFrom a g code call = some actual →
      actual = out ∨ (Shapes.Inert call actual ∧ g < price)

/-- For direct deployments the two byte strings coincide. For linked
deployments retain the complete template walk, hole coverage and byte
equation with values calculated from the same source constructor. -/
def Template (c : TypeCheck.CheckedContract) (d : Source.State) (i : Image) : Prop :=
  octets i.template = octets i.runtime ∨
    ∃ (l : Link.Plan) (w : Certificate) (ws : Link.Words),
      l.template = octets i.template ∧
      l.words w.path c.core.immutableFields d = some ws ∧ l.Bound w ws i.runtime

structure BehaviorAt (q : Job) (i : Image) (c : TypeCheck.CheckedContract) (d : Source.State) : Prop where
  ready : ∃ call, Certificate.valid c call ∧ ∀ k, d.loadSlot k = slotValue call.storage k
  creation : ∃ obs, (q.creation i).installed c i.runtime d obs
  template : Template c d i
  bounded : i.gas < 2 ^ 64
  runtime : Runs c d i.runtime i.gas

def Realizes (q : Job) (i : Image) : Prop :=
  ∃ c d, Reads q c ∧ start q c = some d ∧ BehaviorAt q i c d

private theorem tied {obs : Observable} (h : (q.creation i).installed c i.runtime d obs) :
    start q c = some d :=
  let ⟨_, hs, _⟩ := h.2
  congrArg resultState hs

private theorem ready (hs : (p.bind q i).Scope (some (q.creation i)))
    (decl : TypeCheck.CheckedInput.contract p.unit q.name = .ok c)
    (post : start q c = some d) :
    ∃ call, Certificate.valid c call ∧ ∀ k, d.loadSlot k = slotValue call.storage k :=
  let ⟨e, st, _, call, he, hst, valid, storage⟩ := hs.2 _ rfl
  let equal : e = c := Except.ok.inj (he.symm.trans decl)
  let computed : start q e = some st := congrArg resultState hst
  let same : st = d := Option.some.inj (computed.symm.trans ((congrArg (start q) equal).trans post))
  ⟨call, Eq.mp (congrArg (fun x => Certificate.valid x call) equal) valid,
    fun k => (congrArg (fun u : Source.State => u.loadSlot k) same).symm.trans (storage k)⟩

private def EmptyMapRuns (c : TypeCheck.CheckedContract) (code : ByteArray) (g : Nat) : Prop :=
  OnCalls c fun a call => ∃ o, SourceResult c a call o ∧ Above code g a call o ∧
    ∀ gas out, Final.Target.runWithFrom a gas code call = some out →
      out = o ∨ (Shapes.Inert call out ∧ gas < g)

/-- The framed theorem, rather than a premise that the immutable map is empty,
is what lets a direct proof enter the same source semantics as a linked one. -/
private theorem direct (unchanged : octets i.template = octets i.runtime)
    (h : (p.bind q i).Claim (some (q.creation i)))
    (b : SolidCore.Spec.Bundle)
    (hr : SourceFile.resolve q.file = some (SourceFile.expected (p.bind q i) b)) :
    Realizes q i :=
  let s := p.bind q i
  let ⟨c, d, obs, hc, install, _⟩ := h.2 _ rfl
  let full := Subject.implements (s := s) (h.1.1.2.2 i.gas rfl).1 (gas := i.gas) rfl
  let ⟨small, other, ho, _, all⟩ := full
  let same : other = c := Except.ok.inj (ho.symm.trans hc)
  let core : EmptyMapRuns c i.runtime i.gas :=
    Eq.mp (congrArg (fun t => EmptyMapRuns t i.runtime i.gas) same) all
  let post := tied (q := q) (i := i) install
  let scope := Subject.Claim.inhabited s _ h
  ⟨c, d, ⟨_, hr, rfl, hc⟩, post, ready (p := p) (i := i) scope hc post,
    ⟨obs, install⟩, Or.inl unchanged, small, fun a ha hn call hv =>
      let ⟨out, src, hi, lo⟩ := core a ha hn call hv
      let ⟨v, step, hit⟩ := h.1.2.1 c hc a ha hn call hv (Link.state d call.storage)
        ⟨Loop.getD_storage_empty _, rfl⟩
      ⟨out, ⟨s.w.fuel, step.trans (congrArg some (hit.unique src))⟩, hi, lo⟩⟩

private theorem relocated (l : Link.Plan) (template : l.template = octets i.template)
    (h : SourceFile.Plain.Deployment q.file (p.bind q i) (some (q.creation i)) l) :
    Realizes q i :=
  let s := p.bind q i
  let ⟨_, read, _⟩ := h.1
  let ⟨x, c, d, o, _, hx, hc, _, _, installed, words, bound, cap, small, keep, _⟩ := h.2
  let price : i.gas = s.w.gas := Option.some.inj cap
  let ins : (q.creation i).installed c i.runtime d o :=
    Eq.mpr (congrArg (fun y : CreationInput => y.installed c i.runtime d o)
      (Option.some.inj hx)) installed
  let post := tied (q := q) (i := i) ins
  let run : Runs c d i.runtime s.w.gas := fun a ha hn call valid =>
    let ⟨out, atFuel, _, _, high, low⟩ := keep a ha hn call valid
    ⟨out, ⟨s.w.fuel, atFuel⟩, high, low⟩
  ⟨c, d, ⟨_, read, rfl, hc⟩, post,
    ready (p := p) (i := i) (SourceFile.Plain.active _ _ _ _ h).2 hc post,
    ⟨o, ins⟩, Or.inr ⟨l, s.w, _, template, words, bound⟩,
    Eq.mpr (congrArg (fun n => n < 2 ^ 64) price) small,
    Eq.mpr (congrArg (Runs c d i.runtime) price) run⟩

theorem Checked.realizes (h : Checked q i p) : Realizes q i :=
  match h with
  | .plain ht pf =>
    let ⟨b, hr, _⟩ := pf.1
    direct (q := q) (i := i) (p := p) ht pf.2.1 b hr
  | .annotated ht b pf => direct (q := q) (i := i) (p := p) ht pf.2.1.1 b pf.1
  | .linked l ht pf => relocated (q := q) (i := i) (p := p) l ht pf

theorem Runs.paid {code : ByteArray} {g : Nat} (h : Runs c d code g) :
    Edge c (Link.source c d) (PaidAtLeast code g) :=
  fun a ha hn call hv out =>
    let ⟨_, source, high, _⟩ := h a ha hn call hv
    ⟨fun seen => ⟨g, Nat.le_refl g, (high g (Nat.le_refl g)).trans (congrArg some (Link.unique source seen))⟩,
      fun observed =>
        let ⟨n, hn', run⟩ := observed
        Eq.mp (congrArg (Link.source c d a call)
          (Option.some.inj ((high n hn').symm.trans run))) source⟩

/-- Proved at the separate sufficient thresholds of each image, not just at one common budget.
Below a threshold BehaviorAt.runtime still rules out new successes. -/
def Agree (q : Job) (i j : Image) : Prop :=
  ∃ c d left right, Reads q c ∧ start q c = some d ∧
    BehaviorAt q i c d ∧ BehaviorAt q j c d ∧
    (q.creation i).installed c i.runtime d left ∧
    (q.creation j).installed c j.runtime d right ∧
    left.logs = right.logs ∧ left.storage = right.storage ∧
    (OnCalls c fun a call => ∃ out, Link.source c d a call out ∧
      Above i.runtime i.gas a call out ∧ Above j.runtime j.gas a call out) ∧
    (∀ initial steps, History c (PaidAtLeast i.runtime i.gas) initial steps ↔
      History c (PaidAtLeast j.runtime j.gas) initial steps) ∧
    ∀ steps, History c (PaidAtLeast i.runtime i.gas) left.storage steps ↔
      History c (PaidAtLeast j.runtime j.gas) right.storage steps

theorem Realizes.agree (x : Realizes q i) (y : Realizes q j) : Agree q i j :=
  let ⟨c₁, d₁, hc₁, start₁, left⟩ := x
  let ⟨c₂, d₂, hc₂, start₂, other⟩ := y
  let ec := hc₂.unique hc₁
  let ed := Option.some.inj (start₂.symm.trans ((congrArg (start q) ec).trans start₁))
  let right : BehaviorAt q j c₁ d₁ :=
    Eq.mp (congrArg (BehaviorAt q j c₁) ed)
      (Eq.mp (congrArg (fun c => BehaviorAt q j c d₂) ec) other)
  let ⟨l, hl⟩ := left.creation
  let ⟨r, hr⟩ := right.creation
  let ⟨_, _, _, _, _, _, logs₁, store₁, _⟩ := hl
  let ⟨_, _, _, _, _, _, logs₂, store₂, _⟩ := hr
  let same := funext fun k => (store₁ k).trans (store₂ k).symm
  let edge := left.runtime.paid.symm.trans right.runtime.paid
  ⟨c₁, d₁, l, r, hc₁, start₁, left, right, hl, hr, logs₁.trans logs₂.symm, same,
    fun a ha hn call hv =>
      let ⟨o, src, yes, _⟩ := left.runtime a ha hn call hv
      let ⟨_, src', otherRun, _⟩ := right.runtime a ha hn call hv
      ⟨o, src, yes, fun g hg => (otherRun g hg).trans (congrArg some (Link.unique src' src))⟩,
    fun _ _ => edge.history,
    fun steps =>
      let move := congrArg (fun st => History c₁ (PaidAtLeast j.runtime j.gas) st steps) same
      Iff.trans (edge.history (σ := l.storage) (es := steps)) ⟨Eq.mp move, Eq.mpr move⟩⟩

private theorem Runs.success {bytes : ByteArray} {price a gas : Nat}
    {call : Call} {out : Observable} (h : Runs c d bytes price)
    (ha : a < 2 ^ 160) (hne : a ≠ selfAddress) (hc : Certificate.valid c call)
    (seen : Final.Target.runWithFrom a gas bytes call = some out)
    (success : out.success = true) : Link.source c d a call out :=
  let ⟨_, ref, _, every⟩ := h a ha hne call hc
  let same := (every gas out seen).resolve_right fun failed =>
    Bool.false_ne_true (failed.1.1.symm.trans success)
  Eq.mpr (congrArg (Link.source c d a call) same) ref

/-- A distinguishing pair of *successful* results refutes joint correctness
at any two budgets. No lower-bound premise, and no comparing gas spent. -/
theorem Realizes.no_two_successes (x : Realizes q i) (y : Realizes q j) :
    ∃ c, Reads q c ∧ OnCalls c fun a call =>
      ∀ g h u v, Final.Target.runWithFrom a g i.runtime call = some u →
        Final.Target.runWithFrom a h j.runtime call = some v →
        u.success = true → v.success = true → u = v :=
  let ⟨c, _, _, _, hc, _, left, right, _⟩ := x.agree y
  ⟨c, hc, fun _ ha hn _ valid _ _ _ _ a b yes yes' =>
    Link.unique (left.runtime.success ha hn valid a yes)
      (right.runtime.success ha hn valid b yes')⟩

end Certify.Translation.Images
