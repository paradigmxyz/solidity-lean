import Certify.Translation.Images

/-!
Ordered row agreement, with the immutable map selected by the constructor.
This consequence of positive deployment leaves also applies when the route
can prove a threshold for each call but cannot publish a uniform bound.
It does not turn proof-only runs into bytecode-producing compilations.
-/

namespace Certify.Translation.Images

open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal
open SolidCore.Refinement.Generic SolarTV

abbrev RowView := Row → Behavior

def Adjacent (c : TypeCheck.CheckedContract) (view : RowView)
    (a : Behavior) (rows : List Row) : Prop :=
  List.rec (motive := fun _ => Behavior → Prop)
    (fun _ => True)
    (fun r _ ih cur => Edge c cur (view r) ∧ ih (view r))
    rows a

/-- The equivalence holds for one fixed view. Changing an oracle
mid-chain would not license transitivity. -/
theorem adjacent_iff (c : TypeCheck.CheckedContract) (view : RowView) :
    ∀ a rows, Adjacent c view a rows ↔ ∀ r ∈ rows, Edge c a (view r)
  | _, [] => ⟨fun _ _ h => (nomatch h), fun _ => True.intro⟩
  | a, r :: rs =>
    let tail := adjacent_iff c view (view r) rs
    ⟨fun h t ht => (List.mem_cons.mp ht).elim
      (fun e => Eq.mpr (congrArg (fun w => Edge c a (view w)) e) h.1)
      (fun inside => h.1.trans (tail.mp h.2 t inside)),
      fun all =>
        let head := all r List.mem_cons_self
        ⟨head, tail.mpr (fun t ht => head.symm.trans (all t (List.mem_cons_of_mem r ht)))⟩⟩

/-- Neither linking nor the row evaluator is an unproved hypothesis. -/
def Uses (s : Subject) (c : TypeCheck.CheckedContract) (d : Source.State)
    (v : RowView) : Prop :=
  v = rowResult ∨ ∃ (l : Link.Plan) (ws : Link.Words),
    l.words s.w.path c.core.immutableFields d = some ws ∧
    l.Bound s.w ws s.bytes ∧ v = Link.originalRow ws

def FromDeployment (s : Subject) (x : CreationInput)
    (c : TypeCheck.CheckedContract) (d : Source.State) : Prop :=
  ∃ o v, x.installed c s.bytes d o ∧
    s.Scope (some x) ∧ matchesInterface s.abi c = true ∧ Uses s c d v ∧
    Adjacent c v (Link.source c d) s.stages ∧ Edge c (Link.source c d) (AtLimit s.bytes)

def Recorded (file : List Nat) (s : Subject) (x : CreationInput) : Prop :=
  let q : Job := ⟨file, s.contract, x.words⟩
  ∃ c d, Reads q c ∧ start q c = some d ∧ FromDeployment s x c d

variable {file : List Nat} {s : Subject} {x : CreationInput} {c : TypeCheck.CheckedContract}
  {d : Source.State}

private theorem withState (hc : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (frame : s.Framed) (state : Source.State) :
    Edge c (Link.source c state) (SourceResult c) :=
  fun a ha hn call valid out =>
    let ⟨observed, run, src⟩ := frame c hc a ha hn call valid (Link.state state call.storage)
      ⟨Loop.getD_storage_empty _, rfl⟩
    let actual : Link.source c state a call observed := ⟨s.w.fuel, run⟩
    ⟨fun h => Eq.mp (congrArg (SourceResult c a call) (Link.unique actual h)) src,
      fun h => Eq.mp (congrArg (Link.source c state a call) (src.unique h)) actual⟩

private theorem ordinary (b : SolidCore.Spec.Bundle)
    (fileOK : SourceFile.resolve file = some (SourceFile.expected s b))
    (claim : s.Claim (some x)) : Recorded file s x :=
  let ⟨c₀, hc₀, abi, _, every, _⟩ := claim.1.1.1
  let ⟨c₁, d₁, obs, hc₁, installs, _⟩ := claim.2 x rfl
  let hc : c₁ = c₀ := Except.ok.inj (hc₁.symm.trans hc₀)
  let inst : x.installed c₀ s.bytes d₁ obs :=
    Eq.mp (congrArg (fun u => x.installed u s.bytes d₁ obs) hc) installs
  let ⟨_, source, _⟩ := inst.2
  let state := withState (s := s) hc₀ claim.1.2.1 d₁
  ⟨c₀, d₁, ⟨_, fileOK, rfl, hc₀⟩, congrArg resultState source, obs, rowResult, inst,
    Subject.Claim.inhabited s (some x) claim, abi, Or.inl rfl,
    (adjacent_iff c₀ rowResult _ _).mpr (fun r mem => state.trans (every r mem)),
    state.trans (claim.1.1.limit hc₀)⟩

theorem recordedPlain (h : SourceFile.Plain.Statement file s (some x)) : Recorded file s x :=
  let ⟨b, reads, _⟩ := h.1
  ordinary b reads h.2.1

theorem recordedPolicy {b : SolidCore.Spec.Bundle}
    (h : SourceFile.Statement file s (some x) b) : Recorded file s x :=
  ordinary b h.1 h.2.1.1

private theorem fromLink {ws : Link.Words} (keep : Link.Preserves s c d ws)
    (r : Row) (mem : r ∈ s.stages) :
    Edge c (Link.source c d) (Link.originalRow ws r) :=
  fun a ha hn call valid out =>
    let ⟨t, run, _, rs, _⟩ := keep a ha hn call valid
    let src : Link.source c d a call t := ⟨s.w.fuel, run⟩
    let row : r.run (Link.oracle a ws) call = some t := rs r mem
    ⟨fun seen => Eq.mp (congrArg (Link.originalRow ws r a call) (Link.unique src seen)) row,
      fun seen => Eq.mp (congrArg (Link.source c d a call)
        (Option.some.inj (row.symm.trans seen))) src⟩

private theorem fromLinkLimit {ws : Link.Words} (keep : Link.Preserves s c d ws) :
    Edge c (Link.source c d) (AtLimit s.bytes) :=
  fun a ha hn call valid out =>
    let ⟨t, run, _, _, paid, _⟩ := keep a ha hn call valid
    let src : Link.source c d a call t := ⟨s.w.fuel, run⟩
    ⟨fun seen => ⟨s.w.gas, fun n ge => (paid n ge).trans (congrArg some (Link.unique src seen))⟩,
      fun seen =>
        let ⟨k, ok⟩ := seen
        let eq := Option.some.inj
          ((paid _ (Nat.le_max_left s.w.gas k)).symm.trans (ok _ (Nat.le_max_right s.w.gas k)))
        Eq.mp (congrArg (Link.source c d a call) eq) src⟩

theorem recordedLink {l : Link.Plan}
    (h : SourceFile.Plain.Deployment file s (some x) l) : Recorded file s x :=
  let ⟨_, read, _⟩ := h.1
  let ⟨y, t, st, o, ws, hx, hc, abi, _, dep, words, bound, _, _, keep, _⟩ := h.2
  let installed : x.installed t s.bytes st o :=
    Eq.mpr (congrArg (fun z : CreationInput => z.installed t s.bytes st o) (Option.some.inj hx)) dep
  let ⟨_, src, _⟩ := installed.2
  ⟨t, st, ⟨_, read, rfl, hc⟩, congrArg resultState src, o, Link.originalRow ws, installed,
    (SourceFile.Plain.active _ _ _ _ h).2, abi, Or.inr ⟨l, ws, words, bound, rfl⟩,
    (adjacent_iff _ _ _ _).mpr (fromLink keep), fromLinkLimit keep⟩

/-- Compare any two recorded rows, not necessarily adjacent, on either
side of the schedule boundary. The same literal file, selected contract and constructor
arguments determine the same source state. A finite history may still need
a different gas threshold on each build, depending on the whole history. -/
theorem Recorded.compare {t : Subject} {y : CreationInput}
    (left : Recorded file s x) (right : Recorded file t y)
    (name : s.contract = t.contract) (args : x.words = y.words) :
    ∃ c d v w, Reads ⟨file, s.contract, x.words⟩ c ∧
      start ⟨file, s.contract, x.words⟩ c = some d ∧
      Uses s c d v ∧ Uses t c d w ∧
      (∀ r ∈ s.stages, ∀ k ∈ t.stages, Edge c (v r) (w k)) ∧
      (∀ σ steps, (∃ n, History c (Above s.bytes n) σ steps) ↔
        ∃ m, History c (Above t.bytes m) σ steps) ∧
      (∀ r ∈ s.stages, ∀ σ steps, History c (v r) σ steps ↔
        ∃ n, History c (Above t.bytes n) σ steps) ∧
      (∀ k ∈ t.stages, ∀ σ steps, History c (w k) σ steps ↔
        ∃ n, History c (Above s.bytes n) σ steps) :=
  let q : Job := ⟨file, s.contract, x.words⟩
  let other : Job := ⟨file, t.contract, y.words⟩
  let same : q = other :=
    (congrArg (fun n => Job.mk file n x.words) name).trans (congrArg (Job.mk file t.contract) args)
  let ⟨c₁, d₁, read, begin₁, first⟩ := left
  let ⟨c₂, d₂, read₂, begin₂, second⟩ := right
  let ec := Reads.unique (q := q) (c := c₂) (c' := c₁)
    (Eq.mpr (congrArg (fun r => Reads r c₂) same) read₂) read
  let starts : start q c₂ = some d₂ :=
    (congrArg (fun r => start r c₂) same).trans begin₂
  let ed := Option.some.inj (starts.symm.trans ((congrArg (start q) ec).trans begin₁))
  let corrected : FromDeployment t y c₁ d₁ :=
    Eq.mp (congrArg (FromDeployment t y c₁) ed)
      (Eq.mp (congrArg (fun z => FromDeployment t y z d₂) ec) second)
  let ⟨_, v, _, _, _, hv, firstRows, last₁⟩ := first
  let ⟨_, w, _, _, _, hw, secondRows, last₂⟩ := corrected
  let e := (adjacent_iff c₁ v (Link.source c₁ d₁) s.stages).mp firstRows
  let f := (adjacent_iff c₁ w (Link.source c₁ d₁) t.stages).mp secondRows
  ⟨c₁, d₁, v, w, read, begin₁, hv, hw,
    fun r hr k hk => (e r hr).symm.trans (f k hk),
    fun σ steps => (History.atLimit (bytes := s.bytes) (c := c₁) (σ := σ) (es := steps)).symm.trans
      ((last₁.symm.trans last₂).history.trans History.atLimit),
    fun r hr _ _ => ((e r hr).symm.trans last₂).history.trans History.atLimit,
    fun k hk _ _ => ((f k hk).symm.trans last₁).history.trans History.atLimit⟩

theorem Checked.recorded {q : Job} {i : Image} {p : PathData} (h : Checked q i p) :
    Recorded q.file (p.bind q i) (q.creation i) :=
  match h with
  | .plain _ pf => recordedPlain pf
  | .annotated _ _ pf => recordedPolicy pf
  | .linked _ _ pf => recordedLink pf

end Certify.Translation.Images
