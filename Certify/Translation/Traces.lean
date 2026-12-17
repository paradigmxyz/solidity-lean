import Certify.Translation.Passes

/-!
# Observable histories of a translated contract

One invocation can choose its sender, value and arguments after observing every
previous result. The next invocation must see the storage returned by the last
one, *including on a revert*. There is no constraint on the first storage map.

A finite history has a single threshold above which **each call may choose
its own gas**. On the cut-point route the threshold depends on the history.
This is neither a uniform resource guarantee nor a model of reentrant calls.
A history describes top-level calls in the same fixed execution context.
-/

namespace Certify.Translation
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal SolarTV

structure Interaction where
  sender : Nat
  call : Call
  result : Observable

namespace Interaction

def Allowed (c : TypeCheck.CheckedContract) (e : Interaction) : Prop :=
  e.sender < 2 ^ 160 ∧ e.sender ≠ selfAddress ∧ Certificate.valid c e.call

def Holds (b : Behavior) (e : Interaction) : Prop := b e.sender e.call e.result

end Interaction

/-- The link is extensional: a representation of the same storage by different
lists (including repeated and zero slots) need not be byte-identical. -/
def Linked : (Nat → Nat) → List Interaction → Prop
  | _, [] => True
  | σ, e :: es => slotValue e.call.storage = σ ∧ Linked e.result.storage es

def History (c : TypeCheck.CheckedContract) (b : Behavior)
    (σ : Nat → Nat) (es : List Interaction) : Prop :=
  Linked σ es ∧ ∀ e ∈ es, e.Allowed c ∧ e.Holds b

variable {c : TypeCheck.CheckedContract} {s : Subject} {σ : Nat → Nat}
  {es : List Interaction} {X Y : Behavior}

theorem Edge.history (same : Edge c X Y) :
    History c X σ es ↔ History c Y σ es := by
  refine and_congr_right fun _ => forall_congr' fun e => forall_congr' fun _ => ?_
  exact and_congr_right fun ⟨ha, hn, hv⟩ => same _ ha hn _ hv _

/-- Within each interaction every budget above the threshold works. The
quantifier is inside the step, so later calls can use different budgets. -/
def Above (bytes : ByteArray) (n : Nat) : Behavior :=
  fun a call obs => ∀ gas ≥ n, Final.Target.runWithFrom a gas bytes call = some obs

def AtLimit (bytes : ByteArray) : Behavior :=
  fun a call obs => ∃ n, Above bytes n a call obs

/-- An eventual target result can only be the unique source result, even
on the route without a uniform bound. -/
theorem Subject.Guarantee.limit (h : s.Guarantee)
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c) :
    Edge c (SourceResult c) (AtLimit s.bytes) := by
  obtain ⟨⟨_, checked, _, _, _, step⟩, total, _⟩ := h
  cases checked.symm.trans decl
  intro a ha hn call hv out
  refine ⟨(step a ha hn call hv out).1, ?_⟩
  rintro ⟨n, run⟩
  obtain ⟨obs, src⟩ := total _ checked a ha hn call hv
  obtain ⟨m, high⟩ := (step a ha hn call hv obs).1 src
  have eq := Option.some.inj ((high _ (Nat.le_max_left m n)).symm.trans
    (run _ (Nat.le_max_right m n)))
  exact eq ▸ src

/-- Take the maximum of the finitely many thresholds, without assuming
there is a maximum across all possible calls. -/
theorem History.atLimit {bytes : ByteArray} :
    History c (AtLimit bytes) σ es ↔ ∃ n, History c (Above bytes n) σ es := by
  constructor
  · rintro ⟨link, runs⟩
    suffices ∃ n, ∀ e ∈ es, e.Allowed c ∧ e.Holds (Above bytes n) by
      obtain ⟨n, all⟩ := this
      exact ⟨n, link, all⟩
    clear link
    induction es with
    | nil => exact ⟨0, by simp⟩
    | cons e rest ih =>
      obtain ⟨ok, n, hit⟩ := runs e List.mem_cons_self
      obtain ⟨m, tail⟩ := ih fun x hx => runs x (List.mem_cons_of_mem _ hx)
      refine ⟨max n m, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact ⟨ok, fun g ge => hit g ((Nat.le_max_left n m).trans ge)⟩
      · obtain ⟨hv, run⟩ := tail _ mem
        exact ⟨hv, fun g ge => run g ((Nat.le_max_right n m).trans ge)⟩
  · rintro ⟨n, link, runs⟩
    exact ⟨link, fun e he => ⟨(runs e he).1, n, (runs e he).2⟩⟩

/-- Eventual observable equivalence over an entire sequence, including
duplicate calls, different senders and failed transactions. -/
theorem Subject.Guarantee.history (h : s.Guarantee)
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c) :
    History c (SourceResult c) σ es ↔ ∃ n, History c (Above s.bytes n) σ es :=
  (h.limit decl).history.trans History.atLimit

/-- Every compiled row has exactly the source histories; this does not need
a termination theorem or a uniform resource bound. -/
theorem Subject.Preserves.history (h : s.Preserves)
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    {r : Row} (mem : r ∈ s.stages) :
    History c (SourceResult c) σ es ↔ History c (rowResult r) σ es := by
  obtain ⟨_, checked, _, _, every, _⟩ := h
  cases checked.symm.trans decl
  exact (every r mem).history

/-- The same uniform gas threshold works for a history of *any* length
when the compiler provides one. -/
theorem Implements.history {u : SourceUnit} {name : String} {code : ByteArray} {g : Nat}
    (h : Implements u name code g) (decl : TypeCheck.CheckedInput.contract u name = .ok c) :
    History c (SourceResult c) σ es ↔ History c (Above code g) σ es := by
  have edge : Edge c (SourceResult c) (Above code g) := by
    obtain ⟨_, _, checked, _, all⟩ := h
    cases checked.symm.trans decl
    intro a ha hn call hv out
    obtain ⟨obs, src, ok, _⟩ := all a ha hn call hv
    refine ⟨fun hr => src.unique hr ▸ ok, fun run => ?_⟩
    have eq := Option.some.inj ((ok g le_rfl).symm.trans (run g le_rfl))
    exact eq ▸ src
  exact edge.history

/-- Even if optimization changes IRs, dispatch order, proof technique, gas,
or the number of passes, both sets of histories coincide at sufficient gas. -/
theorem Subject.Guarantee.agree {t : Subject}
    (left : s.Guarantee) (right : t.Guarantee)
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (same : TypeCheck.CheckedInput.contract t.unit t.contract = .ok c) :
    (∃ n, History c (Above s.bytes n) σ es) ↔ ∃ n, History c (Above t.bytes n) σ es :=
  (left.history decl).symm.trans (right.history same)

/-- A specification is an arbitrary predicate on the initial store and the
entire observable history. It can constrain the sequence of calls, e.g. by
requiring the next argument to depend on a previous result. It need not be
encoded in the compiler or a specification DSL. Application still requires
a separate source proof. -/
theorem Subject.Guarantee.transfer (h : s.Guarantee)
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (P : (Nat → Nat) → List Interaction → Prop)
    (source : ∀ start steps, History c (SourceResult c) start steps → P start steps) :
    ∀ start steps, (∃ n, History c (Above s.bytes n) start steps) → P start steps :=
  fun start steps ran => source start steps ((h.history decl).mpr ran)

/-- Whatever the gas schedule, each extra outcome permitted by the
simulation is a failure with no writes and no logs. Such a failure may
have different revert data, so this is deliberately not `transfer`. -/
def MayFail (b : Behavior) : Behavior :=
  fun a call obs => b a call obs ∨ Shapes.Inert call obs

def AnyGas (bytes : ByteArray) : Behavior :=
  fun a call obs => ∃ gas, Final.Target.runWithFrom a gas bytes call = some obs

theorem Subject.Preserves.anyGas (h : s.Preserves)
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (ran : History c (AnyGas s.bytes) σ es) :
    History c (MayFail (SourceResult c)) σ es := by
  obtain ⟨_, checked, _, _, _, every⟩ := h
  cases checked.symm.trans decl
  refine ⟨ran.1, ?_⟩
  intro e he
  obtain ⟨ok, gas, hit⟩ := ran.2 e he
  exact ⟨ok, (every _ ok.1 ok.2.1 _ ok.2.2 _).2 gas hit⟩

/-- An execution observed at actual budgets (which may differ from one
transaction to the next), all at least the lower bound. -/
def PaidAtLeast (bytes : ByteArray) (lower : Nat) : Behavior :=
  fun a call obs => ∃ g ≥ lower, Final.Target.runWithFrom a g bytes call = some obs

theorem Implements.historiesAt {u : SourceUnit} {name : String} {code : ByteArray} {g : Nat}
    (h : Implements u name code g) (decl : TypeCheck.CheckedInput.contract u name = .ok c) :
    History c (SourceResult c) σ es ↔ History c (PaidAtLeast code g) σ es := by
  have same : Edge c (SourceResult c) (PaidAtLeast code g) := by
    obtain ⟨_, _, checked, _, every⟩ := h
    cases checked.symm.trans decl
    intro a ha hn call hv out
    obtain ⟨obs, src, ok, _⟩ := every a ha hn call hv
    constructor
    · intro hit
      exact ⟨g, le_rfl, src.unique hit ▸ ok g le_rfl⟩
    · rintro ⟨k, ge, run⟩
      have eq := Option.some.inj ((ok k ge).symm.trans run)
      exact eq ▸ src
  exact same.history

/-- No lower bound is needed to transfer a property that assumes only
successful top-level transactions. A spurious failure cannot be used to
justify success at a later step with arbitrary storage. -/
theorem Subject.Preserves.successful (h : s.Preserves)
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (ran : History c (AnyGas s.bytes) σ es)
    (ok : ∀ e ∈ es, e.result.success = true) :
    History c (SourceResult c) σ es := by
  obtain ⟨link, every⟩ := h.anyGas decl ran
  refine ⟨link, ?_⟩
  intro e he
  obtain ⟨hv, yes | inert⟩ := every e he
  · exact ⟨hv, yes⟩
  · exact (Bool.false_ne_true (inert.1.symm.trans (ok e he))).elim

/-- info: 'Certify.Translation.Subject.Guarantee.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.Guarantee.agree

/-- info: 'Certify.Translation.Subject.Guarantee.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.Guarantee.transfer

/-- info: 'Certify.Translation.Subject.Preserves.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.Preserves.successful

/-- info: 'Certify.Translation.Subject.Preserves.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.Preserves.history

/-- info: 'Certify.Translation.Implements.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.history

/-- info: 'Certify.Translation.Implements.historiesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.historiesAt

end Certify.Translation
