import Certify.Translation.LinkLayout
import Certify.Translation.Install

/-!
# Translation indexed by a successful deployment

The ordinary runtime theorem initializes a call with no immutable bindings.
Applying it to a linked template would prove the wrong proposition. Here
the constructor determines the map. The source dispatcher and original
machine rows both use it for every call. A single uniform bound covers all
runtime selectors; it is not the cost or the limit of the creation frame.
-/

namespace Certify.Translation.Link
open SolarTV SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Universal

def source (c : TypeCheck.CheckedContract) (d : Source.State) : Behavior :=
  fun a call obs => ∃ fuel, runFrom d a fuel c call = some obs

def originalRow (ws : Words) (r : Row) : Behavior :=
  fun a call obs => r.run (oracle a ws) call = some obs

/-- The same result at every stage. Besides termination with the certified
fuel, quantify over arbitrary initial storage and over arbitrary frame state
with the right storage, empty log and the installed immutable map. -/
def Preserves (s : Subject) (c : TypeCheck.CheckedContract) (d : Source.State) (ws : Words) : Prop :=
  OnCalls c fun a call => ∃ obs,
    runFrom d a s.w.fuel c call = some obs ∧
    (∀ st, Initial st call.storage → st.immutables = d.immutables →
      dispatch a s.w.fuel c st call = some obs) ∧
    (∀ r ∈ s.stages, originalRow ws r a call obs) ∧ Above s.bytes s.w.gas a call obs ∧
    ∀ g out, Final.Target.runWithFrom a g s.bytes call = some out →
      out = obs ∨ (Shapes.Inert call out ∧ g < s.w.gas)

def Statement (s : Subject) (creation : Option CreationInput) (l : Plan) : Prop :=
  ∃ x c d installed ws, creation = some x ∧ TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧
    matchesInterface s.abi c = true ∧ (∃ call, Certificate.valid c call) ∧
    x.installed c s.bytes d installed ∧ l.words s.w.path c.core.immutableFields d = some ws ∧
    l.Bound s.w ws s.bytes ∧ s.bound = some s.w.gas ∧ s.w.gas < 2 ^ 64 ∧
    Preserves s c d ws ∧
    ∀ steps, (History c (source c d) d.loadSlot steps ↔
      History c (Above s.bytes s.w.gas) installed.storage steps) ∧
      ∀ r ∈ s.stages, History c (source c d) d.loadSlot steps ↔
        History c (originalRow ws r) installed.storage steps

variable {s : Subject} {c : TypeCheck.CheckedContract} {d : Source.State}
  {ws : Words} {l : Plan} {a n m : Nat} {call : Call} {obs : Observable}

theorem extend (le : n ≤ m) (ran : runFrom d a n c call = some obs) :
    runFrom d a m c call = some obs := by
  simp only [runFrom, dispatch, Option.map_eq_some_iff] at ran ⊢
  obtain ⟨r, hr, out⟩ := ran
  exact ⟨r, Source.ABI.Contract.callCalldataAtFromWithContext?_fuel_mono le hr, out⟩

theorem unique {x y : Observable} (hx : source c d a call x) (hy : source c d a call y) : x = y := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact Option.some.inj ((extend (Nat.le_max_left i j) hi).symm.trans
    (extend (Nat.le_max_right i j) hj))

theorem histories (keep : Preserves s c d ws) (steps : List Interaction) :
    (History c (source c d) d.loadSlot steps ↔ History c (Above s.bytes s.w.gas) d.loadSlot steps) ∧
    ∀ r ∈ s.stages, History c (source c d) d.loadSlot steps ↔
      History c (originalRow ws r) d.loadSlot steps := by
  constructor
  · apply Edge.history
    intro a ha hn call hv out
    obtain ⟨obs, hs, _, _, gas, _⟩ := keep a ha hn call hv
    have src : source c d a call obs := ⟨_, hs⟩
    refine ⟨fun run => unique src run ▸ gas, fun run => ?_⟩
    exact Option.some.inj ((gas _ le_rfl).symm.trans (run _ le_rfl)) ▸ src
  · intro r hr
    apply Edge.history
    intro a ha hn call hv out
    obtain ⟨obs, hs, _, rows, _⟩ := keep a ha hn call hv
    have src : source c d a call obs := ⟨_, hs⟩
    refine ⟨fun run => unique src run ▸ rows r hr, fun run => ?_⟩
    exact Option.some.inj ((rows r hr).symm.trans run) ▸ src

/-- Proof search can only reduce this test on concrete data. No row, link,
ABI selector or low-gas case can be dropped. -/
def checkWith (w : Certificate) (c : TypeCheck.CheckedContract) (read : Lookup)
    (ws : Words) (code : ByteArray) : Bool :=
  let z := specialize ws w
  (selectors c).all (lower w.fuel w.blocks c.core read z.path.first) &&
  checkValue w.blocks c.core z.path.first (selectors c) .allSym &&
  (selectors c).all z.trace && !w.assembly.cert.reads &&
  w.assembly.check z.path.last code

def checkRuntime (w : Certificate) (c : TypeCheck.CheckedContract) (d : Source.State)
    (ws : Words) (code : ByteArray) : Bool :=
  checkWith w c d.immutable? ws code

theorem runtime (ok : checkRuntime s.w c d ws s.bytes = true) : Preserves s c d ws := by
  simp only [checkRuntime, checkWith, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨hl, hv⟩, ht⟩, noReads⟩, asm⟩ := ok
  have clear : s.w.assembly.cert.reads = false := by simpa using noReads
  have bounds := fun f hf => (lower_spec (c := c) (List.all_eq_true.mp hl f hf)).1
  intro a ha hn call valid
  obtain ⟨r, hit, first, same⟩ := runs ha bounds ht valid
  have atState : ∀ st, Initial st call.storage → st.immutables = d.immutables →
      dispatch a s.w.fuel c st call = some (Machine.observe call r.2 r.1) := by
    intro st init imms
    obtain ⟨out, src, mir⟩ := agreeAt ha hl hv valid st init imms
    exact src.trans (mir.symm.trans first)
  refine ⟨_, atState (state d call.storage) ⟨Loop.getD_storage_empty _, rfl⟩ rfl,
    atState, same, fun _ hg => Assembly.forward_from ha hn clear asm (n := s.w.blocks) hit hg, ?_⟩
  intro g out ran
  by_cases low : g < s.w.gas
  · exact (Assembly.backward_from ha hn clear asm (n := s.w.blocks) hit ran).imp id
      (fun fail => ⟨fail, low⟩)
  · exact .inl (Option.some.inj (ran.symm.trans
      (Assembly.forward_from ha hn clear asm (n := s.w.blocks) hit (Nat.le_of_not_lt low))))

def installedMap (s : Subject) (x : CreationInput) : Source.ImmutableMap :=
  match TypeCheck.CheckedInput.contract s.unit s.contract with
  | .error _ => {}
  | .ok c =>
    match x.source c with
    | some (.returned d _) => d.immutables
    | _ => {}

def check (s : Subject) (x : CreationInput) (l : Plan) (rows : Writes) : Bool :=
  match TypeCheck.CheckedInput.contract s.unit s.contract with
  | .error _ => false
  | .ok c =>
    matchesInterface s.abi c && x.check c s.bytes &&
      s.bound == some s.w.gas && decide (s.w.gas < 2 ^ 64) &&
      match l.wordsWith s.w.path c.core.immutableFields (lookup rows) with
      | none => false
      | some ws => l.check s.w ws s.bytes && checkWith s.w c (lookup rows) ws s.bytes

theorem sound (s : Subject) (x : CreationInput) (l : Plan)
    (rows : Writes) (installedWords : installedMap s x = written rows)
    (h : check s x l rows = true) : Statement s (some x) l := by
  unfold check at h
  split at h <;> try contradiction
  rename_i c hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨abi, init⟩, bound⟩, small⟩, rest⟩ := h
  obtain ⟨d, obs, installed⟩ := CreationInput.sound init
  obtain ⟨vs, hs, _, _, _, _, storage, _⟩ := installed.2
  simp only [installedMap, hc, hs] at installedWords
  have reads : lookup rows = d.immutable? := by
    rw [lookup_eq, ← installedWords]
    rfl
  rw [reads] at rest
  cases words : l.words s.w.path c.core.immutableFields d with
  | none => simp [Plan.words] at words; simp [words] at rest
  | some ws =>
    have get := words
    unfold Plan.words at get
    simp only [get, Bool.and_eq_true] at rest
    have keep := runtime (s := s) (d := d) (ws := ws) (c := c) rest.2
    refine ⟨x, c, d, obs, ws, rfl, hc, abi, Subject.domain abi, installed,
      words, Plan.bound rest.1, bound, small, keep, ?_⟩
    rw [show obs.storage = d.loadSlot from funext storage]
    exact histories keep

/-- A real call exists over the post-construction storage, including
all keys, not just the slots examined by this particular caller. -/
theorem inhabited (s : Subject) (x : Option CreationInput) (l : Plan)
    (h : Statement s x l) : s.Scope x := by
  obtain ⟨init, c, d, _, _, rfl, checked, _, ⟨call, valid⟩, installed, _⟩ := h
  refine ⟨⟨c, checked, call, valid⟩, ?_⟩
  intro y hy
  cases hy
  obtain ⟨_, vs, deployed, _, _, _, _, _, words⟩ := installed
  obtain ⟨_, v, _, value, fn, hf, args, len, clean, rfl⟩ := valid
  refine ⟨c, d, vs, _, checked, deployed,
    ⟨d.storage.toList, v, ?_, value, fn, hf, args, len, clean, rfl⟩, ?_⟩
  · intro kv mem; cases mem
  · exact fun k => (loads_of_wordsOk d words k).symm

/-- info: 'Certify.Translation.Link.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sound

/-- info: 'Certify.Translation.Link.inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inhabited

end Certify.Translation.Link
