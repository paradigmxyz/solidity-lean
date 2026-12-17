import Certify.Translation.Specification
import Certify.Translation.Parts

/-!
# Generate specification obligations on a checked stage

Prove a policy over a symbolic first-stage run. The already proved
bidirectional edge carries that result back to the independent source,
including dirty argument words, every starting store and any caller.
The postcondition never becomes a premise of the compiler proof.
-/

namespace Certify.Translation.Policy
open SolarTV SolidCore.Refinement SolidCore.Refinement.Universal SolidCore.Refinement.Generic
open SolidCore.Solidity.TypeCheck SolidCore.Spec SolidCore.Verify.AnyCaller

/-- Search proposes these four finite lists, never a truth value. -/
structure Witness where
  args : List Nat
  before : List (Nat × Nat)
  bad : List Nat
  after : List (Nat × Nat)
  deriving Lean.ToExpr, Inhabited

noncomputable def allTrue (b : Bundle) (ts : List Term) (env : Env) : Bool :=
  ts.all fun t => decide (eval b.spec.fns b.fuel t env ≠ 0)

noncomputable def Witness.check (w : Witness) (b : Bundle) (f : FnSpec) : Bool :=
  w.args.length == f.params.length && w.bad.length == f.rets.length &&
  w.args.all (· < 2 ^ 256) && w.bad.all (· < 2 ^ 256) &&
  match decodeWords f.params w.args, decodeWords f.rets w.bad with
  | some args, some bad =>
    let ctx := ctxAt callerAddress 0
    let pre : State := ⟨slotValue w.before, Ghost.zero, 0⟩
    let post : State := ⟨slotValue w.after, Ghost.zero, ctx.timestamp⟩
    let env := mkEnv ctx args [] pre pre
    allTrue b f.requires env && allTrue b b.spec.invariants env &&
      allTrue b f.succeedsIf env && !allTrue b f.ensures (mkEnv ctx args bad pre post)
  | _, _ => false

def identifies (s : Subject) (f : FnSpec) : Bool :=
  s.abi.contains (f.selector, f.params.length) && s.abi.all fun k =>
    k.1 < 2 ^ 32 && (k.1 != f.selector || k.2 == f.params.length)

variable {s : Subject} {c : CheckedContract} {b : Bundle} {f : FnSpec} {w : Witness}

theorem allTrue_iff {ts : List Term} {env : Env} :
    allTrue b ts env = true ↔ b.satAll ts env := by
  simp [allTrue, Bundle.satAll, Bundle.sat]

/-- The tree guides the proof, but is not part of the proposition a user
needs to trust. It must be the result of interpreting a checked row. -/
def query (s : Subject) (f : FnSpec) (paid : Bool) : Query :=
  ⟨f.selector, f.params.length, paid, .allSym, s.w.blocks⟩

/-- A selector summary says exactly what the first exported row does on
zero-value calls. Either a bounded symbolic run or an induction may prove
it. In particular, the user's requirements are not hypotheses here. -/
def Summary (s : Subject) (f : FnSpec) (t : Tree) : Prop :=
  ∀ a, a < 2 ^ 160 → f.selector < 2 ^ 32 → ∀ (xs : List Nat) (σ : List (Nat × Nat)),
    xs.length = f.params.length → (∀ x ∈ xs, x < 2 ^ 256) →
    rowResult (.mir s.w.path.first) a ⟨Abi.calldata f.selector xs, 0, σ⟩
      (t.eval ⟨xs, slotValue σ, solHash, a⟩).obs

/-- Independently check reachability of a success, even if the user
only asks for a postcondition conditional on success. -/
def Witness.succeeds (w : Witness) (t : Tree) : Bool :=
  (t.eval ⟨w.args, slotValue w.before, solHash, callerAddress⟩).success

def SuccessAt (s : Subject) (f : FnSpec) (w : Witness) : Prop :=
  f.selector < 2 ^ 32 → w.args.length = f.params.length → (∀ x ∈ w.args, x < 2 ^ 256) →
    ∃ o, rowResult (.mir s.w.path.first) callerAddress
      ⟨Abi.calldata f.selector w.args, 0, w.before⟩ o ∧ o.success = true

theorem active (live : SuccessAt s f w)
    (edge : Edge c (SourceResult c) (rowResult (.mir s.w.path.first)))
    (hi : matchesInterface s.abi c = true) (hk : identifies s f = true)
    (ok : w.check b f = true) : Active c b f := by
  simp only [identifies, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hk
  have short : f.selector < 2 ^ 32 := of_decide_eq_true (hk.2 _ hk.1).1
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hi).1).2 _ hk.1)
  obtain ⟨fn, hfn, pair⟩ := List.mem_map.mp mem
  simp only [Witness.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨arity, returns⟩, argsOk⟩, badOk⟩, test⟩ := ok
  split at test <;> try contradiction
  rename_i args ret dec decBad
  simp only [Bool.and_eq_true, allTrue_iff, Bool.not_eq_true', ← Bool.not_eq_true] at test
  let call : Call := ⟨Abi.calldata f.selector w.args, 0, w.before⟩
  let pre : State := ⟨slotValue w.before, Ghost.zero, 0⟩
  have valid : Certificate.valid c call := by
    refine ⟨w.before, 0, by simp [Covers], by decide, fn, hfn, w.args, ?_, argsOk, ?_⟩
    · exact arity.trans (congrArg Prod.snd pair).symm
    · exact congrArg (fun sel : Nat => Call.mk (Abi.calldata sel w.args) 0 w.before)
        (congrArg Prod.fst pair).symm
  obtain ⟨_, success, reached⟩ := live short arity argsOk
  have source := (edge callerAddress (by decide) (by decide) call valid _).mpr success
  refine ⟨call, args, pre, valid, ⟨⟨?_, Shapes.selectorOf_calldata short _ _ _, ?_⟩, rfl, ?_,
    test.1.1.1, test.1.1.2⟩, ⟨_, source, reached⟩, test.1.2,
    w.bad, ret, w.after, returns, badOk, decBad, test.2⟩
  · have size := congrArg List.length (Dirty.bytes_calldata f.selector w.args)
    simp only [List.length_map, Array.length_toList, List.length_append,
      EthLib.Base.natToBytes_length] at size
    simpa only [call, ByteArray.size, size] using Nat.le_add_right 4 (Dirty.argBytes w.args).length
  · simpa only [call, words_calldata _ argsOk] using dec
  · exact show (0 : Int) ≤ 1 by decide

def rejectsValue (s : Subject) (f : FnSpec) : Bool :=
  ((Row.mir s.w.path.first).tree (query s f true)).any (·.revertsEmpty)

def inspect (s : Subject) (f : FnSpec) : Option Tree := do
  let t ← Row.tree (query s f false) (.mir s.w.path.first)
  guard (rejectsValue s f)
  return onCaller t

theorem summary (s : Subject) (f : FnSpec) (t : Tree) (read : inspect s f = some t) :
    Summary s f t ∧ rejectsValue s f = true := by
  simp only [inspect, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure, Option.some.injEq] at read
  obtain ⟨t0, ht, _, ok, rfl⟩ := read
  have hr : rejectsValue s f = true := by split at ok <;> first | assumption | contradiction
  refine ⟨?_, hr⟩
  intro a ha sel xs σ len hw
  have fact := callFactsFrom f.selector sel xs hw σ a
  rw [len] at fact
  rw [eval_onCaller fact.ok ha]
  exact Row.sound (q := query s f false) fact ((fromOk ha).envAsk ha xs (slotValue σ)) ht

/-- A policy on the zero-value path need not name a closed-form result.
It suffices to find a matching observable satisfying the postcondition. -/
def ZeroPost (s : Subject) (b : Bundle) (f : FnSpec) : Prop :=
  ∀ a, a < 2 ^ 160 → a ≠ selfAddress → f.selector < 2 ^ 32 →
    ∀ (xs : List Nat) (σ : List (Nat × Nat)) (args : List Int) (pre : State),
    xs.length = f.params.length → (∀ x ∈ xs, x < 2 ^ 256) →
    decodeWords f.params xs = some args → pre.storage = slotValue σ → pre.time ≤ (ctxAt a 0).timestamp →
    b.satAll f.requires (mkEnv (ctxAt a 0) args [] pre pre) →
    b.satAll b.spec.invariants (mkEnv (ctxAt a 0) args [] pre pre) →
    ∃ o, rowResult (.mir s.w.path.first) a ⟨Abi.calldata f.selector xs, 0, σ⟩ o ∧
      Post b f (ctxAt a 0) pre pre.ghost o args

theorem entryBy (s : Subject) (b : Bundle) (f : FnSpec) (w : Witness)
    (key : identifies s f = true) (exampleOk : w.check b f = true)
    (live : SuccessAt s f w) (hr : rejectsValue s f = true)
    (post : ZeroPost s b f) (paid : ValueRefuses b f) : Entry s b f := by
  rintro c decl ⟨d, hd, hi, _, edges, _⟩
  cases hd.symm.trans decl
  have first := edges (.mir s.w.path.first) List.mem_cons_self
  refine ⟨active live first hi key exampleOk, ?_⟩
  rintro a ha hn call valid args pre hp
  have corr := first a ha hn call valid
  obtain ⟨σ, v, _, hv, fn, hfn, xs, len, wordsOk, rfl⟩ := valid
  obtain ⟨k, mem, rfl⟩ := Subject.covered hi hfn
  simp only [identifies, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at key
  have hsel := (key.2 k mem).1
  have hEq : k.1 = f.selector := (Shapes.selectorOf_calldata hsel xs v σ).symm.trans hp.1.2.1
  have hlen : xs.length = f.params.length := by
    have h := (key.2 k mem).2
    simp [hEq] at h
    simpa [Subject.keyFn, h] using len
  rw [show (Subject.keyFn k).sel = f.selector from hEq] at hp corr ⊢
  have he := (fromOk ha).envAsk ha xs (slotValue σ)
  have sel : f.selector < 2 ^ 32 := hEq ▸ hsel
  by_cases hv0 : v = 0
  · subst v
    obtain ⟨⟨_, _, hd⟩, hs, htime, hreq, hinv⟩ := hp
    rw [words_calldata _ wordsOk] at hd
    obtain ⟨_, hit, res⟩ := post a ha hn sel xs σ args pre hlen wordsOk hd hs htime hreq hinv
    exact ⟨_, (corr _).mpr hit, res⟩
  · unfold rejectsValue at hr
    cases htv : Row.tree (query s f true) (.mir s.w.path.first) with
    | none => simp [htv] at hr
    | some tv =>
      simp only [htv, Option.any_some] at hr
      have fact := callFactsFromValue f.selector sel xs wordsOk σ a hv0 hv
      rw [hlen] at fact
      have hit := Row.sound (q := query s f true) fact he htv
      rw [Tree.eval_revertsEmpty _ _ hr] at hit
      refine ⟨_, (corr _).mpr hit, ?_⟩
      exact ⟨(fun h => by cases h), fun hne hsat => absurd hsat (paid a v args pre hv0 hv hne)⟩

theorem entryOf (s : Subject) (b : Bundle) (f : FnSpec) (w : Witness) (t : Tree)
    (key : identifies s f = true) (exampleOk : w.check b f = true) (reached : w.succeeds t = true)
    (runs : Summary s f t) (hr : rejectsValue s f = true)
    (post : TreeMeetsFrom b f f.params.length t) (paid : ValueRefuses b f) : Entry s b f := by
  refine entryBy s b f w key exampleOk ?_ hr ?_ paid
  · exact fun short arity good =>
      ⟨_, runs callerAddress (by decide) short w.args w.before arity good, reached⟩
  · intro a ha hn sel xs σ args pre hlen wordsOk hd hs htime hreq hinv
    exact ⟨_, runs a ha sel xs σ hlen wordsOk, post a ha hn xs (slotValue σ) args pre hlen wordsOk
      (fun i => SolidCore.Refinement.Evm.Wide.slotValue_lt σ i) hd hs htime hreq hinv⟩

theorem entry (s : Subject) (b : Bundle) (f : FnSpec) (w : Witness) (t : Tree)
    (key : identifies s f = true) (exampleOk : w.check b f = true) (reached : w.succeeds t = true)
    (read : inspect s f = some t)
    (post : TreeMeetsFrom b f f.params.length t) (paid : ValueRefuses b f) : Entry s b f := by
  obtain ⟨runs, hr⟩ := summary s f t read
  exact entryOf s b f w t key exampleOk reached runs hr post paid

/-- info: 'Certify.Translation.Policy.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms active
/-- info: 'Certify.Translation.Policy.entryBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryBy
/-- info: 'Certify.Translation.Policy.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry

/-- info: 'Certify.Translation.Policy.entryOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryOf
/-- info: 'Certify.Translation.Policy.summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summary

end Certify.Translation.Policy
