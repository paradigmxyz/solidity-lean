import Certify.SpecConnect.Search
import Certify.Translation.Counterexample
import Certify.Translation.SpecVC

/-!
# Refuting an actual clause

Execute the concrete call, not a symbolic predicate approximating the
call. On success a bad return encoding, ensures violation or failure to
reestablish an invariant refutes the property. A revert can only refute a
stated, triggered success condition. Out of gas is never evidence here.
-/

namespace Certify.Translation.Counterexample
open SolarTV SolidCore.Spec SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Solidity.TypeCheck SolidCore.Verify.AnyCaller

noncomputable def fails (b : Bundle) (f : FnSpec) (ctx : Ctx) (pre : State)
    (args : List Int) (o : Observable) : Bool :=
  if o.success then
    match decodeWords f.rets (words o.output) with
    | none => true
    | some rets =>
      let post : State := ⟨o.storage, pre.ghost, ctx.timestamp⟩
      !(Policy.allTrue b f.ensures (mkEnv ctx args rets pre post) &&
        Policy.allTrue b b.spec.invariants (mkEnv ctx args rets post post))
  else
    !f.succeedsIf.isEmpty && Policy.allTrue b f.succeedsIf (mkEnv ctx args [] pre pre)

theorem fails_iff {b : Bundle} {f : FnSpec} {ctx : Ctx} {pre : State} {args : List Int}
    {o : Observable} :
    fails b f ctx pre args o = true ↔ ¬Post b f ctx pre pre.ghost o args := by
  cases ok : o.success with
  | false =>
    simp [fails, Post, ok, Policy.allTrue_iff]
  | true =>
    cases dec : decodeWords f.rets (words o.output) <;>
      simp [fails, Post, ok, dec, Policy.allTrue_iff, ← Bool.not_eq_true]; tauto

noncomputable def check (s : Subject) (b : Bundle) (v : Counterexample) : Bool :=
  Policy.supported b && v.input.check s v.result &&
  match b.spec.specs[v.index]?, v.input.run s v.result.blocks with
  | some f, some o =>
    v.input.selector == f.selector &&
    match decodeWords f.params v.input.args with
    | none => false
    | some args =>
      let env := mkEnv v.ctx args [] v.pre v.pre
      Policy.allTrue b f.requires env && Policy.allTrue b b.spec.invariants env &&
        fails b f v.ctx v.pre args o
  | _, _ => false

theorem sound (s : Subject) (x : Option CreationInput) (b : Bundle) (v : Counterexample)
    (claim : s.Claim x) (ok : check s b v = true) : Statement s x b none v := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨supported, checked⟩, bad⟩ := ok
  have violation : v.Violates s b := by
    obtain ⟨c, hc, _⟩ := claim.1.1.1
    obtain ⟨o, seen⟩ := Invocation.sound claim.1 hc checked
    obtain ⟨ran, _⟩ := seen.2.2.2.1
    rw [ran] at bad
    cases entry : b.spec.specs[v.index]? with
    | none => simp [entry] at bad
    | some f =>
      simp only [entry, Bool.and_eq_true, beq_iff_eq] at bad
      obtain ⟨sel, body⟩ := bad
      split at body <;> try contradiction
      rename_i args dec
      simp only [Bool.and_eq_true, Policy.allTrue_iff, fails_iff] at body
      have allowed := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
      have allowed := (Bool.and_eq_true_iff.mp allowed.1).1
      simp only [Invocation.admissible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at allowed
      have short := allowed.1.1.1.2
      have clean := allowed.1.2
      refine ⟨c, f, args, o, hc, entry, seen,
        ⟨⟨?_, ?_, ?_⟩, rfl, ?_, body.1.1, body.1.2⟩, body.2⟩
      · have size := congrArg List.length (Dirty.bytes_calldata v.input.selector v.input.args)
        simp only [List.length_map, Array.length_toList, List.length_append,
          EthLib.Base.natToBytes_length] at size
        simpa only [Invocation.call, ByteArray.size, size] using
          Nat.le_add_right 4 (Dirty.argBytes v.input.args).length
      · exact (Shapes.selectorOf_calldata short _ _ _).trans sel
      · simpa only [Invocation.call, words_calldata _ clean] using dec
      · exact show (0 : Int) ≤ 1 by decide
  exact ⟨claim, supported, by simp, violation, refutes violation⟩

theorem withText (s : Subject) (x : Option CreationInput) (b : Bundle) (v : Counterexample)
    (bs : List Nat) (link : SourceFile.resolve bs = some (SourceFile.expected s b))
    (h : Statement s x b none v) : Statement s x b (some bs) v :=
  ⟨h.1, h.2.1, fun _ e => Option.some.inj e ▸ link, h.2.2.2⟩

/-- The existing proposal evaluator replaces classical conditionals by
decidable comparisons. If it declines an operation use its original
meaning. The equation, not a solver verdict, licenses that replacement. -/
noncomputable def concrete (op : SolidCore.Spec.BinOp) (a b : Int) : Int :=
  (SpecConnectSearch.bop op a b).getD (op.apply a b)

theorem concrete_eq : SolidCore.Spec.BinOp.apply = concrete := by
  funext op a b
  cases op <;> simp [concrete, SpecConnectSearch.bop, SolidCore.Spec.BinOp.apply, ofProp]
  · split <;> rfl
  · by_cases h : a = 0 <;> simp [h]

/-- info: 'Certify.Translation.Counterexample.concrete_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concrete_eq

/-- info: 'Certify.Translation.Counterexample.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sound

/-- info: 'Certify.Translation.Counterexample.withText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withText
end Certify.Translation.Counterexample
