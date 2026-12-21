import Certify.Translation.Passes
import Certify.Translation.Parts
import Verify.LoopSource.Equiv.GenObl

/-!
# Checking programs with data-dependent control flow

Acyclic symbolic execution and paired cut-point simulations justify the same
adjacent edges. This file connects those simulation proofs, the independent
source interpreter, the loop sequents and the byte walk. The block fuel used
for a non-paying function's value-rejection path is *not* a bound on the loop.

The invariant and measure are data inferred outside the kernel. A proof must
establish their obligations on every valuation, including arbitrary storage.
No caller, selector, argument, precondition or failing path is dropped.
-/

namespace Certify.Translation
open SolarTV SolarTV.Machine SolidCore.Solidity SolidCore.Refinement
open SolidCore.Refinement.Universal SolidCore.Refinement.Generic
open Verify.LoopSource.Equiv

/-- Relate exactly the programs in the subject. The source scope need not
appear in the intermediate proof: cut points prove more, for every call. -/
def EveryEdge (r : Row) (rs : List Row) : Prop :=
  ∀ c, Chain c (rowResult r) rs

def layer : Row → Layer
  | .mir _ => MIR.Lowered.moduleLayer
  | .evm _ => EVM.Program.layer

def program : (r : Row) → (layer r).Prog
  | .mir m => m
  | .evm p => p

theorem layer_runs (r : Row) (o : Oracle) (call : Call) :
    ((layer r).sem o).run (program r) call = r.run o call := by cases r <;> rfl

theorem lastRow (r : Row) : EveryEdge r [] := fun _ => trivial

theorem consEdge (r t : Row) (rs : List Row)
    (ab : ∀ o, Certified (layer r) (layer t) o (program r) (program t) (fun _ => True))
    (ba : ∀ o, Certified (layer t) (layer r) o (program t) (program r) (fun _ => True))
    (rest : EveryEdge t rs) : EveryEdge r (t :: rs) := by
  intro c
  refine ⟨?_, rest c⟩
  intro a _ _ call _ obs
  change r.run _ call = some obs ↔ t.run _ call = some obs
  rw [← layer_runs, ← layer_runs]
  exact ⟨stage_of_certified (ab _) call trivial obs, stage_of_certified (ba _) call trivial obs⟩

namespace Subject

/-- One selector, including rejection of nonzero value and malformed argument
words. The dispatcher is that of the independent source unit. -/
def Entry (s : Subject) (k : Key) : Prop :=
  ∀ c, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c →
    ∀ a, a < 2 ^ 160 → ∀ call, Shapes.genericValid [keyFn k] [] call →
      ∀ d, Initial d call.storage →
        ∃ obs, dispatch a s.w.fuel c d call = some obs ∧
        (mirSem (oracleFrom a)).run s.w.path.first call = some obs

theorem directEntry (s : Subject) (k : Key) (ok : s.lowering k = true) : s.Entry k := by
  intro c he a ha call valid d init
  simp only [lowering, he, Bool.and_eq_true] at ok
  refine dispatch_agree (blocks := s.w.blocks) ha (fromOk ha) ?_ ?_ valid init
  · simp [ok.1]
  · simp [checkValue, ok.2]

/-- Validate the point where the invariant proof meets the source. In particular
the loop inference cannot provide its own, weaker, source tree. -/
def describes (s : Subject) (k : Key) (T : Tree) : Bool :=
  match TypeCheck.CheckedInput.contract s.unit s.contract with
  | .ok c =>
    match c.core.findFunctionBySelector? k.1 with
    | some fn =>
      decide (k.1 < 2 ^ 32) && decide (fn.params.length = k.2) &&
      checkValueFn s.w.blocks c.core s.w.path.first .allSym (keyFn k) &&
      match eraseEntry (envOf c.core) s.w.fuel fn with
      | some src => (GenObl.loopTree src).beq T
      | none => false
    | none => false
  | .error _ => false

/-- What an invariant proof must establish about the source. The tree can
come from direct erasure or from a proposed loop exit, but the relation to
the actual source function, caller and ABI is the same. -/
def SourceAt (s : Subject) (k : Key) (T : Tree) : Prop :=
  ∀ c, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c →
    ∃ fn src, c.core.findFunctionBySelector? k.1 = some fn ∧
      k.1 < 2 ^ 32 ∧ fn.params.length = k.2 ∧
      checkValueFn s.w.blocks c.core s.w.path.first .allSym (keyFn k) = true ∧
      Erased s.w.fuel c fn src ∧ GenObl.loopTree src = T

/-- One interface for a direct or relational source proof: prove zero-value
calls, then use the independent ABI and the MIR's checked refusal path for
all other values. -/
theorem allValues {s : Subject} {k : Key} {c : TypeCheck.CheckedContract}
    {fn : SolidCore.Solidity.Source.FunctionDef} {ws : List Nat}
    (hf : c.core.findFunctionBySelector? k.1 = some fn) (hs : k.1 < 2 ^ 32)
    (hn : fn.params.length = k.2) (hw : widthsOfT fn.params fn.paramAbiCleanups = some ws)
    (paid : checkValueFn s.w.blocks c.core s.w.path.first .allSym (keyFn k) = true)
    (a : Nat) (ha : a < 2 ^ 160) (initial : SolidCore.Solidity.Source.State)
    (unpaid : ∀ σ, Initial initial σ → ∀ args : List Nat, args.length = k.2 →
      (∀ x ∈ args, x < 2 ^ 256) →
      let call := Call.mk (Abi.calldata k.1 args) 0 σ
      ∃ obs, dispatch a s.w.fuel c initial call = some obs ∧
        (mirSem (oracleFrom a)).run s.w.path.first call = some obs)
    (call : Call) (valid : Shapes.genericValid [keyFn k] [] call) (hi : Initial initial call.storage) :
    ∃ obs, dispatch a s.w.fuel c initial call = some obs ∧
      (mirSem (oracleFrom a)).run s.w.path.first call = some obs := by
  obtain ⟨σ, v, _, hv, f, hf0, args, har, hargs, rfl⟩ := valid
  obtain rfl := List.mem_singleton.mp hf0
  have len : args.length = k.2 := by simpa [keyFn] using har
  have n := len.trans hn.symm
  by_cases zero : v = 0
  · subst v
    exact unpaid σ hi args len hargs
  · have chk : checkValue s.w.blocks c.core s.w.path.first [keyFn k] .allSym = true := by
      simp [checkValue, paid]
    obtain ⟨hp, t, hit, hr⟩ := checkValue_mem chk List.mem_cons_self hf
    refine ⟨_, dispatch_paid_of_widths (a := a) (σ := σ) (s := initial) hs hf hw hp args n hargs zero hv, ?_⟩
    rw [← har] at hit
    have hcf := callFactsFromValue k.1 hs args hargs σ a zero hv
    have runs := symTreeValue_sound hcf (oracleFrom a) s.w.path.first
      ((fromOk ha).envAsk ha args (slotValue σ)) hit
    rw [Tree.eval_revertsEmpty _ _ hr] at runs
    exact runs

theorem cutEntryOf (s : Subject) (k : Key) (C : Cut) (T : Tree)
    {le li : List (Facts × Out)} {I : List Inv.F} {μ : WExpr}
    (source : s.SourceAt k T)
    (leaves : C.check .off s.w.path.first k.1 k.2 = some (le, li))
    (invariant : Obl (fun _ => Inv.recOf I μ) id (fun _ => True) (fun _ => True)
      k.2 C.cases T le li) : s.Entry k := by
  intro c decl a ha call valid initial hi
  obtain ⟨fn, src, hf, hs, hn, paid, he, heq⟩ := source c decl
  obtain ⟨ws, hw⟩ : ∃ ws, widthsOfT fn.params fn.paramAbiCleanups = some ws := by
    obtain ⟨ws, _, _, hw, _⟩ := he
    exact ⟨ws, hw⟩
  refine allValues hf hs hn hw paid a ha initial ?_ call valid hi
  intro σ init args len hargs
  refine ⟨_, dispatch_zero ha init hs hf he args (len.trans hn.symm) hargs, ?_⟩
  have hcf := (callFactsFrom k.1 hs args hargs σ a).at
  rw [len] at hcf
  have runs := loop_mir_runs leaves invariant hcf len trivial (oracleFrom a) (EnvAsk.off _ _)
  rw [← heq, GenObl.eval_loopTree] at runs
  exact runs

theorem cutEntry (s : Subject) (k : Key) (C : Cut) (T : Tree)
    {le li : List (Facts × Out)} {I : List Inv.F} {μ : WExpr}
    (ok : s.describes k T = true)
    (leaves : C.check .off s.w.path.first k.1 k.2 = some (le, li))
    (invariant : Obl (fun _ => Inv.recOf I μ) id (fun _ => True) (fun _ => True)
      k.2 C.cases T le li) : s.Entry k := by
  refine cutEntryOf s k C T ?_ leaves invariant
  intro c decl
  unfold describes at ok
  rw [decl] at ok
  cases hf : c.core.findFunctionBySelector? k.1 with
  | none => simp [hf] at ok
  | some fn =>
    cases ht : eraseEntry (envOf c.core) s.w.fuel fn with
    | none => simp [hf, ht] at ok
    | some src =>
      simp only [hf, ht, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hs, hn⟩, paid⟩, same⟩ := ok
      have he := erased_of ht
      have heq := Tree.eq_of_beq same
      exact ⟨fn, src, rfl, hs, hn, paid, he, heq⟩

def ready (s : Subject) : Bool :=
  match TypeCheck.CheckedInput.contract s.unit s.contract with
  | .ok c => matchesInterface s.abi c && s.assembly && s.bound.isNone && s.w.activation.isNone
  | .error _ => false

theorem finish (s : Subject) (head : s.ready = true)
    (entries : ∀ k ∈ s.abi, s.Entry k)
    (passes : EveryEdge (.mir s.w.path.first) s.w.path.tail) : s.RuntimeCorrect := by
  unfold ready at head
  cases hc : TypeCheck.CheckedInput.contract s.unit s.contract with
  | error => simp [hc] at head
  | ok c =>
    simp only [hc, assembly, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at head
    obtain ⟨⟨⟨interface, clean, asm⟩, noBound⟩, _⟩ := head
    have frame : OnCalls c fun a call => ∀ d, Initial d call.storage →
        ∃ out, dispatch a s.w.fuel c d call = some out ∧
          (mirSem (oracleFrom a)).run s.w.path.first call = some out := by
      intro a ha _ call hx d hi
      obtain ⟨σ, v, cov, hv, f, hf, args, ha', ws, rfl⟩ := hx
      obtain ⟨k, hk, rfl⟩ := covered interface hf
      exact entries k hk c hc a ha _
        ⟨σ, v, cov, hv, _, List.mem_singleton_self _, args, ha', ws, rfl⟩ d hi
    have same : OnCalls c fun a call => ∃ out, SourceResult c a call out ∧
        (mirSem (oracleFrom a)).run s.w.path.first call = some out := by
      intro a ha hn call hv
      let d := { Source.State.empty with
        storage := call.storage.foldl
          (fun acc (kv : Nat × Nat) => Source.StorageMap.insertLoop acc kv.1 kv.2) Source.State.empty.storage }
      obtain ⟨out, src, mir⟩ := frame a ha hn call hv d ⟨Loop.getD_storage_empty _, rfl⟩
      exact ⟨out, ⟨s.w.fuel, src⟩, mir⟩
    have prep : Edge c (SourceResult c) (rowResult (.mir s.w.path.first)) := by
      intro a ha hn call valid out
      obtain ⟨obs, src, mir⟩ := same a ha hn call valid
      constructor
      · exact fun h => mir.trans (congrArg some (src.unique h))
      · exact fun h => Option.some.inj (mir.symm.trans h) ▸ src
    have valid : s.ByPasses c := ⟨hc, interface, ⟨prep, passes c⟩, clean, asm⟩
    refine valid.runtime ⟨valid.correct, ?_, fun g hg => by simp [noBound] at hg⟩ ?_
    · intro d hd a ha hn call hv
      cases hc.symm.trans hd
      obtain ⟨out, src, _⟩ := same a ha hn call hv
      exact ⟨out, src⟩
    · intro c' hd a ha hn call hv d hi
      cases hc.symm.trans hd
      obtain ⟨out, src, mir⟩ := same a ha hn call hv
      obtain ⟨_, hit, mir'⟩ := frame a ha hn call hv d hi
      exact ⟨out, hit.trans (mir'.symm.trans mir), src⟩

/-- Build the coverage proof by induction on the literal interface, not
by trusting the set of functions the inference happened to find. -/
theorem nilEntries (s : Subject) : ∀ k ∈ ([] : List Key), s.Entry k := by simp

theorem consEntry (s : Subject) (k : Key) (ks : List Key)
    (h : s.Entry k) (rest : ∀ key ∈ ks, s.Entry key) : ∀ key ∈ k :: ks, s.Entry key := by
  intro key hk
  rcases List.mem_cons.mp hk with rfl | mem
  · exact h
  · exact rest _ mem


/-- info: 'Certify.Translation.Subject.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finish

/-- info: 'Certify.Translation.Subject.cutEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutEntry

/-- info: 'Certify.Translation.consEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consEdge

end Subject
end Certify.Translation
