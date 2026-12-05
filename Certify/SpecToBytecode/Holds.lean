import Verify.ShapeSpecExport
import Verify.Spec.GhostStep
import Verify.Spec.Tree
import Verify.Generic.UnrollSpec

/-! # The exported spec of every function, from one table and one verification condition each

What tools/certify/spec_connect.py writes per function (`F_tree`, `F_erase_eq`, `F_meets`,
`F_holds_in`, `F_holds`) and shape_gen.py's `holds_of_getElem` case split over the functions, proved
once. A contract gives:

* `entries`: one `FnTree` per function spec of the export, in the export's order: the function's
  ABI entry and its erased tree (data, as spec_connect.py prints it);
* `tableOk er core fuel fns specs entries = true`: one kernel evaluation of the whole table, on the
  Lowering module's literal core (`coreLit`, which `shape_eq` proves is `c.core`): each entry's
  selector is its spec's, below `2 ^ 32` and of the stage's functions with that many parameters
  (`Shapes.selOk`), the spec's succeeds-if conditions are empty or start with the value guard, and
  SolidCore dispatches the selector to a function of that many parameters whose erasure is exactly
  the entry's tree;
* `VCs b specs entries`: one `TreeMeetsFixed` (or `TreeMeets`) per function: the only obligation
  that is not a kernel evaluation of data.

`holds` then gives `SolidCore.Spec.Holds` of SolidCore's contract on the stage's valid calls at
every value (`Shapes.genericValid`), in the interface's frame (`Shapes.ctxOfCall`) with any ghost
step that is the identity on the functions marked `fixed`. -/

namespace Certify.SpecToBytecode

open SolarTV SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Refinement.Generic
open SolidCore.Solidity
open SolidCore.Spec (Bundle FnSpec Ctx GhostStep HoldsFn Holds TreeMeets TreeMeetsFixed Term)

/-! ## The frame and the value guard -/

/-- The call context `Shapes.ctxOfCall` gives every call without a value: spec_connect's `ctx`. -/
def ctx0 : Ctx := { sender := 0x2000, value := 0, timestamp := 1, self := 0x1000 }

theorem ctxOfCall_zero (call : Call) (h : call.callvalue = 0) : Shapes.ctxOfCall call = ctx0 := by
  simp [Shapes.ctxOfCall, ctx0, h]

/-- Whether a term is `msg.value == 0`, as solar-verify exports it. -/
def isValueZero : Term → Bool
  | .bin op (.env v) (.lit k) => op == .eq && v == .value && k == 0
  | _ => false

theorem eq_of_isValueZero {t : Term} (h : isValueZero t = true) : t = Shapes.valueZero := by
  unfold isValueZero at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  · cases h

/-- Whether a succeeds-if condition is the value guard, alone or as `msg.value == 0 && e`. -/
def isValueGuard (t : Term) : Bool :=
  isValueZero t || match t with
    | .bin .and a _ => isValueZero a
    | _ => false

/-- The guard `holdsFn_genericValid` asks of a function spec, as one evaluation. -/
def guardOk (fs : FnSpec) : Bool :=
  fs.succeedsIf.isEmpty || fs.succeedsIf.any isValueGuard

theorem guard_of {fs : FnSpec} (h : guardOk fs = true) :
    fs.succeedsIf = [] ∨ Shapes.valueGuarded fs := by
  unfold guardOk at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Or.inl (List.isEmpty_iff.mp h)
  · obtain ⟨t, ht, hg⟩ := List.any_eq_true.mp h
    refine Or.inr ⟨t, ht, ?_⟩
    unfold isValueGuard at hg
    rcases Bool.or_eq_true_iff.mp hg with hg | hg
    · exact Or.inl (eq_of_isValueZero hg)
    · split at hg
      · exact Or.inr ⟨_, by rw [eq_of_isValueZero hg]⟩
      · cases hg

/-! ## The table of erased trees -/

/-- How the generic source stage erases a function: as written (`Generic.check`, `eraseFn`), or
with its counted loops of a closed trip count unrolled (`Generic.checkL`, `eraseFnL`: shape_gen's
`generic.unroll`). -/
inductive Erasure where
  | plain
  | unrolled
  deriving DecidableEq, Repr

/-- The erasure of one function. -/
def Erasure.erase : Erasure → EraseEnv → Nat → Source.FunctionDef → Option Tree
  | .plain => fun E fuel f => eraseFn E fuel f
  | .unrolled => fun E fuel f => eraseFnL E fuel f

/-- The generic source check that goes with it, as the Lowering module's `check_stage0` states it. -/
def Erasure.check : Erasure → Nat → Nat → Source.Contract → SolarTV.MIR.Lowered.Module → List Fn →
    Generic.EnvFlags → Bool
  | .plain => fun fuel mirFuel core m fns env => Generic.check fuel mirFuel core m fns env
  | .unrolled => fun fuel mirFuel core m fns env => Generic.checkL fuel mirFuel core m fns env

/-- One function of the exported spec: its ABI entry, its erased tree, and whether its verification
condition is `TreeMeetsFixed` (the ghost step leaves its calls' ghost state alone) or `TreeMeets`. -/
structure FnTree where
  fn : Fn
  tree : Tree
  fixed : Bool := true

/-- SolidCore dispatches the entry's selector to a function with as many parameters, whose erasure
by the generic source stage is the entry's tree. -/
def eraseOk (er : Erasure) (core : Source.Contract) (fuel : Nat) (e : FnTree) : Bool :=
  match core.findFunctionBySelector? e.fn.sel with
  | some f => decide (f.params.length = e.fn.params.length) && decide (er.erase (envOf core) fuel f = some e.tree)
  | none => false

theorem eraseOk_spec {er : Erasure} {core : Source.Contract} {fuel : Nat} {e : FnTree}
    (h : eraseOk er core fuel e = true) :
    ∃ f, core.findFunctionBySelector? e.fn.sel = some f ∧ f.params.length = e.fn.params.length ∧
      er.erase (envOf core) fuel f = some e.tree := by
  unfold eraseOk at h
  split at h
  · rename_i f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨f, hf, h.1, h.2⟩
  · cases h

/-- Everything the kernel checks of one function spec and its entry. -/
def entryOk (er : Erasure) (core : Source.Contract) (fuel : Nat) (fns : List Fn) (fs : FnSpec)
    (e : FnTree) : Bool :=
  (decide (e.fn.sel < 2 ^ 32) && decide (e.fn.sel = fs.selector)) &&
    (Shapes.selOk fns e.fn.sel e.fn.params.length && guardOk fs) && eraseOk er core fuel e

/-- **The erasure table**: one entry per function spec, in order, each `entryOk`. One kernel
evaluation for the whole contract. -/
def tableOk (er : Erasure) (core : Source.Contract) (fuel : Nat) (fns : List Fn) :
    List FnSpec → List FnTree → Bool
  | [], [] => true
  | fs :: fss, e :: es => entryOk er core fuel fns fs e && tableOk er core fuel fns fss es
  | _, _ => false

/-! ## The verification conditions -/

/-- **A function's verification condition**: its spec of its erased tree, in the frame `ctx0`. -/
def VC (b : Bundle) (fs : FnSpec) (e : FnTree) : Prop :=
  match e.fixed with
  | true => TreeMeetsFixed b fs ctx0 e.fn.params.length e.tree
  | false => TreeMeets b fs ctx0 e.fn.params.length e.tree

/-- One verification condition per function spec, in order. A contract proves it as the tuple
`⟨f₀_meets, f₁_meets, …, trivial⟩`. -/
def VCs (b : Bundle) : List FnSpec → List FnTree → Prop
  | [], [] => True
  | fs :: fss, e :: es => VC b fs e ∧ VCs b fss es
  | _, _ => False

/-! ## From the table to `Holds` -/

theorem and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

/-- **One function spec on the stage's valid calls**, from its entry's kernel check and its
verification condition: spec_connect's `F_holds` and shape_gen's case of it, once. -/
theorem holdsFn_of_entry {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {m : SolarTV.MIR.Lowered.Module}
    {fns : List Fn} {env : Generic.EnvFlags} {er : Erasure}
    (hchk : er.check fuel mirFuel c.core m fns env = true)
    (hval : Generic.checkValue mirFuel c.core m fns env = true)
    {b : Bundle} {step : GhostStep} {fs : FnSpec} {e : FnTree}
    (hok : entryOk er c.core fuel fns fs e = true) (hvc : VC b fs e)
    (hstep : e.fixed = true → ∀ call g, step call g = g) :
    HoldsFn (solidCore fuel) c (Shapes.genericValid fns s) b Shapes.ctxOfCall step fs := by
  obtain ⟨h1, her⟩ := and_split hok
  obtain ⟨h12, h34⟩ := and_split h1
  obtain ⟨hsel, hfn⟩ := and_split h12
  obtain ⟨hselok, hg⟩ := and_split h34
  have hsel := of_decide_eq_true hsel
  have hfn := of_decide_eq_true hfn
  obtain ⟨f, hf, hlen, hT⟩ := eraseOk_spec her
  rcases Bool.eq_false_or_eq_true e.fixed with hfx | hfx
  · have hm : TreeMeetsFixed b fs ctx0 e.fn.params.length e.tree := by
      unfold VC at hvc
      rw [hfx] at hvc
      exact hvc
    cases er with
    | plain =>
      exact Shapes.holdsFn_genericValid hd hchk hval (fun _ => rfl) (guard_of hg) hfn hselok
        (SolidCore.Spec.holdsFn_of_tree_fixed hd hsel hf hlen hT ctxOfCall_zero
          (fun call _ g => hstep hfx call g) hm)
    | unrolled =>
      exact Shapes.holdsFn_genericValidL hd hchk hval (fun _ => rfl) (guard_of hg) hfn hselok
        (SolidCore.Spec.holdsFn_of_tree_fixedL hd hsel hf hlen hT ctxOfCall_zero
          (fun call _ g => hstep hfx call g) hm)
  · have hm : TreeMeets b fs ctx0 e.fn.params.length e.tree := by
      unfold VC at hvc
      rw [hfx] at hvc
      exact hvc
    cases er with
    | plain =>
      exact Shapes.holdsFn_genericValid hd hchk hval (fun _ => rfl) (guard_of hg) hfn hselok
        (SolidCore.Spec.holdsFn_of_tree hd hsel hf hlen hT ctxOfCall_zero hm)
    | unrolled =>
      exact Shapes.holdsFn_genericValidL hd hchk hval (fun _ => rfl) (guard_of hg) hfn hselok
        (SolidCore.Spec.holdsFn_of_treeL hd hsel hf hlen hT ctxOfCall_zero hm)

theorem holds_of_table {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {m : SolarTV.MIR.Lowered.Module}
    {fns : List Fn} {env : Generic.EnvFlags} {er : Erasure}
    (hchk : er.check fuel mirFuel c.core m fns env = true)
    (hval : Generic.checkValue mirFuel c.core m fns env = true)
    {b : Bundle} {step : GhostStep} :
    ∀ (fss : List FnSpec) (es : List FnTree), tableOk er c.core fuel fns fss es = true → VCs b fss es →
      (∀ e ∈ es, e.fixed = true → ∀ call g, step call g = g) →
      ∀ fs ∈ fss, HoldsFn (solidCore fuel) c (Shapes.genericValid fns s) b Shapes.ctxOfCall step fs
  | [], [], _, _, _, _, h => absurd h List.not_mem_nil
  | fs0 :: fss, e :: es, hok, hvc, hstep, fs, hfs => by
    obtain ⟨hok1, hok2⟩ := and_split hok
    rcases List.mem_cons.mp hfs with rfl | hfs
    · exact holdsFn_of_entry hd hchk hval hok1 hvc.1 (hstep e List.mem_cons_self)
    · exact holds_of_table hd hchk hval fss es hok2 hvc.2
        (fun e' he' => hstep e' (List.mem_cons_of_mem _ he')) fs hfs
  | [], _ :: _, hok, _, _, _, _ => by simp [tableOk] at hok
  | _ :: _, [], hok, _, _, _, _ => by simp [tableOk] at hok

/-- **The exported spec holds of SolidCore's contract** on the stage's valid calls at every value,
from the erasure table on the literal core and one verification condition per function. -/
theorem holds {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {core : Source.Contract}
    (hk : c.core = core) {d : Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    {m : SolarTV.MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} {er : Erasure}
    (hchk : er.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {b : Bundle} {step : GhostStep} {entries : List FnTree}
    (htab : tableOk er core fuel fns b.spec.specs entries = true) (hvc : VCs b b.spec.specs entries)
    (hstep : ∀ e ∈ entries, e.fixed = true → ∀ call g, step call g = g) :
    Holds (solidCore fuel) c (Shapes.genericValid fns s) b Shapes.ctxOfCall step := by
  subst hk
  exact holds_of_table hd hchk hval _ _ htab hvc hstep

/-- The export's ghost step is the identity when no function spec assigns ghost state: the
`hstep` of every `fixed` entry, from one kernel evaluation of the export. -/
theorem exportStep_id {b : Bundle} (h : (b.spec.specs.all fun fs => fs.ghostSets.isEmpty) = true) :
    ∀ call g, Shapes.exportStep b call g = g :=
  fun call g => SolidCore.Spec.Bundle.ghostStep_eq_of b Shapes.ctxOfCall h call g

/-- info: 'Certify.SpecToBytecode.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holds

end Certify.SpecToBytecode
