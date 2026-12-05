import Certify.SpecToBytecode
import Certify.SpecConnect.Under
import Verify.Spec.HashScope

/-! # The spec-to-bytecode theorem under each call's footprint premise

`Certify.SpecToBytecode.certified_of_refines` for a spec whose functions read mappings. Such a
function's verification condition is its spec of its erased tree on the calls whose footprint
premise holds (`TreeMeetsFixedOn` of `NestedFootprintSep 0x2000 idx ms ns`, what the spec connection
proves with `tree_meets_footprint2`), so the exported spec holds of SolidCore's contract on the valid
calls meeting the statement's premise `CallFootprintSep 0x2000 tbl` (Certify/SpecConnect/Under.lean),
and the published shape is:

* the translation on every valid call (`Shapes.Compiled` of `genericValid`), as before;
* `Shapes.Certified` on the valid calls meeting the premise, with the exported allowed statuses and
  postcondition.

A contract gives, beside the plain composition's inputs, one `UFnTree` per function spec (its entry,
its tree and its row, none for a function that reads no mapping), the kernel's check of the table
(`tableOk` of the entries without their rows) and of the rows against the statement's table
(`rowsOk`), one condition per function (`VCsU`), and a valid call meeting the premise (`hw`, one
kernel evaluation of keccak256 on its footprint). Only the plain erasure: the unrolled stage has no
connected theorem under the premise. -/

namespace Certify.SpecToBytecode

open SolarTV SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Refinement.Generic SolidCore.Refinement.Solar
open SolidCore.Solidity
open SolidCore.Spec (Bundle FnSpec Ctx GhostStep HoldsFn Holds TreeMeetsFixed TreeMeetsFixedOn
  FootprintRow CallFootprintSep NestedFootprintSep callArgs)

/-- One function of the exported spec under its calls' premise: its ABI entry, its erased tree, and
its footprint row (none for a function that reads no mapping). -/
structure UFnTree where
  fn : Fn
  tree : Tree
  row : Option FootprintRow := none

/-- The entry as the plain table reads it. -/
def UFnTree.toFnTree (e : UFnTree) : FnTree := ⟨e.fn, e.tree, true⟩

/-- **A function's verification condition under its row's premise**: its spec of its erased tree in
the frame `ctx0`, on every evaluation (no row) or on those whose argument words meet the row's
`NestedFootprintSep` from the caller `0x2000`. -/
def VCU (b : Bundle) (fs : FnSpec) (e : UFnTree) : Prop :=
  match e.row with
  | none => TreeMeetsFixed b fs ctx0 e.fn.params.length e.tree
  | some r => TreeMeetsFixedOn (fun ρ => NestedFootprintSep 0x2000 r.2.1 r.2.2.1 r.2.2.2 ρ.args) b fs ctx0
      e.fn.params.length e.tree

/-- One condition per function spec, in order. -/
def VCsU (b : Bundle) : List FnSpec → List UFnTree → Prop
  | [], [] => True
  | fs :: fss, e :: es => VCU b fs e ∧ VCsU b fss es
  | _, _ => False

/-- Each entry's row is the statement's table's row of its selector. -/
def rowsOk (tbl : List FootprintRow) (es : List UFnTree) : Bool :=
  es.all fun e => match e.row with
    | none => true
    | some r => decide (tbl.find? (·.1 == e.fn.sel) = some r)

/-- `holdsFn_genericValid` under a premise `Q` on the calls: the calls without a value from `HoldsFn`
on the stage's calls of the function meeting `Q`; the calls with a value revert. -/
theorem holdsFn_genericValid_under {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract}
    {d : Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    {m : SolarTV.MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags}
    (hchk : Generic.check fuel mirFuel c.core m fns env = true)
    (hval : Generic.checkValue mirFuel c.core m fns env = true)
    {b : Bundle} {step : GhostStep} {fs : FnSpec} {Q : Call → Prop}
    (hguard : fs.succeedsIf = [] ∨ Shapes.valueGuarded fs)
    {fn : Fn} (hfn : fn.sel = fs.selector) (hok : Shapes.selOk fns fn.sel fn.params.length = true)
    (h : HoldsFn (solidCore fuel) c (fun call => SolidCore.Verify.VC.stageScope fn s call ∧ Q call) b
      Shapes.ctxOfCall step fs) :
    HoldsFn (solidCore fuel) c (fun call => Shapes.genericValid fns s call ∧ Q call) b Shapes.ctxOfCall
      step fs := by
  rintro _ ⟨⟨σ, v, hcov, hv, g, hg, args, hlen, hargs, rfl⟩, hq⟩ iargs pre hpre
  by_cases hv0 : v = 0
  · subst hv0
    have hk := List.all_eq_true.mp hok g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hk
    obtain ⟨hlt, hk⟩ := hk
    by_cases he : g.sel = fn.sel
    · have hl := hk.resolve_left (not_not.mpr he)
      exact h _ ⟨Shapes.stageScope_congr he hl s _ ⟨σ, hcov, g, List.mem_singleton_self _, args, hlen,
        hargs, rfl⟩, hq⟩ iargs pre hpre
    · exact absurd hpre (Shapes.not_pre_of_sel hlt (hfn ▸ he) args 0 σ)
  · refine ⟨_, Shapes.run_value hd hchk hval hg args hlen hargs hv0 hv σ, fun hs => absurd hs (by
      simp [rejected]), fun hne hsat => absurd hsat (Shapes.not_sat_of_value (hguard.resolve_left hne) ?_)⟩
    simp only [SolidCore.Spec.mkEnv, Shapes.ctxOfCall]
    exact_mod_cast hv0

/-- **One function spec on the valid calls meeting the statement's premise**, from its entry's
kernel check, its row's agreement with the table and its condition. -/
theorem holdsFn_of_entry_under {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {m : SolarTV.MIR.Lowered.Module}
    {fns : List Fn} {env : Generic.EnvFlags}
    (hchk : Generic.check fuel mirFuel c.core m fns env = true)
    (hval : Generic.checkValue mirFuel c.core m fns env = true)
    {b : Bundle} {step : GhostStep} {fs : FnSpec} {e : UFnTree} {tbl : List FootprintRow}
    (hok : entryOk .plain c.core fuel fns fs e.toFnTree = true) (hvc : VCU b fs e)
    (hrow : ∀ r, e.row = some r → tbl.find? (·.1 == e.fn.sel) = some r)
    (hstep : ∀ call g, step call g = g) :
    HoldsFn (solidCore fuel) c (fun call => Shapes.genericValid fns s call ∧ CallFootprintSep 0x2000 tbl call)
      b Shapes.ctxOfCall step fs := by
  cases hr : e.row with
  | none =>
    have hvc' : VC b fs e.toFnTree := by
      unfold VCU at hvc; rw [hr] at hvc; exact hvc
    have h := holdsFn_of_entry (er := .plain) hd hchk hval hok hvc' (fun _ => hstep)
    exact fun call hc => h call hc.1
  | some r =>
    have hm : TreeMeetsFixedOn (fun ρ => NestedFootprintSep 0x2000 r.2.1 r.2.2.1 r.2.2.2 ρ.args) b fs ctx0
        e.fn.params.length e.tree := by
      unfold VCU at hvc; rw [hr] at hvc; exact hvc
    obtain ⟨h1, her⟩ := and_split hok
    obtain ⟨h12, h34⟩ := and_split h1
    obtain ⟨hsel, hfn⟩ := and_split h12
    obtain ⟨hselok, hg⟩ := and_split h34
    have hsel := of_decide_eq_true hsel
    have hfn := of_decide_eq_true hfn
    obtain ⟨f, hf, hlen, hT⟩ := eraseOk_spec her
    have hU := SolidCore.Spec.holdsFnUnder_of_tree_fixed
      (P := fun args => NestedFootprintSep 0x2000 r.2.1 r.2.2.1 r.2.2.2 args) hd hsel hf hlen hT
      ctxOfCall_zero (fun call _ g => hstep call g) hm
    refine holdsFn_genericValid_under hd hchk hval (guard_of hg) hfn hselok ?_
    rintro call ⟨hsc, hq⟩ iargs pre hpre
    refine hU call hsc ?_ iargs pre hpre
    obtain ⟨σ, -, g, hg', args, hl, hargs, rfl⟩ := hsc
    simp only [List.mem_singleton] at hg'
    subst hg'
    have hfind : tbl.find? (·.1 == SolidCore.Spec.selectorOf
        { calldata := calldata e.fn.sel args, callvalue := 0, storage := σ }) = some r := by
      have hs : SolidCore.Spec.selectorOf { calldata := calldata e.fn.sel args, callvalue := 0, storage := σ } =
          e.fn.sel := Shapes.selectorOf_calldata hsel args 0 σ
      rw [hs]; exact hrow r hr
    exact (SolidCore.Spec.callFootprintSep_iff hfind).1 hq

theorem holdsUnder_of_table {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {m : SolarTV.MIR.Lowered.Module}
    {fns : List Fn} {env : Generic.EnvFlags}
    (hchk : Generic.check fuel mirFuel c.core m fns env = true)
    (hval : Generic.checkValue mirFuel c.core m fns env = true)
    {b : Bundle} {step : GhostStep} {tbl : List FootprintRow} (hstep : ∀ call g, step call g = g) :
    ∀ (fss : List FnSpec) (es : List UFnTree), tableOk .plain c.core fuel fns fss (es.map UFnTree.toFnTree) = true →
      rowsOk tbl es = true → VCsU b fss es →
      ∀ fs ∈ fss, HoldsFn (solidCore fuel) c
        (fun call => Shapes.genericValid fns s call ∧ CallFootprintSep 0x2000 tbl call) b Shapes.ctxOfCall step fs
  | [], [], _, _, _, _, h => absurd h List.not_mem_nil
  | fs0 :: fss, e :: es, hok, hrows, hvc, fs, hfs => by
    obtain ⟨hok1, hok2⟩ := and_split hok
    simp only [rowsOk, List.all_cons, Bool.and_eq_true] at hrows
    obtain ⟨hr1, hr2⟩ := hrows
    rcases List.mem_cons.mp hfs with rfl | hfs
    · refine holdsFn_of_entry_under hd hchk hval hok1 hvc.1 (fun r hr => ?_) hstep
      rw [hr] at hr1
      exact of_decide_eq_true hr1
    · exact holdsUnder_of_table hd hchk hval hstep fss es hok2 (by simpa [rowsOk] using hr2) hvc.2 fs hfs
  | [], _ :: _, hok, _, _, _, _ => by simp [tableOk] at hok
  | _ :: _, [], hok, _, _, _, _ => by simp [tableOk] at hok

/-- **The shapes of a contract whose functions read mappings**: the translation on every valid call,
and the exported spec certified on the valid calls meeting each call's footprint premise. -/
theorem certifiedUnder_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (hchk : Generic.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q
      (Shapes.genericValid fns s))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cert : Assemble.Cert} {mx : List Nat}
    (asm : AssembleLoop.checkL q code cert mx = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cert N ≤ G) (hG64 : G < 2 ^ 64)
    {b : Bundle} {step : GhostStep} {entries : List UFnTree} {tbl : List FootprintRow}
    (htab : tableOk .plain core fuel fns b.spec.specs (entries.map UFnTree.toFnTree) = true)
    (hrows : rowsOk tbl entries = true) (hvc : VCsU b b.spec.specs entries)
    (hstep : ∀ call g, step call g = g)
    (hw : ∃ call, Shapes.genericValid fns s call ∧ CallFootprintSep 0x2000 tbl call) :
    ∃ c, contract? = .ok c ∧
      Shapes.Compiled (solidCore fuel) c code (Shapes.genericValid fns s) (fun _ => G) ∧
      Shapes.Certified (solidCore fuel) c code
        (fun call => Shapes.genericValid fns s call ∧ CallFootprintSep 0x2000 tbl call)
        (Shapes.bundleAllowed b Shapes.ctxOfCall) (Shapes.bundlePost b Shapes.ctxOfCall step)
        (fun _ => G) := by
  obtain ⟨c, hc, h⟩ := compiled_of_refines shape hne .plain hchk hval backend ends asm hG hG64
  obtain ⟨c', hc', hk, d, hd⟩ := source_of_shape shape
  rw [hc] at hc'
  cases hc'
  subst hk
  have h' : Shapes.Compiled (solidCore fuel) c code
      (fun call => Shapes.genericValid fns s call ∧ CallFootprintSep 0x2000 tbl call) (fun _ => G) :=
    { inhabited := hw
      equiv := fun gas hg call hcl => h.equiv gas hg call hcl.1
      terminates := fun call hcl => h.terminates call hcl.1
      resources := fun call hcl => h.resources call hcl.1 }
  exact ⟨c, hc, h, h'.certified_of_holds (fun _ h => h)
    (holdsUnder_of_table hd hchk hval hstep _ _ htab hrows hvc)⟩

/-- info: 'Certify.SpecToBytecode.certifiedUnder_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedUnder_of_refines

end Certify.SpecToBytecode
