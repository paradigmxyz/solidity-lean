import Certify.SpecToBytecode
import Verify.Spec.GhostStep

/-! # Functions with ghost assignments

`Certify.SpecToBytecode.holds` asks the statement's ghost step to be the identity on every
function marked `fixed`, everywhere: true of an export with no ghost assignments
(`exportStep_id`), false as soon as one function assigns ghost state. This module covers exports
with ghost code. Each function's entry has a kind:

* `fixed`: its spec assigns no ghost state (checked in the table), its condition is
  `TreeMeetsFixed` and the export's ghost step is the identity on its calls (`ghostStep_id_on`);
* `meets`: `TreeMeets`, for any ghost step;
* `ghost`: `TreeMeetsGhost`, with the ghost state its own assignments leave
  (`SolidCore.Spec.holdsFn_of_tree_ghost`).

Every entry carries the fact that its spec is the first of its selector
(`specs.find? (·.selector == sel) = some fs`), proved per entry by the kernel's evaluation of the
export at that index: the ghost step reads the spec of a call's selector by `find?`. `holdsGhost`
gives `Holds` with the export's ghost step (`Shapes.exportStep`) and `certifiedGhost_of_refines`
the certified shape, for the plain erasure. -/

namespace Certify.SpecToBytecode

open SolarTV SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Refinement.Solar
open SolidCore.Refinement.Generic SolidCore.Solidity
open SolidCore.Spec (Bundle FnSpec Ghost GhostStep HoldsFn Holds TreeMeets TreeMeetsFixed TreeMeetsGhost)

/-- **The export's ghost step leaves a call alone when the spec of its selector assigns no ghost
state**: on the stage's calls of a function whose selector's first spec has no ghost
assignments. -/
theorem ghostStep_id_on {b : Bundle} {ctxOf : Call → SolidCore.Spec.Ctx} {fn : Fn}
    {s : List (Nat × Nat)} {fs : FnSpec} (hsel : fn.sel < 2 ^ 32)
    (hfind : b.spec.specs.find? (fun fs => fs.selector == fn.sel) = some fs)
    (hnil : fs.ghostSets = []) (call : Call) (hcall : SolidCore.Verify.VC.stageScope fn s call)
    (g : Ghost) : b.ghostStep ctxOf call g = g := by
  obtain ⟨σ, -, fn', hfn', ws, -, -, rfl⟩ := hcall
  simp only [List.mem_singleton] at hfn'
  subst hfn'
  have hs : SolidCore.Spec.selectorOf { calldata := calldata fn'.sel ws, callvalue := 0, storage := σ } = fn'.sel :=
    Shapes.selectorOf_calldata hsel ws 0 σ
  unfold Bundle.ghostStep Bundle.specOf
  rw [hs, hfind]
  simp only
  split
  · rfl
  · exact SolidCore.Spec.FnSpec.ghostPost_nil hnil _ _ _ _

/-- The verification condition a function's entry states. -/
inductive VCKind where
  | fixed
  | meets
  | ghost
  deriving DecidableEq, Repr

/-- One function of the exported spec: its ABI entry, its erased tree and its condition's kind. -/
structure GFnTree where
  fn : Fn
  tree : Tree
  kind : VCKind

/-- The entry as the erasure table reads it. -/
def GFnTree.toFnTree (e : GFnTree) : FnTree := ⟨e.fn, e.tree, e.kind == .fixed⟩

/-- A function's verification condition, by its kind, in the frame `ctx0`. -/
def GVC (b : Bundle) (fs : FnSpec) (e : GFnTree) : Prop :=
  match e.kind with
  | .fixed => TreeMeetsFixed b fs ctx0 e.fn.params.length e.tree
  | .meets => TreeMeets b fs ctx0 e.fn.params.length e.tree
  | .ghost => TreeMeetsGhost b fs ctx0 e.fn.params.length e.tree

/-- One condition per function spec, in order, each with the fact that the spec is the first of
its selector (`find?` at its index). A contract proves it as `⟨⟨f₀_meets, rfl⟩, …, trivial⟩`. -/
def GVCs (b : Bundle) : List FnSpec → List GFnTree → Prop
  | [], [] => True
  | fs :: fss, e :: es =>
    (GVC b fs e ∧ b.spec.specs.find? (fun fs' => fs'.selector == e.fn.sel) = some fs) ∧ GVCs b fss es
  | _, _ => False

/-- The erasure table with kinds: `entryOk` of each entry (plain erasure), and no ghost assignment
in the spec of a `fixed` entry. -/
def gtableOk (core : Source.Contract) (fuel : Nat) (fns : List Fn) : List FnSpec → List GFnTree → Bool
  | [], [] => true
  | fs :: fss, e :: es =>
    (entryOk .plain core fuel fns fs e.toFnTree && (e.kind != .fixed || fs.ghostSets.isEmpty)) &&
      gtableOk core fuel fns fss es
  | _, _ => false

/-- **One function spec with the export's ghost step**, from its entry. -/
theorem holdsFn_of_gentry {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {m : SolarTV.MIR.Lowered.Module}
    {fns : List Fn} {env : Generic.EnvFlags}
    (hchk : Generic.check fuel mirFuel c.core m fns env = true)
    (hval : Generic.checkValue mirFuel c.core m fns env = true)
    {b : Bundle} {fs : FnSpec} {e : GFnTree}
    (hok : entryOk .plain c.core fuel fns fs e.toFnTree = true)
    (hfix : (e.kind != .fixed || fs.ghostSets.isEmpty) = true) (hvc : GVC b fs e)
    (hfind : b.spec.specs.find? (fun fs' => fs'.selector == e.fn.sel) = some fs) :
    HoldsFn (solidCore fuel) c (Shapes.genericValid fns s) b Shapes.ctxOfCall (Shapes.exportStep b) fs := by
  obtain ⟨h1, her⟩ := and_split hok
  obtain ⟨h12, h34⟩ := and_split h1
  obtain ⟨hsel, hfn⟩ := and_split h12
  obtain ⟨hselok, hg⟩ := and_split h34
  have hsel : e.fn.sel < 2 ^ 32 := of_decide_eq_true hsel
  have hfn : e.fn.sel = fs.selector := of_decide_eq_true hfn
  obtain ⟨f, hf, hlen, hT⟩ := eraseOk_spec her
  have hT : eraseFn (envOf c.core) fuel f = some e.tree := hT
  unfold GVC at hvc
  cases hk : e.kind with
  | fixed =>
    rw [hk] at hvc
    have hnil : fs.ghostSets = [] := by
      rw [hk] at hfix
      exact List.isEmpty_iff.mp (by simpa using hfix)
    exact Shapes.holdsFn_genericValid hd hchk hval (fun _ => rfl) (guard_of hg) hfn hselok
      (SolidCore.Spec.holdsFn_of_tree_fixed hd hsel hf hlen hT ctxOfCall_zero
        (fun call hcall g => ghostStep_id_on hsel hfind hnil call hcall g) hvc)
  | meets =>
    rw [hk] at hvc
    exact Shapes.holdsFn_genericValid hd hchk hval (fun _ => rfl) (guard_of hg) hfn hselok
      (SolidCore.Spec.holdsFn_of_tree hd hsel hf hlen hT ctxOfCall_zero hvc)
  | ghost =>
    rw [hk] at hvc
    exact Shapes.holdsFn_genericValid hd hchk hval (fun _ => rfl) (guard_of hg) hfn hselok
      (SolidCore.Spec.holdsFn_of_tree_ghost hd hsel hf hlen hT ctxOfCall_zero hfind hvc)

theorem holds_of_gtable {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {m : SolarTV.MIR.Lowered.Module}
    {fns : List Fn} {env : Generic.EnvFlags}
    (hchk : Generic.check fuel mirFuel c.core m fns env = true)
    (hval : Generic.checkValue mirFuel c.core m fns env = true) {b : Bundle} :
    ∀ (fss : List FnSpec) (es : List GFnTree), gtableOk c.core fuel fns fss es = true → GVCs b fss es →
      ∀ fs ∈ fss, HoldsFn (solidCore fuel) c (Shapes.genericValid fns s) b Shapes.ctxOfCall (Shapes.exportStep b) fs
  | [], [], _, _, _, h => absurd h List.not_mem_nil
  | fs0 :: fss, e :: es, hok, hvc, fs, hfs => by
    obtain ⟨hok1, hok2⟩ := and_split hok
    obtain ⟨hentry, hfix⟩ := and_split hok1
    rcases List.mem_cons.mp hfs with rfl | hfs
    · exact holdsFn_of_gentry hd hchk hval hentry hfix hvc.1.1 hvc.1.2
    · exact holds_of_gtable hd hchk hval fss es hok2 hvc.2 fs hfs
  | [], _ :: _, hok, _, _, _ => by simp [gtableOk] at hok
  | _ :: _, [], hok, _, _, _ => by simp [gtableOk] at hok

/-- **The exported spec with ghost code holds of SolidCore's contract** on the stage's valid calls,
with the export's ghost step. -/
theorem holdsGhost {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {core : Source.Contract}
    (hk : c.core = core) {d : Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    {m : SolarTV.MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags}
    (hchk : Generic.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {b : Bundle} {entries : List GFnTree}
    (htab : gtableOk core fuel fns b.spec.specs entries = true) (hvc : GVCs b b.spec.specs entries) :
    Holds (solidCore fuel) c (Shapes.genericValid fns s) b Shapes.ctxOfCall (Shapes.exportStep b) := by
  subst hk
  exact holds_of_gtable hd hchk hval _ _ htab hvc

/-- **The certified shape of a contract with ghost code** (plain erasure): `certified_of_refines`
with the export's ghost step and the kinded table. -/
theorem certifiedGhost_of_refines {fuel mirFuel : Nat}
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
    {b : Bundle} {entries : List GFnTree}
    (htab : gtableOk core fuel fns b.spec.specs entries = true) (hvc : GVCs b b.spec.specs entries) :
    ∃ c, contract? = .ok c ∧
      Shapes.Certified (solidCore fuel) c code (Shapes.genericValid fns s)
        (Shapes.bundleAllowed b Shapes.ctxOfCall) (Shapes.bundlePost b Shapes.ctxOfCall (Shapes.exportStep b))
        (fun _ => G) := by
  obtain ⟨c, hc, h⟩ := compiled_of_refines shape hne .plain hchk hval backend ends asm hG hG64
  obtain ⟨c', hc', hk, d, hd⟩ := source_of_shape shape
  rw [hc] at hc'
  cases hc'
  exact ⟨c, hc, h.certified_of_holds (fun _ h => h) (holdsGhost hk hd hchk hval htab hvc)⟩

/-- info: 'Certify.SpecToBytecode.certifiedGhost_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedGhost_of_refines

end Certify.SpecToBytecode
