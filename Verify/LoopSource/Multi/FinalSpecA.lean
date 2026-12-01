import Verify.LoopSource.Multi.FinalA
import Verify.LoopSource.Multi.SpecA

/-!
# The published theorem of the abstract-exit route with the exported spec

`final_of_absV_spec` is `final_of_absV` with the allowed statuses and the postcondition of solar-verify's
export `bd` (`bundleAllowed bd ctxOfCall`, `bundlePost bd ctxOfCall idStep`) and `ExportedFor`: the kernel's
`whileSpecCheck` names the bundle the contract's export with its one spec of the selector, and `TreeMeetsA` of
every function spec of the selector holds of the data's tree at header words where the source invariant
`Is` holds and the loop's condition is zero. The tree, the header's base and length and the condition are
the data's, by the kernel's equation `hT`.
-/

namespace Verify.LoopSource.Multi.GenA
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Solidity.Source Verify.LoopSource.Interface Verify.LoopSource.Generic
open SolidCore.Refinement.Generic.Loop SolidCore.Refinement.Solar Verify.LoopSource.Equiv
open Verify.LoopSource.Invariant
open Verify.LoopSource.Equiv.Inv (F Seq)
open Verify.LoopSource.Multi
open SolidCore.Spec.TreeLoop (ExportedFor ctx0)
open SolidCore.Refinement.Shapes (bundlePost bundleAllowed ctxOfCall idStep)

/-- The tree and the loop's header and condition the spec is checked on. -/
def specParts (d : DataA) : Tree × Nat × Nat × WExpr := (d.T, d.wd.base d.E, d.wd.len, d.wd.c)

/-- The exit hypothesis: the source invariant holds and the condition is zero. -/
def ExitH (Is : List F) (c : WExpr) (σ : Val) : Prop := (∀ f ∈ Is, f.Holds σ) ∧ c.eval σ = 0

theorem final_of_absV_spec {cfg : GenObl.Config} {Is : List F} {μs : WExpr} {θs : List WExpr}
    {X : List F} {all : List Seq} (hall : allSeqsOf cfg Is μs θs X = some all)
    (hv : ∀ s ∈ all, s.Valid)
    (hsel : cfg.sel < 2 ^ 32) {body : Stmt} {ws : List Nat}
    (hbody : (dataA cfg).toOption.map (·.fn.body) = some body)
    (hreb : (dataA cfg).toOption.map rebuild = some body)
    (hf : (dataA cfg).toOption.map factsB = some true)
    (hm : (dataA cfg).toOption.map (mirB cfg) = some true)
    (hws : (dataA cfg).toOption.map (·.ws) = some ws)
    {T : Tree} {base len : Nat} {c : WExpr}
    (hT : (dataA cfg).toOption.map specParts = some (T, base, len, c))
    {bd : SolidCore.Spec.Bundle} {i : Nat}
    (hex : Final.whileSpecCheck cfg.contract? cfg.sel bd i = true)
    (hmeets : ∀ fs ∈ bd.spec.specs, fs.selector = cfg.sel →
      TreeMeetsA bd fs ctx0 cfg.nargs T base len (ExitH Is c))
    {q : Assemble.Program} {code : ByteArray} {scope : Call → Prop} {cert : Assemble.Cert}
    {mx : List Nat} (backend : Stage (mirSem Shapes.oracle) (evmirSem Shapes.oracle) cfg.stage0 q scope)
    (hscope : ∀ call, scope call)
    (asm : AssembleLoop.checkL q code cert mx = true)
    {Valid : Call → Prop}
    (hsub : ∀ call, Valid call → ∃ σ args, args.length = cfg.nargs ∧ (∀ a ∈ args, a < 2 ^ 256) ∧
      argsClean ws args = true ∧ call = selCall cfg.sel σ args)
    (hinh : ∃ call, Valid call)
    {R : LoopRecord} {E B Xs M pi ex : Nat}
    (loops : ∀ call, Valid call → Verify.Gas.FixedFuel.Loops (EVM.Program.block Shapes.oracle call q)
      (0, [], SolarTV.Machine.State.initial call) R E B Xs M)
    (hpi : Verify.Gas.FixedFuel.perIterGas cert B = pi)
    (hexg : Verify.Gas.FixedFuel.exitGas cert E Xs = ex) (hfit : M * pi + ex < 2 ^ 64) :
    ∃ cc, cfg.contract? = .ok cc ∧
      Shapes.Certified (solidCoreRuntime cfg.fuel) cc code Valid (bundleAllowed bd ctxOfCall)
        (bundlePost bd ctxOfCall idStep) (fun _ => M * pi + ex) ∧ ExportedFor cc bd cfg.sel := by
  obtain ⟨d, hd, le, li, hc⟩ := exists_data hall
  have hm' := field_of_map hm hd
  have hlen : d.fn.params.length = cfg.nargs := by
    simp only [mirB, Bool.and_eq_true, decide_eq_true_eq] at hm'
    exact hm'.1.1.1
  have hw : d.ws = ws := field_of_map hws hd
  have hp : specParts d = (T, base, len, c) := field_of_map hT hd
  simp only [specParts, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
  obtain ⟨ho, -⟩ := allSeqsOf_sound hall hv hd hc
  have hP : OnF cfg.sel d.fn d.ws (fun ρ => (d.T.eval (srcVal d.E d.wd (fun _ => True) ρ)).obs)
      (bundlePost bd ctxOfCall idStep) :=
    onF_post_abs ho hsel (argsA hd) (fun _ _ hI hz => ⟨hI, hz⟩)
      (fun fs hfs hs => hlen ▸ hmeets fs hfs hs)
  have hsub' : ∀ call, Valid call → SelCall cfg.sel d.fn d.ws call := by
    intro call hcl
    obtain ⟨σ, args, hl, ha, hcl', rfl⟩ := hsub call hcl
    exact ⟨σ, args, ⟨hl.trans hlen.symm, ha, hw ▸ hcl'⟩, rfl⟩
  obtain ⟨cc, hcc, h⟩ := final_of_abs hall hv hsel hd
    ((field_of_map hbody hd).trans (field_of_map hreb hd).symm) (field_of_map hf hd) hm' backend
    hscope asm hsub' hinh (onF_allowed_abs hP) hP loops hpi hexg hfit
  exact ⟨cc, hcc, h, Final.exported_of_check hex cc hcc⟩

end Verify.LoopSource.Multi.GenA

/-- info: 'Verify.LoopSource.Multi.GenA.final_of_absV_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.LoopSource.Multi.GenA.final_of_absV_spec
