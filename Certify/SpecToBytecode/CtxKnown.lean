import Certify.SpecToBytecode
import Certify.Shape.Ghost
import Certify.SpecToBytecode.Under
import Verify.ShapeCtxKnown

/-! # The spec-to-bytecode theorems through the checker with known contexts

`compiled_of_refines`, `certified_of_refines` (plain erasure), `certifiedGhost_of_refines` and
`certifiedUnder_of_refines` with the checker with contexts and constants known across blocks
(`AssembleCtxKnown.checkXK`, the route `knownContexts` of an `asm_cert`) in place of the loop
checker: each takes `asm : checkXK q code cx kn = true` and `hG : gasBoundL cx.base N ≤ G` where the
loop checker's takes `checkL q code cert mx = true` and `gasBoundL cert N ≤ G`, and concludes exactly
the same proposition, so the Shape part's `published` keeps its statement. The assembly hypotheses
are discharged by `Shapes.compiledXK` (equivalence at every gas by
`AssembleCtxKnown.within_of_checkXK`, resources by `AssembleCtxKnown.stage_of_checkXK_gas`); the
rest of each proof is the loop checker's theorem's. -/

namespace Certify.SpecToBytecode

open SolarTV SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Refinement.Solar
open SolidCore.Solidity
open SolidCore.Spec (Bundle GhostStep FootprintRow CallFootprintSep)

/-- **The compiled shape through the checker with known contexts**: `compiled_of_refines` (plain
erasure) with `Shapes.compiledXK`. -/
theorem compiledXK_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (hchk : Generic.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q
      (Shapes.genericValid fns s))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cx : AssembleCtx.CtxCert} {kn : List AssembleLoop.Known}
    (asm : AssembleCtxKnown.checkXK q code cx kn = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cx.base N ≤ G) (hG64 : G < 2 ^ 64) :
    ∃ c, contract? = .ok c ∧
      Shapes.Compiled (solidCore fuel) c code (Shapes.genericValid fns s) (fun _ => G) := by
  obtain ⟨c, hc, hk, d, hd⟩ := source_of_shape shape
  subst hk
  exact ⟨c, hc, (Shapes.compiledXK hd hchk hval (inhabited_of hne s) (WP.stage_of_refines backend)
    (fun _ h => h) ends asm (Nat.lt_of_le_of_lt hG hG64)).mono_gas (fun _ => hG) (fun _ => hG64)⟩

/-- **The strongest shape through the checker with known contexts**: `certified_of_refines` on the
plain erasure, with `compiledXK_of_refines`. -/
theorem certifiedXK_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (hchk : Generic.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q
      (Shapes.genericValid fns s))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cx : AssembleCtx.CtxCert} {kn : List AssembleLoop.Known}
    (asm : AssembleCtxKnown.checkXK q code cx kn = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cx.base N ≤ G) (hG64 : G < 2 ^ 64)
    {b : Bundle} {step : GhostStep} {entries : List FnTree}
    (htab : tableOk .plain core fuel fns b.spec.specs entries = true) (hvc : VCs b b.spec.specs entries)
    (hstep : ∀ e ∈ entries, e.fixed = true → ∀ call g, step call g = g) :
    ∃ c, contract? = .ok c ∧
      Shapes.Certified (solidCore fuel) c code (Shapes.genericValid fns s)
        (Shapes.bundleAllowed b Shapes.ctxOfCall) (Shapes.bundlePost b Shapes.ctxOfCall step)
        (fun _ => G) := by
  obtain ⟨c, hc, h⟩ := compiledXK_of_refines shape hne hchk hval backend ends asm hG hG64
  obtain ⟨c', hc', hk, d, hd⟩ := source_of_shape shape
  rw [hc] at hc'
  cases hc'
  exact ⟨c, hc, h.certified_of_holds (fun _ h => h) (holds (er := .plain) hk hd hchk hval htab hvc hstep)⟩

/-- **The certified shape of a contract with ghost code, through the checker with known
contexts**: `certifiedGhost_of_refines` with `compiledXK_of_refines`. -/
theorem certifiedGhostXK_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (hchk : Generic.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q
      (Shapes.genericValid fns s))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cx : AssembleCtx.CtxCert} {kn : List AssembleLoop.Known}
    (asm : AssembleCtxKnown.checkXK q code cx kn = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cx.base N ≤ G) (hG64 : G < 2 ^ 64)
    {b : Bundle} {entries : List GFnTree}
    (htab : gtableOk core fuel fns b.spec.specs entries = true) (hvc : GVCs b b.spec.specs entries) :
    ∃ c, contract? = .ok c ∧
      Shapes.Certified (solidCore fuel) c code (Shapes.genericValid fns s)
        (Shapes.bundleAllowed b Shapes.ctxOfCall) (Shapes.bundlePost b Shapes.ctxOfCall (Shapes.exportStep b))
        (fun _ => G) := by
  obtain ⟨c, hc, h⟩ := compiledXK_of_refines shape hne hchk hval backend ends asm hG hG64
  obtain ⟨c', hc', hk, d, hd⟩ := source_of_shape shape
  rw [hc] at hc'
  cases hc'
  exact ⟨c, hc, h.certified_of_holds (fun _ h => h) (holdsGhost hk hd hchk hval htab hvc)⟩

/-- **The shapes of a contract whose functions read mappings, through the checker with known
contexts**: `certifiedUnder_of_refines` with `compiledXK_of_refines`. -/
theorem certifiedUnderXK_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (hchk : Generic.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q
      (Shapes.genericValid fns s))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cx : AssembleCtx.CtxCert} {kn : List AssembleLoop.Known}
    (asm : AssembleCtxKnown.checkXK q code cx kn = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cx.base N ≤ G) (hG64 : G < 2 ^ 64)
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
  obtain ⟨c, hc, h⟩ := compiledXK_of_refines shape hne hchk hval backend ends asm hG hG64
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

/-- info: 'Certify.SpecToBytecode.compiledXK_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledXK_of_refines

/-- info: 'Certify.SpecToBytecode.certifiedXK_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedXK_of_refines

/-- info: 'Certify.SpecToBytecode.certifiedGhostXK_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedGhostXK_of_refines

/-- info: 'Certify.SpecToBytecode.certifiedUnderXK_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedUnderXK_of_refines

end Certify.SpecToBytecode
