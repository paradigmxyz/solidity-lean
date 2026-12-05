import Verify.ShapeGeneric
import SolidCore.Refinement.Solar.AssembleCtxKnownWithin

/-!
# The certified shape, through the checker with contexts and constants known across blocks

`ShapeKnown`'s `compiled_ofK` and `compiledK` with `AssembleCtxKnown.checkXK` in place of
`AssembleLoop.checkK`: the same evidence (the source stage, the backend stages, the final EVM IR ending
within `N` blocks on every call), the same oracle and the same conclusion, at the gas bound
`gasBoundL cx.base N` of the certificate's base. Equivalence at every gas is
`AssembleCtxKnown.within_of_checkXK` and resources `AssembleCtxKnown.stage_of_checkXK_gas`, both at
the fuel `N` every call's run ends within. The certify driver uses them for a final EVM IR whose
internal functions are called from several sites (the route `knownContexts` of an `asm_cert`).
-/

namespace SolidCore.Refinement.Shapes

open SolarTV SolidCore.Refinement SolidCore.Refinement.Final SolidCore.Refinement.Abi
open SolidCore.Refinement.Solar SolidCore.Solidity

/-- **The shape from a total source stage, the backend stages and the checker with known
contexts.** -/
theorem compiled_ofXK {S : Sem} {p : S.Prog} {m : MIR.Lowered.moduleLayer.Prog}
    {q : Assemble.Program} {code : ByteArray} {Valid scope : Call → Prop}
    {cx : AssembleCtx.CtxCert} {kn : List AssembleLoop.Known} {N : Nat}
    (inhabited : ∃ call, Valid call)
    (src : Stage S (mirSem oracle) p m Valid) (defined : Defined S p Valid)
    (backend : Stage (mirSem oracle) (evmirSem oracle) m q scope)
    (hscope : ∀ call, Valid call → scope call)
    (ends : ∀ call, (EVM.Program.run oracle q call N).isSome = true)
    (asm : AssembleCtxKnown.checkXK q code cx kn = true)
    (hG : AssembleLoop.gasBoundL cx.base N < 2 ^ 64) :
    Compiled S p code Valid (fun _ => AssembleLoop.gasBoundL cx.base N) := by
  have total : ∀ call, Valid call → ∃ obs, S.run p call = some obs := fun call hc =>
    Option.isSome_iff_exists.mp (defined call hc)
  have stage : Stage S (evmirSem oracle) p q Valid :=
    src.trans (backend.mono hscope)
  -- On a valid call: the run's result within `N` blocks, and the source's result is its observable.
  have key : ∀ call, Valid call → ∃ r,
      Machine.iterate (EVM.Program.block oracle call q) N (0, [], Machine.State.initial call) = some r ∧
      S.run p call = some (Machine.observe call r.2 r.1) := by
    intro call hc
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (ends call)
    have hq : (evmirSem oracle).run q call = some (Machine.observe call r.2 r.1) := by
      change (SolarTV.EVM.Program.layer.result oracle q call).map _ = _
      rw [SolarTV.EVM.Program.layer.result_of_ends ⟨N, hr⟩]
      rfl
    obtain ⟨obs0, h0⟩ := total call hc
    have := stage call hc obs0 h0
    rw [hq] at this
    cases this
    exact ⟨r, hr, h0⟩
  have hequiv : Equiv S p code Valid := by
    intro gas _ call hc obs hrun
    obtain ⟨r, hit, hs⟩ := key call hc
    rcases AssembleCtxKnown.within_of_checkXK asm oracle (fun _ => oracle_ok.1) (fun _ => oracle_ok.2)
      call N r hit gas obs hrun with e | e
    · exact Or.inl (e ▸ hs)
    · exact Or.inr e
  have hres : Resources S p code Valid (fun _ => AssembleLoop.gasBoundL cx.base N) :=
    resources_of_forward (B := evmirSem oracle) (q := q) total stage fun call _ =>
      ⟨hG, fun _ h1 _ obs hrun =>
        AssembleCtxKnown.stage_of_checkXK_gas asm oracle (fun _ => oracle_ok.1)
          (fun _ => oracle_ok.2) call N (Option.isSome_iff_exists.mp (ends call)) h1 obs hrun⟩
  exact ⟨inhabited, equivG_of hequiv hres, fun call hc => by
    obtain ⟨obs, hs⟩ := total call hc
    exact ⟨obs, hs, trivial⟩, hres⟩

/-- **The shape of a generic-stage contract**, through `checkXK`. -/
theorem compiledXK {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {m : MIR.Lowered.Module}
    {fns : List Fn} {env : Generic.EnvFlags}
    (hchk : Generic.check fuel mirFuel c.core m fns env = true)
    (hval : Generic.checkValue mirFuel c.core m fns env = true)
    {q : Assemble.Program} {code : ByteArray} {scope : Call → Prop} {cx : AssembleCtx.CtxCert}
    {kn : List AssembleLoop.Known} {N : Nat}
    (inhabited : ∃ call, genericValid fns s call)
    (backend : Stage (mirSem oracle) (evmirSem oracle) m q scope)
    (hscope : ∀ call, genericValid fns s call → scope call)
    (ends : ∀ call, (EVM.Program.run oracle q call N).isSome = true)
    (asm : AssembleCtxKnown.checkXK q code cx kn = true)
    (hG : AssembleLoop.gasBoundL cx.base N < 2 ^ 64) :
    Compiled (solidCore fuel) c code (genericValid fns s) (fun _ => AssembleLoop.gasBoundL cx.base N) :=
  compiled_ofXK inhabited
    (Generic.stageAtValueWith oracle hd oracle_sourceEnvOk.ask hchk hval)
    (Generic.definedAtValue hd hchk hval) backend hscope ends asm hG

/-- info: 'SolidCore.Refinement.Shapes.compiled_ofXK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ofXK

/-- info: 'SolidCore.Refinement.Shapes.compiledXK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledXK

end SolidCore.Refinement.Shapes
