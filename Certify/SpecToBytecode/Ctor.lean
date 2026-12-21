import Certify.SpecToBytecode.Backend
import Verify.ShapeGeneric
import Verify.Generic.CtorWords

/-! # The spec-to-bytecode theorem for constructor arguments

Separate from `Certify.SpecToBytecode`: `Verify.Generic.CtorWords` and the call route's
`Verify.ShapeCall` (through `SolidCore.Refinement.Generic.CallSourceRun`) declare the same
auxiliary constant, so no module imports both, and the root `Certify` module does not import this
one. A constructor-argument contract's proof imports it alone. -/

namespace Certify.SpecToBytecode

open SolarTV SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Refinement.Solar
open SolidCore.Solidity

theorem inhabited_of' {fns : List Fn} (hne : fns.isEmpty = false) (s : List (Nat × Nat)) :
    ∃ call, Shapes.genericValid fns s call := by
  cases fns with
  | nil => cases hne
  | cons f fs => exact Shapes.genericValid_inhabited f fs s

/-! ## Constructor arguments -/

/-- What the constructor-word Lowering module's `deployed_of` proves (`Generic.deployed_of_ctorShapeOf`
or its counted-loop form): the literal core, and on every argument list of the parameters' widths
on which the constructor returns, a load-level deployment covering `Generic.storageOf W ws`. -/
def CtorDeploys (fuel : Nat) (contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract)
    (core : Source.Contract) (wds : List Nat) (W : Generic.Writes) : Prop :=
  ∀ c, contract? = .ok c → c.core = core ∧
    ∀ ws, ws.length = wds.length → (∀ a ∈ ws, a < 2 ^ 256) → Generic.argsClean wds ws = true →
      Generic.CtorReturns fuel contract? ws →
      ∃ d, Generic.Loop.LoadDeployed fuel c ws d ∧
        ∀ σ, Generic.Covers (Generic.storageOf W ws) σ → Generic.Loop.CoversLoad d σ

/-- **The compiled shape for every constructor argument list** (shape_gen's `claim` with
`generic.ctor`): on every list of the parameters' widths, clean, on which the constructor
returns, the runtime bytecode against SolidCore deployed with those words
(`solidCoreFromArgs callerAddress fuel ws`) from any storage covering what it writes. -/
theorem compiledArgs_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract}
    {core : Source.Contract} {wds : List Nat} {W : Generic.Writes}
    (deploys : CtorDeploys fuel contract? core wds W)
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (hchk : Generic.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q (fun _ => True))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cert : Assemble.Cert} {mx : List Nat}
    (asm : AssembleLoop.checkL q code cert mx = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cert N ≤ G) (hG64 : G < 2 ^ 64) :
    ∀ ws, ws.length = wds.length → (∀ a ∈ ws, a < 2 ^ 256) → Generic.argsClean wds ws = true →
      Generic.CtorReturns fuel contract? ws →
      ∃ c, contract? = .ok c ∧
        Shapes.Compiled (solidCoreFromArgs callerAddress fuel ws) c code
          (Shapes.genericValid fns (Generic.storageOf W ws)) (fun _ => G) := by
  intro ws hlen hall hcl hret
  obtain ⟨c, hc, -⟩ := id hret
  obtain ⟨hk, hdep⟩ := deploys c hc
  subst hk
  obtain ⟨d, hd, hcov⟩ := hdep ws hlen hall hcl hret
  exact ⟨c, hc, (Shapes.compiledArgs hd hcov hchk hval (inhabited_of' hne _) (WP.stage_of_refines backend)
    (fun _ _ => trivial) ends asm (Nat.lt_of_le_of_lt hG hG64)).mono_gas (fun _ => hG) (fun _ => hG64)⟩

/-- info: 'Certify.SpecToBytecode.compiledArgs_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledArgs_of_refines

end Certify.SpecToBytecode
