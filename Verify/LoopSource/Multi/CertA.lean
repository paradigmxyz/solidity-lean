import Verify.LoopSource.Multi.EquivA
import Verify.LoopSource.Equiv.EraseLoopLeastFuel

/-!
# `Shapes.Certified` for a function around a `while` loop that ends at its own exit

`EraseLoopLeastFuel.lean`'s `resources_of_bodyRuns`, `certified_of_bodyRuns` and `certified_of_bodyRuns_loops`
take the source through `runs_of_bodyRuns`, its tree at the call valuation. Here the source shows an
observable `F` of the call valuation (`SrcShows`, which `srcShows_whileU` gives with `F` the tree at the
source's own end) and the MIR's leaves meet `OblF` over the same `F`:

* `resources_of_srcShows`: `Shapes.Resources`, by `LeastFuel.core` on the total source and the stage
  `loop_stageA` composed with the backend;
* `certified_of_srcShows`: the whole `Shapes.Certified`, with the allowed statuses and the postcondition
  stated on `F` at every valid call (`OnF`);
* `certified_of_srcShows_loops`: the constant bound `gasBoundL cert (fixedFuel E B X M)` from a measure
  bridge on the final EVM IR, as `certified_of_bodyRuns_loops`.

The proofs are `EraseLoopLeastFuel.lean`'s with `SrcShows` for `runs_of_bodyRuns`.
-/

namespace Verify.LoopSource.Multi
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Solidity.Source Verify.LoopSource.Interface Verify.LoopSource.Generic
open SolidCore.Refinement.Generic.Loop SolidCore.Refinement.Solar Verify.LoopSource.Equiv
open Verify.LoopSource.Equiv.LeastFuel

/-- `Q` holds of `F` on every valid call of `sel`. -/
def OnF (sel : Nat) (fn : FunctionDef) (ws : List Nat) (F : Val → Observable)
    (Q : Call → Observable → Prop) : Prop :=
  ∀ (σ : List (Nat × Nat)) args, ArgsOk fn ws args →
    Q (selCall sel σ args) (F ⟨args, slotValue σ, solHash, callerWord⟩)

/-- **Resources at an observable.** -/
theorem resources_of_srcShows {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {sel : Nat} {fn : FunctionDef} {ws : List Nat} (hsel : sel < 2 ^ 32) {F : Val → Observable}
    (hsrc : SrcShows fuel c sel fn ws F)
    {C : Cut} {ev : EnvFlags} {m : Module} {le li : List (Facts × Out)}
    (hchk : C.check ev m sel fn.params.length = some (le, li))
    {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop}
    (hobl : OblF L toSrc X A fn.params.length C.cases F le li)
    (hA : ∀ σ args, ArgsOk fn ws args → A ⟨args, slotValue σ, solHash, callerWord⟩)
    {q : Assemble.Program} {code : ByteArray} {scope : Call → Prop} {cert : Assemble.Cert}
    {mx : List Nat} (backend : Stage (mirSem Shapes.oracle) (evmirSem Shapes.oracle) m q scope)
    (hscope : ∀ call, SelCall sel fn ws call → scope call)
    (asm : AssembleLoop.checkL q code cert mx = true)
    {Valid : Call → Prop} (hsub : ∀ call, Valid call → SelCall sel fn ws call)
    (hfit : ∀ call, Valid call → AssembleLoop.gasBoundL cert (evmFuel Shapes.oracle q call) < 2 ^ 64) :
    Shapes.Resources (solidCoreRuntime fuel) c code Valid
      (fun call => AssembleLoop.gasBoundL cert (evmFuel Shapes.oracle q call)) := by
  have total : ∀ call, Valid call → ∃ obs, (solidCoreRuntime fuel).run c call = some obs := by
    intro call hv
    obtain ⟨σ, args, ha, rfl⟩ := hsub call hv
    exact ⟨_, hsrc σ args ha⟩
  have stage : Stage (solidCoreRuntime fuel) (evmirSem Shapes.oracle) c q Valid :=
    ((loop_stageA hsel hsrc hchk hobl hA Shapes.oracle
      Shapes.oracle_sourceEnvOk.ask).trans (backend.mono hscope)).mono hsub
  exact core _ _ _ _ _ _ _ _ asm (fun _ => Shapes.oracle_ok.1) (fun _ => Shapes.oracle_ok.2) total
    stage hfit

/-- **The whole Statement at an observable.** -/
theorem certified_of_srcShows {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {sel : Nat} {fn : FunctionDef} {ws : List Nat} (hsel : sel < 2 ^ 32) {F : Val → Observable}
    (hsrc : SrcShows fuel c sel fn ws F)
    {C : Cut} {ev : EnvFlags} {m : Module} {le li : List (Facts × Out)}
    (hchk : C.check ev m sel fn.params.length = some (le, li))
    {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop}
    (hobl : OblF L toSrc X A fn.params.length C.cases F le li)
    (hA : ∀ σ args, ArgsOk fn ws args → A ⟨args, slotValue σ, solHash, callerWord⟩)
    {q : Assemble.Program} {code : ByteArray} {scope : Call → Prop} {cert : Assemble.Cert}
    {mx : List Nat} (backend : Stage (mirSem Shapes.oracle) (evmirSem Shapes.oracle) m q scope)
    (hscope : ∀ call, SelCall sel fn ws call → scope call)
    (asm : AssembleLoop.checkL q code cert mx = true)
    {Valid : Call → Prop} {Allowed Post : Call → Observable → Prop}
    (hsub : ∀ call, Valid call → SelCall sel fn ws call) (hinh : ∃ call, Valid call)
    (hAl : OnF sel fn ws F Allowed) (hP : OnF sel fn ws F Post)
    (hfit : ∀ call, Valid call → AssembleLoop.gasBoundL cert (evmFuel Shapes.oracle q call) < 2 ^ 64) :
    Shapes.Certified (solidCoreRuntime fuel) c code Valid Allowed Post
      (fun call => AssembleLoop.gasBoundL cert (evmFuel Shapes.oracle q call)) := by
  have heq := loop_equivA hsel hsrc hchk hobl hA backend hscope asm
  refine ⟨hinh, fun gas hg call hv => heq gas hg call (hsub call hv), ?_, ?_,
    resources_of_srcShows hsel hsrc hchk hobl hA backend hscope asm hsub hfit⟩
  · intro call hv
    obtain ⟨σ, args, ha, rfl⟩ := hsub call hv
    exact ⟨_, hsrc σ args ha, hAl σ args ha⟩
  · intro call hv obs hs
    obtain ⟨σ, args, ha, rfl⟩ := hsub call hv
    rw [hsrc σ args ha] at hs
    obtain rfl := Option.some.inj hs
    exact hP σ args ha

/-- **A constant gas bound from a measure bridge**, at an observable. -/
theorem certified_of_srcShows_loops {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {sel : Nat} {fn : FunctionDef} {ws : List Nat} (hsel : sel < 2 ^ 32) {F : Val → Observable}
    (hsrc : SrcShows fuel c sel fn ws F)
    {C : Cut} {ev : EnvFlags} {m : Module} {le li : List (Facts × Out)}
    (hchk : C.check ev m sel fn.params.length = some (le, li))
    {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop}
    (hobl : OblF L toSrc X A fn.params.length C.cases F le li)
    (hA : ∀ σ args, ArgsOk fn ws args → A ⟨args, slotValue σ, solHash, callerWord⟩)
    {q : Assemble.Program} {code : ByteArray} {scope : Call → Prop} {cert : Assemble.Cert}
    {mx : List Nat} (backend : Stage (mirSem Shapes.oracle) (evmirSem Shapes.oracle) m q scope)
    (hscope : ∀ call, SelCall sel fn ws call → scope call)
    (asm : AssembleLoop.checkL q code cert mx = true)
    {Valid : Call → Prop} {Allowed Post : Call → Observable → Prop}
    (hsub : ∀ call, Valid call → SelCall sel fn ws call) (hinh : ∃ call, Valid call)
    (hAl : OnF sel fn ws F Allowed) (hP : OnF sel fn ws F Post)
    {R : LoopRecord} {E B Xs M : Nat}
    (loops : ∀ call, Valid call → Verify.Gas.FixedFuel.Loops (EVM.Program.block Shapes.oracle call q)
      (0, [], SolarTV.Machine.State.initial call) R E B Xs M)
    (hfit : AssembleLoop.gasBoundL cert (Verify.Gas.FixedFuel.fixedFuel E B Xs M) < 2 ^ 64) :
    Shapes.Certified (solidCoreRuntime fuel) c code Valid Allowed Post
      (fun _ => AssembleLoop.gasBoundL cert (Verify.Gas.FixedFuel.fixedFuel E B Xs M)) := by
  have hle : ∀ call, Valid call → AssembleLoop.gasBoundL cert (evmFuel Shapes.oracle q call) ≤
      AssembleLoop.gasBoundL cert (Verify.Gas.FixedFuel.fixedFuel E B Xs M) := fun call hv =>
    gasBoundL_mono cert (by
      obtain ⟨r, hr⟩ := Verify.Gas.FixedFuel.ends_of_loops (loops call hv)
      exact evmFuel_le hr)
  have h := certified_of_srcShows hsel hsrc hchk hobl hA backend hscope asm hsub hinh
    hAl hP fun call hv => Nat.lt_of_le_of_lt (hle call hv) hfit
  exact ⟨h.inhabited, h.equiv, h.terminates, h.meets,
    resources_mono h.resources fun call hv => ⟨hle call hv, hfit⟩⟩

/-- info: 'Verify.LoopSource.Multi.certified_of_srcShows_loops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_of_srcShows_loops

end Verify.LoopSource.Multi
