import Verify.LoopSource.Equiv.Stage
import Verify.LoopSource.Multi.Couple

/-!
# `Shapes.Equiv` for a function around a `while` loop that ends at its own exit

`Stage.lean`'s `loop_stage` and `loop_equiv` compare the source and the MIR at a tree `T` of the call: the
source by `runs_of_bodyRuns`, the MIR by `loop_mir_runs`. Here both sides show an observable `F` of the call
valuation instead:

* `loop_stageA`, `loop_equivA`: `loop_stage` and `loop_equiv` with a premise that the source shows `F` on
  every valid call (`SrcShows`) and the MIR's `OblF` over the same `F` (`loop_mir_runsF`). The proofs are
  `Stage.lean`'s.
* `srcShows_whileU`: `SrcShows` for a body around a `while` loop, from `runtime_run_cleanU`, with
  `F ρ = (T.eval (srcVal E wd G ρ)).obs`, the observable `oblF_coupled` gives the MIR's leaves.
-/

namespace Verify.LoopSource.Multi
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Solidity.Source Verify.LoopSource.Interface Verify.LoopSource.Generic
open SolidCore.Refinement.Generic.Loop SolidCore.Refinement.Solar Verify.LoopSource.Equiv
open Verify.LoopSource.Invariant

/-- The source shows `F ρ` on every valid call of `sel`, `ρ` the call's valuation. -/
def SrcShows (fuel : Nat) (c : SolidCore.Solidity.TypeCheck.CheckedContract) (sel : Nat)
    (fn : FunctionDef) (ws : List Nat) (F : Val → Observable) : Prop :=
  ∀ σ args, ArgsOk fn ws args →
    (solidCoreRuntime fuel).run c (selCall sel σ args) = some (F ⟨args, slotValue σ, solHash, callerWord⟩)

/-- **The loop's source-to-MIR stage, at an observable.** -/
theorem loop_stageA {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract} {sel : Nat}
    {fn : FunctionDef} {ws : List Nat} (hsel : sel < 2 ^ 32) {F : Val → Observable}
    (hsrc : SrcShows fuel c sel fn ws F)
    {C : Cut} {ev : EnvFlags} {m : Module} {le li : List (Facts × Out)}
    (hchk : C.check ev m sel fn.params.length = some (le, li))
    {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop}
    (hobl : OblF L toSrc X A fn.params.length C.cases F le li)
    (hA : ∀ σ args, ArgsOk fn ws args → A ⟨args, slotValue σ, solHash, callerWord⟩)
    (o : Oracle) (ho : SourceAsk ev o) :
    Stage (solidCoreRuntime fuel) (mirSem o) c m (SelCall sel fn ws) := by
  rintro _ ⟨σ, args, ha, rfl⟩ obs hs
  rw [hsrc σ args ha] at hs
  obtain rfl := Option.some.inj hs
  obtain ⟨hlen, hargs, hcl⟩ := ha
  have hc := (callFacts sel hsel args hargs σ).at
  rw [← hlen] at hchk hobl
  exact loop_mir_runsF hchk hobl hc rfl (hA σ args ⟨hlen, hargs, hcl⟩) o (ho.envAsk args (slotValue σ))

/-- **`Shapes.Equiv` at an observable**: the stage above, the backend's MIR-to-EVM-IR stage and the
assembler's loop checker, as `loop_equiv`. -/
theorem loop_equivA {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract} {sel : Nat}
    {fn : FunctionDef} {ws : List Nat} (hsel : sel < 2 ^ 32) {F : Val → Observable}
    (hsrc : SrcShows fuel c sel fn ws F)
    {C : Cut} {ev : EnvFlags} {m : Module} {le li : List (Facts × Out)}
    (hchk : C.check ev m sel fn.params.length = some (le, li))
    {L : Val → LoopRecord} {toSrc : Val → Val} {X A : Val → Prop}
    (hobl : OblF L toSrc X A fn.params.length C.cases F le li)
    (hA : ∀ σ args, ArgsOk fn ws args → A ⟨args, slotValue σ, solHash, callerWord⟩)
    {q : Assemble.Program} {code : ByteArray} {scope : Call → Prop} {cert : Assemble.Cert}
    {mx : List Nat} (backend : Stage (mirSem Shapes.oracle) (evmirSem Shapes.oracle) m q scope)
    (hscope : ∀ call, SelCall sel fn ws call → scope call)
    (asm : AssembleLoop.checkL q code cert mx = true) :
    Shapes.Equiv (solidCoreRuntime fuel) c code (SelCall sel fn ws) := by
  have total : ∀ call, SelCall sel fn ws call → ∃ obs, (solidCoreRuntime fuel).run c call = some obs := by
    rintro _ ⟨σ, args, ha, rfl⟩
    exact ⟨_, hsrc σ args ha⟩
  have src := loop_stageA hsel hsrc hchk hobl hA Shapes.oracle Shapes.oracle_sourceEnvOk.ask
  have stage : Stage (solidCoreRuntime fuel) (evmirSem Shapes.oracle) c q (SelCall sel fn ws) :=
    src.trans (backend.mono hscope)
  exact Shapes.equiv_of_runs (sem := evmirSem) (q := fun _ => q) (Ok := fun o => o = Shapes.oracle) total
    (fun o ho => ho ▸ stage)
    (fun gas _ call _ => ⟨Shapes.oracle, rfl,
      AssembleLoop.within_of_checkL asm Shapes.oracle (fun _ => Shapes.oracle_ok.1) _ gas
        (fun _ => Shapes.oracle_ok.2)⟩)

/-- **The source shows its tree at its own end**, on every valid call of a body around a `while` loop. -/
theorem srcShows_whileU {c : SolidCore.Solidity.TypeCheck.CheckedContract} {sel : Nat}
    (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {ws : List Nat}
    (hw : widthsOf fn.params fn.paramAbiCleanups = some ws)
    (hret : fn.returns.all wordBinding = true) {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA { envOf c.core with facts := argFacts ws 0 } wd I μ)
    {n : Nat} {cnd : Expr} {body : Stmt} (hk : wd.k + loopFuel ≤ n)
    (hchk : checkA { envOf c.core with facts := argFacts ws 0 } wd cnd body = true)
    {f : Stmt → SymState → Option Br}
    (hf : ∀ ctx s S b, f s S = some b →
      StmtRuns { envOf c.core with facts := argFacts ws 0 } (n + 1) ctx s S b)
    {pre post : List Stmt} (hbody : fn.body = .block (pre ++ .whileLoop cnd body :: post))
    {bpre bpost bfull : Br} (hpre : eraseSeq f pre (initState fn).push = some bpre)
    (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H { envOf c.core with facts := argFacts ws 0 }) = some bpost)
    (hbelow : condsBelow (wd.base { envOf c.core with facts := argFacts ws 0 }) bpre = true)
    (hfull : bpre.bind (fun _ => some bpost) = some bfull)
    {T : Tree} (hT : brTree fn (argFacts ws 0) (bfull.mapS SymState.pop) = some T) :
    SrcShows (n + 2) c sel fn ws (fun ρ => (T.eval (srcVal { envOf c.core with facts := argFacts ws 0 }
      wd (fun ρ => ∃ S, bpre.eval ρ = .normal S) ρ)).obs) := by
  intro σ args ⟨hlen, hargs, hclean⟩
  have hdec := decode_args hw args hlen hargs
  rw [ite_eq_left hclean] at hdec
  exact runtime_run_cleanU hsel hfind hw hret ho hk hchk hf hbody hpre hends hpost hbelow hfull hT
    args hlen hargs hclean hdec

/-- info: 'Verify.LoopSource.Multi.loop_equivA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loop_equivA

/-- info: 'Verify.LoopSource.Multi.srcShows_whileU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms srcShows_whileU

end Verify.LoopSource.Multi
