import Verify.LoopSource.Multi.RunA
import Verify.LoopSource.Multi.ExitU

/-!
# The runtime run of a call at the source loop's own exit

`runtime_run_cleanA` shows a call around a `while` loop as its tree at the call valuation (the prefix
ended the call) or at **some** exit valuation. With the loop's own exit (`srcExit`, `ExitU.lean`) the
valuation is determined: `srcVal E wd G ρ` is `srcExit E wd ρ` when `G ρ` (the prefix reaches the loop) and
`ρ` otherwise. `runtime_run_cleanU` shows the call as `T.eval (srcVal …)`, a function of the call alone,
which is what the bytecode's run (`loop_mir_runsF` over `oblF_coupled`) is compared with.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

open Classical in
/-- **The source's valuation at the end of a call**: its loop's exit when `G ρ`, else the call's. -/
noncomputable def srcVal (E : EraseEnv) (wd : WhileData) (G : Val → Prop) (ρ : Val) : Val :=
  if G ρ then srcExit E wd ρ else ρ

theorem srcVal_pos {E : EraseEnv} {wd : WhileData} {G : Val → Prop} {ρ : Val} (h : G ρ) :
    srcVal E wd G ρ = srcExit E wd ρ := by
  classical
  simp [srcVal, h]

theorem srcVal_neg {E : EraseEnv} {wd : WhileData} {G : Val → Prop} {ρ : Val} (h : ¬ G ρ) :
    srcVal E wd G ρ = ρ := by
  classical
  simp [srcVal, h]

/-- **A call around a `while` loop shows its tree at the source's own end valuation.** -/
theorem runtime_run_cleanU {c : TypeCheck.CheckedContract} {σ : List (Nat × Nat)} {sel : Nat}
    (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {ws : List Nat}
    (hw : widthsOf fn.params fn.paramAbiCleanups = some ws)
    (hret : fn.returns.all wordBinding = true) {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA { envOf c.core with facts := argFacts ws 0 } wd I μ)
    {n : Nat} {cnd : Source.Expr} {body : Source.Stmt} (hk : wd.k + loopFuel ≤ n)
    (hchk : checkA { envOf c.core with facts := argFacts ws 0 } wd cnd body = true)
    {f : Source.Stmt → SymState → Option Br}
    (hf : ∀ ctx s S b, f s S = some b →
      StmtRuns { envOf c.core with facts := argFacts ws 0 } (n + 1) ctx s S b)
    {pre post : List Source.Stmt} (hbody : fn.body = .block (pre ++ .whileLoop cnd body :: post))
    {bpre bpost bfull : Br} (hpre : eraseSeq f pre (initState fn).push = some bpre)
    (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H { envOf c.core with facts := argFacts ws 0 }) = some bpost)
    (hbelow : condsBelow (wd.base { envOf c.core with facts := argFacts ws 0 }) bpre = true)
    (hfull : bpre.bind (fun _ => some bpost) = some bfull)
    {T : Tree} (hT : brTree fn (argFacts ws 0) (bfull.mapS SymState.pop) = some T)
    (args : List Nat) (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hclean : argsClean ws args = true)
    (hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes args) = .ok (args.map .word)) :
    runtimeRun (n + 2) c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some (T.eval (srcVal { envOf c.core with facts := argFacts ws 0 } wd
        (fun ρ => ∃ S, bpre.eval ρ = .normal S) ⟨args, slotValue σ, solHash, callerWord⟩)).obs := by
  obtain ⟨τ, _, hA, hrun⟩ := runtime_run_cleanA hsel hfind hw hret ho.iter hk hchk hf hbody hpre hends
    hpost hbelow hfull hT args hlen hargs hclean hdec
  rw [hrun]
  rcases hA with ⟨rfl, hne⟩ | ⟨hS, g, _, rfl, ⟨_, k, hk', hprev⟩, hc⟩
  · rw [srcVal_neg fun ⟨S, h⟩ => hne S h]
  · rw [srcVal_pos hS, srcExit_eq (hk' ▸ hc) hprev, ← hk']

/-- info: 'Verify.LoopSource.Multi.runtime_run_cleanU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runtime_run_cleanU

end Verify.LoopSource.Multi
