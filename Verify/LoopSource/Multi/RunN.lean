import Verify.LoopSource.Multi.NestA
import Verify.LoopSource.Multi.RunU

/-!
# The runtime run of a call whose loop is one block down

`runtime_run_cleanA` and `runtime_run_cleanU` (`RunA.lean`, `RunU.lean`) for the front end's shape
`fn.body = .block (pre0 ++ [.block (pre ++ whileLoop cnd body :: post)])`, through `bodyRunsN`. The whole branch
is `bfullN = bpre0.bind (fun _ => some (bI.mapS pop))` with `bI = bpre.bind (fun _ => some bpost)`, popped once
more for the outer block: its value at the call valuation is the outer or the inner prefix's end when one
of them does not end normally, and at an exit valuation the suffix's, when both prefixes' conditions name
only the call's words (`condsBelow`).
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

/-- A joined branch at a valuation where the first part does not end normally: the first part's end. -/
theorem bind_eval_stop {b c d : Br} (h : b.bind (fun _ => some c) = some d) {ρ : Val}
    (hne : ∀ S, b.eval ρ ≠ .normal S) : d.eval ρ = b.eval ρ := by
  have hbe := Br.bind_eval ρ h
  revert hbe
  cases hb : b.eval ρ with
  | normal S => exact absurd hb (hne S)
  | returned S vs ts => exact id
  | reverted p => exact id
  | raised _ => exact id

/-- A joined branch at a valuation where the first part ends normally: the second part's end. -/
theorem bind_eval_go {b c d : Br} (h : b.bind (fun _ => some c) = some d) {ρ : Val} {S : SymState}
    (hS : b.eval ρ = .normal S) : d.eval ρ = c.eval ρ := by
  have hbe := Br.bind_eval ρ h
  simp only [hS] at hbe
  obtain ⟨c', hc', hce⟩ := hbe
  simp only [Option.some.injEq] at hc'
  subst hc'
  exact hce

/-- Both prefixes end normally at the call valuation. -/
def bothGo (bpre0 bpre : Br) (ρ : Val) : Prop :=
  (∃ S, bpre0.eval ρ = .normal S) ∧ ∃ S, bpre.eval ρ = .normal S

/-- **A call whose loop is one block down shows its whole branch's tree at the source's own end.** -/
theorem runtime_run_cleanN' {c : TypeCheck.CheckedContract} {σ : List (Nat × Nat)} {sel : Nat}
    (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {ws : List Nat}
    (hw : widthsOf fn.params fn.paramAbiCleanups = some ws)
    (hret : fn.returns.all wordBinding = true) {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA { envOf c.core with facts := argFacts ws 0 } wd I μ)
    {n : Nat} {cnd : Source.Expr} {body : Source.Stmt} (hk : wd.k + loopFuel ≤ n)
    (hchk : checkA { envOf c.core with facts := argFacts ws 0 } wd cnd body = true)
    {f0 f : Source.Stmt → SymState → Option Br}
    (hf0 : ∀ ctx s S b, f0 s S = some b →
      StmtRuns { envOf c.core with facts := argFacts ws 0 } (n + 2) ctx s S b)
    (hf : ∀ ctx s S b, f s S = some b →
      StmtRuns { envOf c.core with facts := argFacts ws 0 } (n + 1) ctx s S b)
    {pre0 pre post : List Source.Stmt}
    (hbody : fn.body = .block (pre0 ++ [.block (pre ++ .whileLoop cnd body :: post)]))
    {S0 : SymState} {bpre0 bpre bpost bI bfull : Br}
    (hpre0 : eraseSeq f0 pre0 (initState fn).push = some bpre0) (hends0 : endsAt S0 bpre0 = true)
    (hpre : eraseSeq f pre S0.push = some bpre) (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H { envOf c.core with facts := argFacts ws 0 }) = some bpost)
    (hbelow0 : condsBelow (wd.base { envOf c.core with facts := argFacts ws 0 }) bpre0 = true)
    (hbelow : condsBelow (wd.base { envOf c.core with facts := argFacts ws 0 }) bpre = true)
    (hI : bpre.bind (fun _ => some bpost) = some bI)
    (hfull : bpre0.bind (fun _ => some (bI.mapS SymState.pop)) = some bfull)
    {T : Tree} (hT : brTree fn (argFacts ws 0) (bfull.mapS SymState.pop) = some T)
    (args : List Nat) (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hclean : argsClean ws args = true)
    (hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes args) = .ok (args.map .word)) :
    ∃ τ : Val, τ.store = slotValue σ ∧
      ((τ = ⟨args, slotValue σ, solHash, callerWord⟩ ∧
          ¬ bothGo bpre0 bpre ⟨args, slotValue σ, solHash, callerWord⟩) ∨
        bothGo bpre0 bpre ⟨args, slotValue σ, solHash, callerWord⟩ ∧ ∃ g : Nat → Nat,
          (∀ j, g j < Generic.wordSize) ∧
          τ = wd.at_ { envOf c.core with facts := argFacts ws 0 } ⟨args, slotValue σ, solHash, callerWord⟩ g ∧
          IterP { envOf c.core with facts := argFacts ws 0 } wd I ⟨args, slotValue σ, solHash, callerWord⟩ τ ∧
          wd.c.eval τ = 0) ∧
      runtimeRun (n + 3) c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
        some (T.eval τ).obs := by
  set E : EraseEnv := { envOf c.core with facts := argFacts ws 0 } with hE
  set ρ : Val := ⟨args, slotValue σ, solHash, callerWord⟩ with hρ
  have hK0 : (argFacts ws 0).Hold ρ := argFacts_hold ρ hargs ws 0 (by simpa using hclean)
  have hKb : factsBelow (wd.base E) E.facts = true := by
    have h := hchk
    simp only [checkA, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  unfold runtimeRun runtimeResult?
  simp only [Dirty.bytes_calldata]
  have hwT := widthsOf_T hw
  refine (abi_cleanA
    (A := fun τ => (τ = ρ ∧ ¬ bothGo bpre0 bpre ρ) ∨ bothGo bpre0 bpre ρ ∧
      ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧ τ = wd.at_ E ρ g ∧ IterP E wd I ρ τ ∧
        wd.c.eval τ = 0)
    hsel hfind hwT.1 (retBinding_of_word hret) (n + 3) _ callerAddress (getD_storage_empty σ) rfl
    (.lit callerWord) hlen hargs hK0 rfl (tagsOk_of_words (words_of_widths hw hret))
    (by rw [tyVals_params hw hlen]; exact hdec) hT ?_ _ rfl).2
  intro rt hrel
  obtain ⟨r, hr, hend⟩ := bodyRunsN ho.iter hk hchk hf0 hf hbody hpre0 hends0 hpre hends hpost ρ _ rt hrel
  rcases hend with ⟨hne, hl⟩ | ⟨hS0, hne, hl⟩ | ⟨hS0, hS, g, hg, hIt, hc, hl⟩
  · refine ⟨ρ, rfl, hK0, Or.inl ⟨rfl, fun ⟨⟨S, h⟩, _⟩ => hne S h⟩, r, hr, ?_⟩
    rw [Br.eval_mapS, bind_eval_stop hfull hne, ← Br.eval_mapS]
    exact hl
  · obtain ⟨S0', hS0'⟩ := hS0
    refine ⟨ρ, rfl, hK0, Or.inl ⟨rfl, fun ⟨_, ⟨S, h⟩⟩ => hne S h⟩, r, hr, ?_⟩
    rw [Br.eval_mapS, bind_eval_go hfull hS0', Br.eval_mapS, bind_eval_stop hI hne, ← Br.eval_mapS,
      ← Br.eval_mapS]
    exact hl
  · obtain ⟨S0', hS0'⟩ := hS0
    obtain ⟨S', hS'⟩ := hS
    have h0τ : bpre0.eval (wd.at_ E ρ g) = .normal S0' := by
      show bpre0.eval (extV ρ (wd.base E) wd.len g) = .normal S0'
      rw [eval_condsBelow ρ (wd.base E) wd.len g hbelow0]
      exact hS0'
    have hτ : bpre.eval (wd.at_ E ρ g) = .normal S' := by
      show bpre.eval (extV ρ (wd.base E) wd.len g) = .normal S'
      rw [eval_condsBelow ρ (wd.base E) wd.len g hbelow]
      exact hS'
    refine ⟨wd.at_ E ρ g, rfl, (hold_extV ρ (wd.base E) wd.len g hKb).mpr hK0,
      Or.inr ⟨⟨⟨S0', hS0'⟩, ⟨S', hS'⟩⟩, g, hg, rfl, hIt, hc⟩, r, hr, ?_⟩
    rw [Br.eval_mapS, bind_eval_go hfull h0τ, Br.eval_mapS, bind_eval_go hI hτ, ← Br.eval_mapS,
      ← Br.eval_mapS]
    exact hl

/-- **The same at the source's own end valuation.** -/
theorem runtime_run_cleanN {c : TypeCheck.CheckedContract} {σ : List (Nat × Nat)} {sel : Nat}
    (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {ws : List Nat}
    (hw : widthsOf fn.params fn.paramAbiCleanups = some ws)
    (hret : fn.returns.all wordBinding = true) {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA { envOf c.core with facts := argFacts ws 0 } wd I μ)
    {n : Nat} {cnd : Source.Expr} {body : Source.Stmt} (hk : wd.k + loopFuel ≤ n)
    (hchk : checkA { envOf c.core with facts := argFacts ws 0 } wd cnd body = true)
    {f0 f : Source.Stmt → SymState → Option Br}
    (hf0 : ∀ ctx s S b, f0 s S = some b →
      StmtRuns { envOf c.core with facts := argFacts ws 0 } (n + 2) ctx s S b)
    (hf : ∀ ctx s S b, f s S = some b →
      StmtRuns { envOf c.core with facts := argFacts ws 0 } (n + 1) ctx s S b)
    {pre0 pre post : List Source.Stmt}
    (hbody : fn.body = .block (pre0 ++ [.block (pre ++ .whileLoop cnd body :: post)]))
    {S0 : SymState} {bpre0 bpre bpost bI bfull : Br}
    (hpre0 : eraseSeq f0 pre0 (initState fn).push = some bpre0) (hends0 : endsAt S0 bpre0 = true)
    (hpre : eraseSeq f pre S0.push = some bpre) (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H { envOf c.core with facts := argFacts ws 0 }) = some bpost)
    (hbelow0 : condsBelow (wd.base { envOf c.core with facts := argFacts ws 0 }) bpre0 = true)
    (hbelow : condsBelow (wd.base { envOf c.core with facts := argFacts ws 0 }) bpre = true)
    (hI : bpre.bind (fun _ => some bpost) = some bI)
    (hfull : bpre0.bind (fun _ => some (bI.mapS SymState.pop)) = some bfull)
    {T : Tree} (hT : brTree fn (argFacts ws 0) (bfull.mapS SymState.pop) = some T)
    (args : List Nat) (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hclean : argsClean ws args = true)
    (hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes args) = .ok (args.map .word)) :
    runtimeRun (n + 3) c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some (T.eval (srcVal { envOf c.core with facts := argFacts ws 0 } wd (bothGo bpre0 bpre)
        ⟨args, slotValue σ, solHash, callerWord⟩)).obs := by
  obtain ⟨τ, _, hA, hrun⟩ := runtime_run_cleanN' hsel hfind hw hret ho hk hchk hf0 hf hbody hpre0
    hends0 hpre hends hpost hbelow0 hbelow hI hfull hT args hlen hargs hclean hdec
  rw [hrun]
  rcases hA with ⟨rfl, hng⟩ | ⟨hg, g, _, rfl, ⟨_, k, hk', hprev⟩, hc⟩
  · rw [srcVal_neg hng]
  · rw [srcVal_pos hg, srcExit_eq (hk' ▸ hc) hprev, ← hk']

/-- info: 'Verify.LoopSource.Multi.runtime_run_cleanN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runtime_run_cleanN

/-! ## Prefixes that are single normal leaves -/

/-- Prefixes that are single normal leaves always reach the loop. -/
theorem bothGo_leaves {S0 S1 : SymState} (ρ : Val) :
    bothGo (.leaf (.normal S0)) (.leaf (.normal S1)) ρ :=
  ⟨⟨S0, rfl⟩, ⟨S1, rfl⟩⟩

/-- With such prefixes the source's end valuation is the loop's own exit. -/
theorem srcVal_leaves {E : EraseEnv} {wd : WhileData} {S0 S1 : SymState} (ρ : Val) :
    srcVal E wd (bothGo (.leaf (.normal S0)) (.leaf (.normal S1))) ρ = srcExit E wd ρ :=
  srcVal_pos (bothGo_leaves ρ)

/-- The source's end valuation for prefixes that always reach the loop is the one for `fun _ => True`. -/
theorem srcVal_leaves_true {E : EraseEnv} {wd : WhileData} {S0 S1 : SymState} :
    srcVal E wd (bothGo (.leaf (.normal S0)) (.leaf (.normal S1))) = srcVal E wd (fun _ => True) := by
  funext ρ
  rw [srcVal_leaves, srcVal_pos trivial]

end Verify.LoopSource.Multi
