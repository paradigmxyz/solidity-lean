import Verify.LoopSource.Multi.CallA

/-!
# The runtime run of a call whose body ends past a `while` loop

`runtime_run_clean` (SolidCore `Generic/LoopRun.lean`) shows a call on clean argument words as its body's
tree at the call valuation, from `BodyRuns`. This module states the same for a body around one `while`
loop that ends at its abstract exit (`bodyRunsA`), through `abi_cleanA`: the call shows the tree `T` of
the body's whole branch at some valuation `τ` that is either the call valuation (the prefix ended the
call: a revert or a return before the loop) or an exit valuation `wd.at_ E ρ g`, where the invariant holds
and the condition is zero.

The whole branch is `bfull`, the prefix's branch with the suffix's after its normal end
(`bpre.bind fun _ => some bpost`), popped as the body's block pops. Its value at an exit valuation is the
suffix's when the prefix's conditions name only words below the header (`condsBelow`, decided on the
branch): those words are the call's at both valuations (`eval_extV_below`), so the prefix takes the
same path to its normal end there.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

/-- Every condition of the branch names only words below `base`. -/
def condsBelow (base : Nat) : Br → Bool
  | .leaf _ => true
  | .ite c t e => belowW base c && condsBelow base t && condsBelow base e

theorem eval_condsBelow (ρ : Val) (base len : Nat) (f : Nat → Nat) :
    ∀ {b : Br}, condsBelow base b = true → b.eval (extV ρ base len f) = b.eval ρ
  | .leaf _, _ => rfl
  | .ite c t e, h => by
    simp only [condsBelow, Bool.and_eq_true] at h
    simp only [Br.eval, eval_extV_below ρ base len f c h.1.1, eval_condsBelow ρ base len f h.1.2,
      eval_condsBelow ρ base len f h.2]

/-- **A call of a function whose body is one block around a `while` loop shows its whole branch's tree**
at the call valuation or at some exit valuation where the invariant holds and the condition is zero. -/
theorem runtime_run_cleanA {c : TypeCheck.CheckedContract} {σ : List (Nat × Nat)} {sel : Nat}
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
    ∃ τ : Val, τ.store = slotValue σ ∧
      ((τ = ⟨args, slotValue σ, solHash, callerWord⟩ ∧
          ∀ S, bpre.eval ⟨args, slotValue σ, solHash, callerWord⟩ ≠ .normal S) ∨
        (∃ S, bpre.eval ⟨args, slotValue σ, solHash, callerWord⟩ = .normal S) ∧ ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧
          τ = wd.at_ { envOf c.core with facts := argFacts ws 0 } ⟨args, slotValue σ, solHash, callerWord⟩ g ∧
          I ⟨args, slotValue σ, solHash, callerWord⟩ τ ∧ wd.c.eval τ = 0) ∧
      runtimeRun (n + 2) c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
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
    (A := fun τ => (τ = ρ ∧ ∀ S, bpre.eval ρ ≠ .normal S) ∨ (∃ S, bpre.eval ρ = .normal S) ∧
      ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧ τ = wd.at_ E ρ g ∧ I ρ τ ∧ wd.c.eval τ = 0)
    hsel hfind hwT.1 (retBinding_of_word hret) (n + 2) _ callerAddress (getD_storage_empty σ) rfl
    (.lit callerWord) hlen hargs hK0 rfl (tagsOk_of_words (words_of_widths hw hret))
    (by rw [tyVals_params hw hlen]; exact hdec) hT ?_ _ rfl).2
  intro rt hrel
  obtain ⟨r, hr, hend⟩ := bodyRunsA ho hk hchk hf hbody hpre hends hpost ρ _ rt hrel
  rcases hend with ⟨hne, hl⟩ | ⟨⟨S, hS⟩, g, hg, hI, hc, hl⟩
  · refine ⟨ρ, rfl, hK0, Or.inl ⟨rfl, hne⟩, r, hr, ?_⟩
    have hbe := Br.bind_eval ρ hfull
    rw [Br.eval_mapS] at hl ⊢
    revert hbe hl
    cases hb0 : bpre.eval ρ with
    | normal S => exact absurd hb0 (hne S)
    | returned _ _ _ => intro hl hbe; rw [hbe]; exact hl
    | reverted _ => intro hl hbe; rw [hbe]; exact hl
    | raised _ => intro hl hbe; rw [hbe]; exact hl
  · refine ⟨wd.at_ E ρ g, rfl, (hold_extV ρ (wd.base E) wd.len g hKb).mpr hK0,
      Or.inr ⟨⟨S, hS⟩, g, hg, rfl, hI, hc⟩, r, hr, ?_⟩
    have hpreτ : bpre.eval (wd.at_ E ρ g) = .normal S := by
      show bpre.eval (extV ρ (wd.base E) wd.len g) = .normal S
      rw [eval_condsBelow ρ (wd.base E) wd.len g hbelow]
      exact hS
    have hbe := Br.bind_eval (wd.at_ E ρ g) hfull
    simp only [hpreτ] at hbe
    obtain ⟨c', hc', hce⟩ := hbe
    simp only [Option.some.injEq] at hc'
    subst hc'
    rw [Br.eval_mapS] at hl ⊢
    rw [hce]
    exact hl

/-- info: 'Verify.LoopSource.Multi.runtime_run_cleanA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runtime_run_cleanA

end Verify.LoopSource.Multi
