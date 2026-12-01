import Verify.LoopSource.Multi.BodyA

/-!
# A `while` loop one block down

solar's front end puts a function's own statements in a block inside the body's block, after the
argument cleanups: `fn.body = .block (pre0 ++ [.block (pre ++ whileLoop cnd body :: post)])` (as
`Control.lean`'s `ctlBody`). `bodyRunsA` takes the loop at the body's top level. This module runs the inner
block from any state (`innerRunsA`, `bodyRunsA`'s proof from a state `S` instead of `initState fn`), and the
outer list through `runs_prefix`, so the body runs to one of three ends: the outer prefix's (a revert or a
return before the inner block), the inner prefix's, or the inner block's suffix at an exit valuation.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

/-- **The inner block around a `while` loop runs to one of its erased ends**, from any state `S`. -/
theorem innerRunsA {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA E wd I μ) {n : Nat} {cnd : Expr} {body : Stmt}
    (hk : wd.k + loopFuel ≤ n) (hchk : checkA E wd cnd body = true)
    {f : Stmt → SymState → Option Br}
    (hf : ∀ ctx s S b, f s S = some b → StmtRuns E (n + 1) ctx s S b)
    {S : SymState} {pre post : List Stmt} {bpre bpost : Br}
    (hpre : eraseSeq f pre S.push = some bpre) (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H E) = some bpost) :
    ∀ ρ ctx rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.eval (n + 2) E.tbl ctx rt (.block (pre ++ .whileLoop cnd body :: post)) =
          .done (.ok r) ∧
        ((∀ S', bpre.eval ρ ≠ .normal S') ∧
            LeafRel ρ E ctx r ((bpre.mapS SymState.pop).eval ρ) ∨
          (∃ S', bpre.eval ρ = .normal S') ∧ ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧
            I ρ (wd.at_ E ρ g) ∧ wd.c.eval (wd.at_ E ρ g) = 0 ∧
            LeafRel (wd.at_ E ρ g) E ctx r ((bpost.mapS SymState.pop).eval (wd.at_ E ρ g))) := by
  intro ρ ctx rt hrel
  obtain ⟨r, hr, hend⟩ :=
    runs_list_whileA ho hk hchk (hf ctx) hpre hends hpost hrel.pushScope
  refine ⟨r.mapRuntime Runtime.popScope, eval_block_of hr, ?_⟩
  rcases hend with ⟨hne, hl⟩ | ⟨hS, g, hg, hI, hc, hl⟩
  · exact Or.inl ⟨hne, by rw [Br.eval_mapS]; exact hl.popScope⟩
  · exact Or.inr ⟨hS, g, hg, hI, hc, by rw [Br.eval_mapS]; exact hl.popScope⟩

/-- info: 'Verify.LoopSource.Multi.innerRunsA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms innerRunsA

end Verify.LoopSource.Multi
