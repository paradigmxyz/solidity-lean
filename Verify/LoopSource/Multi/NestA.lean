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

/-- A one-statement list runs as its statement. -/
theorem evalList_one {n : Nat} {tbl : FunctionTable} {ctx : Context} {rt : Runtime} {s : Stmt}
    {r : Result} (h : Stmt.eval n tbl ctx rt s = .done (.ok r)) :
    Stmt.evalList n tbl ctx rt [s] = .done (.ok r) := by
  cases r with
  | normal rt' => rw [evalList_cons_normal h, evalList_nil]
  | _ => exact evalList_cons_stop h (fun _ h => by cases h)

/-- **A body with its loop one block down runs to one of three ends**: the outer prefix's (not normal),
the inner prefix's (not normal), or the inner suffix's at an exit valuation. -/
theorem bodyRunsN {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA E wd I μ) {n : Nat} {cnd : Expr} {body : Stmt}
    (hk : wd.k + loopFuel ≤ n) (hchk : checkA E wd cnd body = true)
    {f0 f : Stmt → SymState → Option Br}
    (hf0 : ∀ ctx s S b, f0 s S = some b → StmtRuns E (n + 2) ctx s S b)
    (hf : ∀ ctx s S b, f s S = some b → StmtRuns E (n + 1) ctx s S b)
    {fn : FunctionDef} {pre0 pre post : List Stmt}
    (hbody : fn.body = .block (pre0 ++ [.block (pre ++ .whileLoop cnd body :: post)]))
    {S0 : SymState} {bpre0 bpre bpost : Br}
    (hpre0 : eraseSeq f0 pre0 (initState fn).push = some bpre0) (hends0 : endsAt S0 bpre0 = true)
    (hpre : eraseSeq f pre S0.push = some bpre) (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H E) = some bpost) :
    ∀ ρ ctx rt, StmtRel ρ E ctx rt (initState fn) →
      ∃ r, Stmt.eval (n + 3) E.tbl ctx rt fn.body = .done (.ok r) ∧
        ((∀ S, bpre0.eval ρ ≠ .normal S) ∧ LeafRel ρ E ctx r ((bpre0.mapS SymState.pop).eval ρ) ∨
         (∃ S, bpre0.eval ρ = .normal S) ∧ (∀ S, bpre.eval ρ ≠ .normal S) ∧
           LeafRel ρ E ctx r (((bpre.mapS SymState.pop).mapS SymState.pop).eval ρ) ∨
         (∃ S, bpre0.eval ρ = .normal S) ∧ (∃ S, bpre.eval ρ = .normal S) ∧
           ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧ I ρ (wd.at_ E ρ g) ∧
             wd.c.eval (wd.at_ E ρ g) = 0 ∧
             LeafRel (wd.at_ E ρ g) E ctx r
               (((bpost.mapS SymState.pop).mapS SymState.pop).eval (wd.at_ E ρ g))) := by
  intro ρ ctx rt hrel
  have hinner := innerRunsA ho hk hchk hf hpre hends hpost ρ ctx
  obtain ⟨r, hr, hend⟩ := runs_prefix (hf0 ctx) (S1 := S0)
    (suf := [.block (pre ++ .whileLoop cnd body :: post)]) (ρ := ρ)
    (Q := fun r => ((∀ S', bpre.eval ρ ≠ .normal S') ∧ LeafRel ρ E ctx r ((bpre.mapS SymState.pop).eval ρ)) ∨
      ((∃ S', bpre.eval ρ = .normal S') ∧ ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧
        I ρ (wd.at_ E ρ g) ∧ wd.c.eval (wd.at_ E ρ g) = 0 ∧
        LeafRel (wd.at_ E ρ g) E ctx r ((bpost.mapS SymState.pop).eval (wd.at_ E ρ g))))
    (fun rt0 hrel0 => by
      obtain ⟨r, hr, hq⟩ := hinner rt0 hrel0
      exact ⟨r, evalList_one hr, hq⟩)
    pre0 _ bpre0 rt.pushScope hpre0 (eval_endsAt hends0 ρ) hrel.pushScope
  refine ⟨r.mapRuntime Runtime.popScope, by rw [hbody]; exact eval_block_of hr, ?_⟩
  rcases hend with ⟨hne, hl⟩ | ⟨hS0, (⟨hne, hl⟩ | ⟨hS, g, hg, hI, hc, hl⟩)⟩
  · exact Or.inl ⟨hne, by rw [Br.eval_mapS]; exact hl.popScope⟩
  · exact Or.inr (Or.inl ⟨hS0, hne, by rw [Br.eval_mapS]; exact hl.popScope⟩)
  · exact Or.inr (Or.inr ⟨hS0, hS, g, hg, hI, hc, by rw [Br.eval_mapS]; exact hl.popScope⟩)

/-- info: 'Verify.LoopSource.Multi.bodyRunsN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bodyRunsN

end Verify.LoopSource.Multi
