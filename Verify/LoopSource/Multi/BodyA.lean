import Verify.LoopSource.Multi.EraseA

/-!
# A function body around a `while` loop that ends at its abstract exit

The function-level form of `runs_list_whileA` (`EraseA.lean`): a body that is one block
`pre ++ whileLoop cnd body :: post`, from the function's initial state `initState fn`. The block
pushes a scope before `pre` and pops it at every end, so the ends are `bpre`'s and `bpost`'s
popped (`Br.mapS SymState.pop`), as `runs_block` states them.

* `bodyRunsA`: every run of the body ends, at the statement fuel `n + 2`, either at a non-normal
  end of the prefix's erasure at the call valuation, or at the suffix's erasure at some exit
  valuation `wd.at_ E ρ g` where the invariant holds and the condition is zero.
* `bodyRunsA_meets`: a property of the result that both kinds of end imply holds of the run. The
  second premise quantifies over every exit valuation the facts allow, which is what makes the
  abstract exit sound: the run's own exit valuation is one of them.

Nothing here names a contract or assumes anything about the exit words beyond `ExitA`.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

/-- **A function body around one `while` loop runs to one of its erased ends.** -/
theorem bodyRunsA {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA E wd I μ) {n : Nat} {cnd : Expr} {body : Stmt}
    (hk : wd.k + loopFuel ≤ n) (hchk : checkA E wd cnd body = true)
    {f : Stmt → SymState → Option Br}
    (hf : ∀ ctx s S b, f s S = some b → StmtRuns E (n + 1) ctx s S b)
    {fn : FunctionDef} {pre post : List Stmt}
    (hbody : fn.body = .block (pre ++ .whileLoop cnd body :: post)) {bpre bpost : Br}
    (hpre : eraseSeq f pre (initState fn).push = some bpre) (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H E) = some bpost) :
    ∀ ρ ctx rt, StmtRel ρ E ctx rt (initState fn) →
      ∃ r, Stmt.eval (n + 2) E.tbl ctx rt fn.body = .done (.ok r) ∧
        ((∀ S, bpre.eval ρ ≠ .normal S) ∧
            LeafRel ρ E ctx r ((bpre.mapS SymState.pop).eval ρ) ∨
          (∃ S, bpre.eval ρ = .normal S) ∧ ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧ I ρ (wd.at_ E ρ g) ∧
            wd.c.eval (wd.at_ E ρ g) = 0 ∧
            LeafRel (wd.at_ E ρ g) E ctx r ((bpost.mapS SymState.pop).eval (wd.at_ E ρ g))) := by
  intro ρ ctx rt hrel
  obtain ⟨r, hr, hend⟩ :=
    runs_list_whileA ho hk hchk (hf ctx) hpre hends hpost hrel.pushScope
  refine ⟨r.mapRuntime Runtime.popScope, by rw [hbody]; exact eval_block_of hr, ?_⟩
  rcases hend with ⟨hne, hl⟩ | ⟨hS, g, hg, hI, hc, hl⟩
  · exact Or.inl ⟨hne, by rw [Br.eval_mapS]; exact hl.popScope⟩
  · exact Or.inr ⟨hS, g, hg, hI, hc, by rw [Br.eval_mapS]; exact hl.popScope⟩

/-- **A property both kinds of end imply holds of the body's run.** `Qpost` is checked at every exit
valuation the invariant and the zero condition allow. -/
theorem bodyRunsA_meets {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA E wd I μ) {n : Nat} {cnd : Expr} {body : Stmt}
    (hk : wd.k + loopFuel ≤ n) (hchk : checkA E wd cnd body = true)
    {f : Stmt → SymState → Option Br}
    (hf : ∀ ctx s S b, f s S = some b → StmtRuns E (n + 1) ctx s S b)
    {fn : FunctionDef} {pre post : List Stmt}
    (hbody : fn.body = .block (pre ++ .whileLoop cnd body :: post)) {bpre bpost : Br}
    (hpre : eraseSeq f pre (initState fn).push = some bpre) (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H E) = some bpost) {Q : Val → Context → Result → Prop}
    (Qpre : ∀ ρ ctx r, (∀ S, bpre.eval ρ ≠ .normal S) →
      LeafRel ρ E ctx r ((bpre.mapS SymState.pop).eval ρ) → Q ρ ctx r)
    (Qpost : ∀ ρ ctx r (g : Nat → Nat), (∀ j, g j < Generic.wordSize) → I ρ (wd.at_ E ρ g) →
      wd.c.eval (wd.at_ E ρ g) = 0 →
      LeafRel (wd.at_ E ρ g) E ctx r ((bpost.mapS SymState.pop).eval (wd.at_ E ρ g)) → Q ρ ctx r) :
    ∀ ρ ctx rt, StmtRel ρ E ctx rt (initState fn) →
      ∃ r, Stmt.eval (n + 2) E.tbl ctx rt fn.body = .done (.ok r) ∧ Q ρ ctx r := by
  intro ρ ctx rt hrel
  obtain ⟨r, hr, hend⟩ := bodyRunsA ho hk hchk hf hbody hpre hends hpost ρ ctx rt hrel
  refine ⟨r, hr, ?_⟩
  rcases hend with ⟨hne, hl⟩ | ⟨_, g, hg, hI, hc, hl⟩
  · exact Qpre ρ ctx r hne hl
  · exact Qpost ρ ctx r g hg hI hc hl

/-- info: 'Verify.LoopSource.Multi.bodyRunsA_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bodyRunsA_meets

end Verify.LoopSource.Multi
