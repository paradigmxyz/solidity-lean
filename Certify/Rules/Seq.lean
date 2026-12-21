import Certify.Rules
import Verify.LoopSource.Equiv.Seq

/-!
# `certify_vc`'s generator of loop sequents

A loop function's obligations reduce to sequents `Verify.LoopSource.Equiv.Inv.Seq.Valid q`:
`∀ σ, (∀ h ∈ hyps, h.Holds σ) → goal.Holds σ` over words of the call (`WExpr`) and formulas over
them (`F`). `certify_vc` unfolds `Seq.Valid` and the entry's sequent `q` and runs this generator:

1. the word normalizer's two steps (`wordnorm`, Verify/LoopSource/Equiv/Seq.lean): comparison words
   to propositions (`ev_iszero`, `ev_eq`, `ev_lt`, `ev_gt`, `ite01_eq_zero`, `ite01_ne_zero`), then
   the remaining words to natural-number arithmetic mod `2 ^ 256`;
2. the leaves by `omega`, after splitting `if`s when needed (`wordnormW`'s closer, which runs
   `omega` before `trivial`: `trivial`'s `decide` can exceed the recursion depth on a subtraction
   by a literal word, an error `first` does not catch);
3. else the same steps closed by `trivial` first (`wordnorm`'s closer);
4. else `F.Holds` unfolded by `simp`.

This is the cascade the loop generators printed (`first | wordnormW | wordnorm | (intro σ _; simp
[F.Holds])`, `wordnorm` alone first on the erasure route), as one generator: every sequent the
cascade proved, it proves by the same steps.
-/

macro_rules
  | `(tactic| certify_vc_seq) => `(tactic| first
    | (intro σ h
       simp only [List.forall_mem_cons, List.not_mem_nil, Verify.LoopSource.Equiv.Inv.F.Holds,
         Verify.LoopSource.Equiv.Inv.ev_iszero, Verify.LoopSource.Equiv.Inv.ev_eq,
         Verify.LoopSource.Equiv.Inv.ev_lt, Verify.LoopSource.Equiv.Inv.ev_gt,
         Verify.LoopSource.Equiv.Inv.ite01_eq_zero, Verify.LoopSource.Equiv.Inv.ite01_ne_zero,
         Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false, not_not, IsEmpty.forall_iff,
         implies_true, and_true] at h ⊢
       all_goals (simp only [SolidCore.Refinement.Generic.WExpr.eval, SolidCore.Refinement.Generic.BinOp.eval,
         SolidCore.Refinement.Generic.UnOp.eval, SolidCore.Refinement.Generic.wordSize, Nat.reducePow,
         Nat.mod_mod, Verify.LoopSource.Equiv.Inv.one_mod_W, Nat.zero_mod, Nat.zero_add] at h ⊢)
       all_goals (first | omega | (split_ifs at h ⊢ <;> omega)))
    | (intro σ h
       simp only [List.forall_mem_cons, List.not_mem_nil, Verify.LoopSource.Equiv.Inv.F.Holds,
         Verify.LoopSource.Equiv.Inv.ev_iszero, Verify.LoopSource.Equiv.Inv.ev_eq,
         Verify.LoopSource.Equiv.Inv.ev_lt, Verify.LoopSource.Equiv.Inv.ev_gt,
         Verify.LoopSource.Equiv.Inv.ite01_eq_zero, Verify.LoopSource.Equiv.Inv.ite01_ne_zero,
         Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false, not_not, IsEmpty.forall_iff,
         implies_true, and_true] at h ⊢
       all_goals (simp only [SolidCore.Refinement.Generic.WExpr.eval, SolidCore.Refinement.Generic.BinOp.eval,
         SolidCore.Refinement.Generic.UnOp.eval, SolidCore.Refinement.Generic.wordSize, Nat.reducePow,
         Nat.mod_mod, Verify.LoopSource.Equiv.Inv.one_mod_W, Nat.zero_mod, Nat.zero_add] at h ⊢)
       all_goals (first | trivial | omega | (split_ifs at h ⊢ <;> first | trivial | omega)))
    | (intro σ _
       simp [Verify.LoopSource.Equiv.Inv.F.Holds]))
