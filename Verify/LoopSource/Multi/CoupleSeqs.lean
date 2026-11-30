import Verify.LoopSource.Multi.Couple
import Verify.LoopSource.Multi.SeqsA
import Verify.LoopSource.Equiv.Seq

/-!
# The coupled MIR leaves' obligations as sequents: substitution

`oblF_coupled` (`Couple.lean`) states its premises at the source header valuation `toSrcθ E wd n θ σ`, the
call's words with `θ`'s words over the MIR header valuation `σ` above them. When the source header starts
right after the call's words (`wd.base E = n`), a source word or tree at that valuation is the word or
tree with its fresh words replaced by `θ`, at `σ` itself, so every premise is a sequent over the MIR
header valuation, of the forms `Inv.Seq` already decides:

* `instT`: a tree with its fresh words replaced (`instW` on its conditions, bytes, writes and logs), and
  `eval_instT`: its value at `ρ` is the tree's at `extV ρ base len (θ · ρ)`;
* `extV_trunc`: extending a valuation above its first `n` words does not read the words above `n`, so
  `toSrcθ` is `extV` of `σ` itself;
* `eval_toSrcθ`, `holds_toSrcθ`, `tree_toSrcθ`: words, formulas and trees at `toSrcθ σ` are their `θ`-instances
  at `σ`.

The sequent builders and their soundness into `oblF_coupled`'s premises build on these.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant Verify.LoopSource.Equiv
open Verify.LoopSource.Equiv.Inv (F Seq)

/-- A tree with its fresh words `.arg (base + j)`, `j < len`, replaced by `θ j`. -/
def instT (base len : Nat) (θ : Nat → WExpr) : Tree → Tree
  | .halt ok out ws ls =>
    .halt ok (out.map (instO base len θ)) (instWs base len θ ws) (ls.map (instLog base len θ))
  | .ite c t e => .ite (instW base len θ c) (instT base len θ t) (instT base len θ e)

theorem eval_instT (ρ : Val) (base len : Nat) (θ : Nat → WExpr) :
    ∀ T : Tree, (instT base len θ T).eval ρ = T.eval (extV ρ base len fun j => (θ j).eval ρ)
  | .halt ok out ws ls => by
    simp only [instT, Tree.eval, List.map_map]
    have ho : (OByte.eval ρ ∘ instO base len θ) = OByte.eval (extV ρ base len fun j => (θ j).eval ρ) :=
      funext fun o => eval_instO ρ base len θ o
    have hl : (Log.eval ρ ∘ instLog base len θ) = Log.eval (extV ρ base len fun j => (θ j).eval ρ) :=
      funext fun l => logEval_inst ρ base len θ l
    have hw : Writes.store ρ (instWs base len θ ws) =
        Writes.store (extV ρ base len fun j => (θ j).eval ρ) ws :=
      funext fun k => store_instWs ρ base len θ k ws
    rw [ho, hl, hw]
    rfl
  | .ite c t e => by
    simp only [instT, Tree.eval, eval_instW, eval_instT ρ base len θ t, eval_instT ρ base len θ e]

/-- Extending above the first `n` words reads only those words of the valuation. -/
theorem extV_trunc (σ : Val) (n len : Nat) (f : Nat → Nat) :
    extV (trunc n σ) n len f = extV σ n len f := by
  have h : (List.range n).map (fun i => (List.take n σ.args).getD i 0) =
      (List.range n).map (fun i => σ.args.getD i 0) := by
    apply List.map_congr_left
    intro i hi
    have hi' : i < n := List.mem_range.mp hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ite_true]
  simp only [extV, trunc, h]

theorem toSrcθ_eq {E : EraseEnv} {wd : WhileData} {n : Nat} (hb : wd.base E = n) (θ : Nat → WExpr)
    (σ : Val) : toSrcθ E wd n θ σ = extV σ n wd.len fun j => (θ j).eval σ := by
  simp only [toSrcθ, WhileData.at_, hb, extV_trunc]

/-- A source word at the coupled valuation is its `θ`-instance at the MIR header valuation. -/
theorem eval_toSrcθ {E : EraseEnv} {wd : WhileData} {n : Nat} (hb : wd.base E = n)
    (θ : Nat → WExpr) (σ : Val) (w : WExpr) :
    w.eval (toSrcθ E wd n θ σ) = (instW n wd.len θ w).eval σ := by
  rw [toSrcθ_eq hb, eval_instW]

/-- A source formula at the coupled valuation is its `θ`-instance at the MIR header valuation. -/
theorem holds_toSrcθ {E : EraseEnv} {wd : WhileData} {n : Nat} (hb : wd.base E = n)
    (θ : Nat → WExpr) (σ : Val) (g : F) :
    g.Holds (toSrcθ E wd n θ σ) ↔ (instF n wd.len θ g).Holds σ := by
  rw [toSrcθ_eq hb, holds_instF]

/-- A source tree at the coupled valuation is its `θ`-instance at the MIR header valuation. -/
theorem tree_toSrcθ {E : EraseEnv} {wd : WhileData} {n : Nat} (hb : wd.base E = n)
    (θ : Nat → WExpr) (σ : Val) (T : Tree) :
    T.eval (toSrcθ E wd n θ σ) = (instT n wd.len θ T).eval σ := by
  rw [toSrcθ_eq hb, eval_instT]

/-- info: 'Verify.LoopSource.Multi.tree_toSrcθ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tree_toSrcθ

end Verify.LoopSource.Multi
