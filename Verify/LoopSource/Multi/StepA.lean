import Verify.LoopSource.Proof.LoopErased

/-!
# Compound assignments to a local word

`eraseStmt` erases `v op= x` for a storage field and a mapping entry, but not for a local word, so a loop
body such as `s += i` has no erasure (solar-verify's `WhileSum`: the while probe refuses it). This module
gives the local case, by solidity-lean's own `eval_compound` with the target `local x`:

* `Scopes.set_any`: whether `Scopes.set` succeeds does not depend on the word written;
* `compoundVarBr S x o old v cg L'`: the leaf of `x op= v` on a local word `x` holding `old`: the right side's
  guards, the operation's overflow guard and the cleanup's, then `x` holding `old o v`;
* `eval_compoundVar`: SolidCore runs `x op= rhs` (with a `uint b` cleanup) as that leaf.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic

theorem Locals.set_any : ∀ {L L' : Locals} {x : String} {e : WExpr} (e' : WExpr),
    L.set x e = some L' → ∃ L'', L.set x e' = some L''
  | [], _, _, _, _, h => by simp [Locals.set] at h
  | (y, w) :: rest, L', x, e, e', h => by
    simp only [Locals.set] at h ⊢
    split
    · exact ⟨_, rfl⟩
    · rename_i hy
      simp only [hy, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      obtain ⟨r', hr'⟩ := Locals.set_any e' hr
      exact ⟨_, by rw [hr']; rfl⟩

theorem Scopes.set_any : ∀ {sc sc' : Scopes} {x : String} {e : WExpr} (e' : WExpr),
    Scopes.set sc x e = some sc' → ∃ sc'', Scopes.set sc x e' = some sc''
  | [], _, _, _, _, h => by simp [Scopes.set] at h
  | L :: rest, sc', x, e, e', h => by
    simp only [Scopes.set] at h ⊢
    cases hL : L.set x e with
    | some L1 =>
      obtain ⟨L2, hL2⟩ := Locals.set_any e' hL
      exact ⟨_, by rw [hL2]⟩
    | none =>
      rw [hL] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      cases hL' : L.set x e' with
      | some L2 =>
        exact absurd hL (by obtain ⟨_, h⟩ := Locals.set_any e hL'; rw [h]; simp)
      | none =>
        obtain ⟨r', hr'⟩ := Scopes.set_any e' hr
        exact ⟨_, by rw [hr']; rfl⟩

/-- The scopes after writing `w` to the local word `x`, or the old ones when `x` is not a local word. -/
def setOr (S : SymState) (x : String) (w : WExpr) : Scopes := (S.setW x w).getD S.scopes

/-- The leaf of `x op= v` on a local word: the guards, then `x` holding `old o v`. -/
def compoundVarBr (S : SymState) (x : String) (o : BinOp) (old v : WExpr) (gs cg : List WExpr) : Br :=
  guards (gs ++ [] ++ (overflow o old v).toList ++ cg)
    (.leaf (.normal { S with scopes := setOr S x (.bin o old v) }))

/-- **`x op= rhs` on a local word**, with a `uint b` cleanup. -/
theorem eval_compoundVar (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat) {op : BinaryOp} {b : Nat} {x : String} {rhs : Expr}
    {gs cg : List WExpr} {v old : WExpr} {o : BinOp} {L0 : Scopes}
    (hv : eraseExpr E.fields S rhs = some (gs, v)) (ho : binOf op = some o)
    (hcg : cleanupGuard b (.bin o old v) = some cg) (hold : S.word? x = some old)
    (hL : S.setW x old = some L0) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt
        (.exprStmt (.assignment (some op) (some (.uint b)) (.var x) rhs)) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((compoundVarBr S x o old v gs cg).eval ρ) := by
  have hx : rt.lookupLocal? x = some (.word (old.eval ρ)) := hrel.expr.locals x old hold
  have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
  obtain ⟨hxw, hL0⟩ := SymState.setW_spec hL
  have hset : ∀ w : WExpr, S.setW x w = some (setOr S x w) := by
    intro w
    obtain ⟨sc, hsc⟩ := Scopes.set_any w hL0
    have : S.setW x w = some sc := by simp only [SymState.setW, hxw, ↓reduceIte, hsc]
    simp only [setOr, this, Option.getD_some]
  refine eval_compound ρ E ctx rt S hrel n (gi := []) (lv := .local x)
    (wr := fun w => { rt with locals := (setOr S x w).map (frameOfT ρ S.tags) })
    (S' := fun w => { S with scopes := setOr S x w }) hv (fun F hF => ?_) ho hcg ?_ ?_ ?_
  · obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
    simp only [Expr.resolveLValueFuel, hbase, hx, List.any_nil, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp [ResolvedLValue.read, ResolvedLValue.readRaw, hx, Runtime.derefMemoryValue, bind,
      Except.bind]
  · intro w
    obtain ⟨_, hsw⟩ := SymState.setW_spec (hset w)
    simp [ResolvedLValue.write, assignLocal_word hrel.frames hxw hsw]
  · intro w
    exact { hrel with frames := rfl }

/-- info: 'Verify.LoopSource.Multi.eval_compoundVar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_compoundVar

end Verify.LoopSource.Multi
