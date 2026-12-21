import Certify.Translation.Transitions
import Verify.LoopSource.Multi.EraseA

/-!
# A loop inside an arbitrary nest of lexical blocks

A hint points to a statement in each scope. Rebuild the path from the
function, not the hint. Every prefix must erase to a single normal state,
the statement at the end of the path has to be the checked loop, and the
code after it is interpreted in the loop's exit valuation. Non-normal
ends bypass the suffix, just as in the source interpreter.
-/

namespace Certify.Translation.Paired
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop Verify.LoopSource.Invariant Verify.LoopSource.Multi

variable {E : EraseEnv} {w : WhileData} {ρ τ : Val} {n : Nat} {S : SymState}
  {s : Stmt} {ss : List Stmt} {b : Br} {ctx : Context}

def blockAt (E : EraseEnv) (w : WhileData) :
    List Nat → Nat → Stmt → SymState → Option Br
  | [], n + 1, .whileLoop c body, S =>
    if S = w.S1 ∧ w.k + loopFuel ≤ n then
      (matchesLoop E w c body none).map (atExit E w)
    else none
  | [], n + 1, .forLoop init c post body, S =>
    if eraseStepA E n init S.push = some (.leaf (.normal w.S1)) ∧
        w.k + loopFuel ≤ n then
      (matchesLoop E w c body (some post)).map fun tree => (atExit E w tree).mapS SymState.pop
    else none
  | i :: rest, n + 1, .block ss, S => do
    let child :: suffix := ss.drop i | none
    let .leaf (.normal a) ← eraseSeq (eraseStepA E n) (ss.take i) S.push | none
    let mid ← blockAt E w rest n child a
    let result ← mid.bind (eraseSeq (eraseStepA E n) suffix)
    return result.mapS SymState.pop
  | _, _, _, _ => none

private theorem suffix {r : Result} {rt : Runtime} {mid : Br}
    (run : Stmt.eval n E.tbl ctx rt s = .done (.ok r))
    (hit : LeafRel τ E ctx r (mid.eval τ))
    (post : mid.bind (eraseSeq (eraseStepA E n) ss) = some b) :
    ∃ z, Stmt.evalList n E.tbl ctx rt (s :: ss) = .done (.ok z) ∧ LeafRel τ E ctx z (b.eval τ) := by
  have hb := Br.bind_eval τ post
  revert hit hb
  cases mid.eval τ with
  | normal S' =>
    rintro hit ⟨branch, check, he⟩
    cases r <;> simp only [LeafRel] at hit
    rw [evalList_cons_normal run, he]
    exact runs_seq (runs_eraseStepA E ctx n) ss S' branch check _ _ hit
  | returned _ _ _ =>
    intro hit he
    cases r <;> simp only [LeafRel] at hit
    exact ⟨_, evalList_cons_stop run (fun _ h => by cases h), by rw [he]; exact hit⟩
  | reverted f =>
    intro hit he
    cases f <;> cases r <;> simp only [LeafRel] at hit
    all_goals exact ⟨_, evalList_cons_stop run (fun _ h => by cases h), by rw [he]; exact hit⟩
  | raised _ =>
    intro hit he
    cases r <;> simp only [LeafRel] at hit
    exact ⟨_, evalList_cons_stop run (fun _ h => by cases h), by rw [he]; exact hit⟩

theorem blockAt_sound (path : List Nat) (trace : Trail E w (start E w ρ) Generic.wordSize τ)
    (check : blockAt E w path n s S = some b) (rt : Runtime) (rel : StmtRel ρ E ctx rt S) :
    ∃ r, Stmt.eval n E.tbl ctx rt s = .done (.ok r) ∧ LeafRel τ E ctx r (b.eval τ) := by
  induction path generalizing n s S b rt with
  | nil =>
    unfold blockAt at check
    split at check <;> try contradiction
    · split at check
      · rename_i h
        obtain ⟨rfl, bound⟩ := h
        obtain ⟨tree, ok, rfl⟩ := Option.map_eq_some_iff.mp check
        exact whileExec trace ok bound rel
      · contradiction
    · split at check
      · rename_i h
        obtain ⟨init, bound⟩ := h
        obtain ⟨tree, ok, rfl⟩ := Option.map_eq_some_iff.mp check
        exact forExec trace ok init bound rel
      · contradiction
  | cons i rest ih =>
    unfold blockAt at check
    split at check <;> try contradiction
    rename_i j path k children eq
    cases eq
    have join := List.take_append_drop i children
    cases hdrop : children.drop i with
    | nil => simp [hdrop] at check
    | cons child tail =>
      rw [hdrop] at check join
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at check
      obtain ⟨pref, hp, hrest⟩ := check
      split at hrest <;> try contradiction
      rename_i a
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hrest
      obtain ⟨mid, hm, result, hresult, rfl⟩ := hrest
      have follow : ∀ rt', StmtRel ρ E ctx rt' a →
          ∃ r, Stmt.evalList k E.tbl ctx rt' (child :: tail) = .done (.ok r) ∧
            LeafRel τ E ctx r (result.eval τ) := by
        intro rt' hrel
        obtain ⟨_, ran, hit⟩ := ih hm rt' hrel
        exact suffix ran hit hresult
      obtain ⟨r, run, hit⟩ := runs_prefix (runs_eraseStepA E ctx k)
        follow _ _ _ _ hp (by simp [Br.eval]) rel.pushScope
      rw [join] at run
      refine ⟨_, eval_block_of run, ?_⟩
      rw [Br.eval_mapS]
      exact LeafRel.popScope ((hit.resolve_left fun h => h.1 _ rfl).2)

/-- info: 'Certify.Translation.Paired.blockAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blockAt_sound
end Certify.Translation.Paired
