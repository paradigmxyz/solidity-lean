import Certify.Translation.Cycles
import Verify.LoopSource.Invariant.Seqs

/-!
# Discharging the source side of a loop by induction

The proposed header, exit expressions, invariant and ranking function are
only data. Compute the obligations from the selected function, including
the guards and ABI cleanups of the ordinary path. Proving the sequents
gives the same source relation consumed by the MIR cut-point proof.
-/

namespace Certify.Translation.Subject
open SolidCore.Solidity SolidCore.Solidity.Source SolidCore.Refinement
open SolidCore.Refinement.Universal SolidCore.Refinement.Generic
open Verify.LoopSource Verify.LoopSource.Equiv

def describeWhile (s : Subject) (k : Key) (wd : Invariant.WhileData)
    (I : List Inv.F) (μ : WExpr) (T : Tree) : Option (List Inv.Seq) := do
  let c ← (TypeCheck.CheckedInput.contract s.unit s.contract).toOption
  let fn ← c.core.findFunctionBySelector? k.1
  let ws ← widthsOfT fn.params fn.paramAbiCleanups
  guard (decide (k.1 < 2 ^ 32) && decide (fn.params.length = k.2) &&
    checkValueFn s.w.blocks c.core s.w.path.first .allSym (keyFn k) &&
    fn.returns.all retBinding && tagsOk fn)
  let K := callerFact :: argFacts ws 0
  let E := { envOf c.core with facts := K }
  let b ← Invariant.eraseWhile E wd s.w.fuel fn.body (initFrom fn)
  let t ← brTreeR fn K b
  guard ((GenObl.loopTree (paramGuards ws 0 t)).beq T)
  Invariant.whileSeqs E wd I μ

theorem sourceAt_while (s : Subject) (k : Key) (wd : Invariant.WhileData)
    (I : List Inv.F) (μ : WExpr) (T : Tree) (ss : List Inv.Seq)
    (ok : s.describeWhile k wd I μ T = some ss) (valid : ∀ q ∈ ss, q.Valid) :
    s.SourceAt k T := by
  intro c decl
  unfold describeWhile at ok
  simp only [decl, Except.toOption, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, guard, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨fn, hf, ws, hw, _, g, b, hb, t, ht, _, same, seqs⟩ := ok
  split at g <;> try contradiction
  rename_i hg
  obtain ⟨⟨⟨⟨hs, hn⟩, paid⟩, hret⟩, tags⟩ := hg
  split at same <;> try contradiction
  rename_i heq
  have ho := Invariant.obl_of_whileSeqs seqs valid
  exact ⟨fn, paramGuards ws 0 t, hf, hs, hn, paid, ⟨ws, b, t, hw, hret, tags,
    (fun ctx => Invariant.runs_eraseWhile ho ctx _ _ _ _ hb), ht, rfl⟩, Tree.eq_of_beq heq⟩

end Certify.Translation.Subject

/-- info: 'Certify.Translation.Subject.sourceAt_while' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Certify.Translation.Subject.sourceAt_while
