import Certify.Translation.CounterexampleVC
import Certify.Translation.InitialFailureVC
import Certify.Translation.InitializeProof
import Certify.Translation.SourceProof

/-!
# A checked refutation carries an execution

Both kinds of violation use the same runtime (and optional creation)
theorem as the positive path. Include the observation in the literal
claim and independently pinned replay inputs. Proof search cannot
choose the proposition to be disproved.
-/

namespace Certify.Translation.Violation
open Lean Meta

private structure Refutation where
  witness : Expr
  proof : Expr
  statement : Name
  scope : Name
  withText : Name
  covered : Name

def emit (root runtime : Name) (hashes : Expr) (s : Subject) (x : Option CreationInput)
    (b : SolidCore.Spec.Bundle) (file : Option (List Nat)) (v : Violation) :
    MetaM Unit := withOptions (fun opts => (Elab.async.set opts false).set
      `maxHeartbeats (2500000 : Nat)) do
  let lit := subjectExpr s
  let creation := creationOptionExpr x
  let spec := toExpr b
  let hit := mkConst (runtime ++ `final)
  let check := fun vc => byConversion root (root ++ `violation) (mkConst ``Bool)
    vc (mkConst ``Bool.true) #[``Counterexample.concrete_eq]
  let r : Refutation ← match v with
    | .call t => do
      let w := toExpr t
      let ok ← check (mkApp3 (mkConst ``Counterexample.check) lit spec w)
      let proof := mkApp6 (mkConst ``Counterexample.sound) lit creation spec w hit ok
      pure (Refutation.mk w proof ``Counterexample.Statement ``Counterexample.Scope
        ``Counterexample.withText ``Counterexample.covered)
    | .creation t => do
      let some init := x | throwError "a constructor refutation needs creation evidence"
      let w := toExpr t
      let store ← Policy.proveSlots root hashes lit (creationExpr init) (toExpr t.storage)
      let ok ← check (mkApp3 (mkConst ``InitialFailure.check) spec (toExpr init.words) w)
      let proof := mkApp7 (mkConst ``InitialFailure.sound) lit (creationExpr init) spec w hit store ok
      pure (Refutation.mk w proof ``InitialFailure.Statement ``InitialFailure.Scope
        ``InitialFailure.withText ``InitialFailure.covered)
  let proof ← match file with
    | none => pure r.proof
    | some bs => do
      let bytes := toExpr bs
      let link ← SourceFile.link root hashes bytes lit spec
      pure (mkApp7 (mkConst r.withText) lit creation spec r.witness bytes link r.proof)
  let raw := toExpr file
  SourceFile.publish root `Statement `final
    (mkApp5 (mkConst r.statement) lit creation spec raw r.witness) proof
  SourceFile.publish root `Satisfiable `satisfiable
    (mkApp5 (mkConst r.scope) lit creation spec raw r.witness)
    (mkApp6 (mkConst r.covered) lit creation spec raw r.witness (mkConst (root ++ `final)))

end Certify.Translation.Violation
