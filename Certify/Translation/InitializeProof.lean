import Certify.Translation.InitializeSearch
import Certify.Translation.CounterexampleVC
import Certify.Translation.Proof

/-!
# Kernel proof of the post-creation policy

A successful check binds the preconditions, the computed storage,
the clause and its nontriviality test to the same creation frame.
-/

namespace Certify.Translation.Policy
open Lean Meta SolidCore.Spec

def proveSlots (root : Name) (hashes literal init stored : Expr) : MetaM Expr := do
  let ty := toTypeExpr (List (Nat × Nat))
  viaTables (root ++ `deployed) hashes (mkApp (mkConst ``Option [0]) ty)
    (mkApp2 (mkConst ``initialSlots) literal init) (mkApp2 (mkConst ``Option.some [0]) ty stored)

def proveInitial (root : Name) (hashes literal input spec : Expr)
    (s : Subject) (creation : Option CreationInput) (b : Bundle) : MetaM Expr := do
  let hit := mkConst (root ++ `runtime.final)
  let some witness ← IO.ofExcept (suggestStart s creation b) | do
    let no := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
    return mkApp5 (mkConst ``implicitStart) literal input spec hit no
  let init := creationExpr witness.init
  let ws := toExpr witness.init.words
  let stored := toExpr witness.actual
  let bad := toExpr witness.bad
  let actual ← proveSlots root hashes literal init stored
  let test := mkApp4 (mkConst ``startCheck) spec ws stored bad
  let proved ← byConversion (root ++ `start) (root ++ `start) (mkConst ``Bool)
    test (mkConst ``Bool.true) #[``Counterexample.concrete_eq]
  let start := mkApp5 (mkConst ``beginsOfCheck) spec ws stored bad proved
  return mkApp7 (mkConst ``explicitStart) literal init spec stored hit actual start

end Certify.Translation.Policy
