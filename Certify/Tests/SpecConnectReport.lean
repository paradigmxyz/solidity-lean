import Certify.SpecConnect.Part
import Certify.Tests.SpecConnectRefute

/-!
# The spec connection's report, and an imported spec module against its document

The report of a run with a refutation (the false-ensures `Events` bundle of
Certify/Tests/SpecConnectRefute.lean) names the refutation's declaration, which exists, with its
statement and axioms. Then `importedMismatch?`: an imported bundle with its constants beside it
agrees with a document only when the document states exactly those constants, with their values.
Then the one rule that binds a bundle on both paths (`bindContractExport`): a bundle not defined is
defined from the document with exactly the constants it states, and then binds as imported; beside
any of the five constants already defined, whether the document states it or says it is absent, it
is refused and nothing is defined.
-/

open Lean Elab Command Certify.Schema Certify.SpecConnect

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
#eval show CommandElabM Unit from do
  let cfg : Config :=
    { «namespace» := `SolidCore.Refinement.Solar.Events, bundle := `Certify.Tests.badEvents,
      «using» := #[`SolidCore.Refinement.Solar.Events.digest_eq], ghostFixed := true }
  let mod := `Certify.Tests.BadEventsReport
  let (_, s) ← (runSpec mod cfg).run { log := false }
  let ts := (← reportOf mod s).filter (·.status == .refuted)
  unless ts.size == 1 do throwError "expected one refutation, got {ts.map (·.name)}"
  for t in ts do
    unless t.name == "Certify.Tests.BadEventsReport.transfer_meets0_refuted" && (← getEnv).contains t.name.toName do
      throwError "the report names {t.name}"
    unless t.axioms == #["propext", "Classical.choice", "Quot.sound"] && t.statement.isSome do
      throwError "the report gives {t.name} the axioms {t.axioms} and the statement {t.statement}"

namespace Certify.Tests.Imported
open SolidCore.Spec

/-- An imported bundle. -/
def B : Bundle := Certify.Tests.badEvents

/-- The constructor spec beside it, whose ensures clause is `1`. -/
def B_ctor : List SpecFn × Nat × List Ty × List SolidCore.Spec.Term × List SolidCore.Spec.Term ×
    List SolidCore.Spec.Term := ([], 0, [], [], [.lit 1], [])

/-- The document's export of `B`, with the constructor spec whose ensures clause is `e` (`none`: no
constructor spec), why not, and the constructor's ghost assignments. -/
def exportOf (e : Option Int) (refused : Option String := none) (ctorSets : Option (List GhostSet) := none)
    (b : Bundle := Certify.Tests.badEvents) : ContractExport :=
  { name := "Events", bundle := b, ghostSets := none, ghostRefused := [],
    ctor := e.map fun v => ([], 0, [], [], [.lit v], []), ctorRefused := refused, ctorGhostSets := ctorSets }

end Certify.Tests.Imported

open Certify.Tests.Imported in
#eval show MetaM Unit from do
  let B := `Certify.Tests.Imported.B
  let cases : List (String × ContractExport × Option String) := [
    ("the same", exportOf (some 1), none),
    ("another ensures", exportOf (some 0), some "the imported Certify.Tests.Imported.B_ctor is not the spec_export document's"),
    ("no constructor spec", exportOf none,
      some "the imported module defines Certify.Tests.Imported.B_ctor, which the spec_export document does not state"),
    ("a refusal instead", exportOf none (refused := some "no"),
      some "the imported module defines Certify.Tests.Imported.B_ctor, which the spec_export document does not state"),
    ("constructor ghost sets", exportOf (some 1) (ctorSets := some []),
      some "the spec_export document states Certify.Tests.Imported.B_ctorGhostSets, which the imported module does not define"),
    ("another bundle", exportOf (some 1) (b := { Certify.Tests.badEvents with fuel := 1 }),
      some "the spec_export document's bundle is not Certify.Tests.Imported.B")]
  for (what, c, want) in cases do
    let got ← importedMismatch? B c
    unless got == want do throwError "{what}: expected {want}, got {got}"

open Certify.Tests.Imported in
#eval show MetaM Unit from do
  let B := `Certify.Tests.Imported.Fresh
  let all : ContractExport := { exportOf (some 1) (ctorSets := some []) with ghostSets := some [] }
  let cases : List (String × ContractExport) := [("all but the refusal", all),
    ("a refusal only", exportOf none (refused := some "no")), ("none", exportOf none)]
  for (what, c) in cases do
    withoutModifyingEnv do
      let .ok false ← bindContractExport B c | throwError "{what}: the bundle is not defined from the document"
      for (n, v) in companionsOf B c do
        unless (← getEnv).contains n == v.isSome do
          throwError "{what}: {n} is {if v.isSome then "not defined" else "defined"}"
      let .ok true ← bindContractExport B c | throwError "{what}: the defined bundle does not bind as imported"
    for (n, v) in companionsOf B c do
      withoutModifyingEnv do
        let (ty, val) := v.getD (mkConst ``Nat, toExpr (0 : Nat))
        addDef n ty val
        let want := s!"{n} is already defined, but the bundle {B} is not, so the spec_export document cannot define them"
        match ← bindContractExport B c with
        | .error why => unless why == want do throwError "{what}, {n}: {why}"
        | .ok _ => throwError "{what}, {n} ({if v.isSome then "stated" else "absent"}): bound beside it"
        if (← getEnv).contains B then throwError "{what}, {n}: {B} was defined"
