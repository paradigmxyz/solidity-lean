import SolidCore.Refinement.Solar.Events.Lowering
import Certify.Tests.SpecConnectRefute
import Certify.SpecConnect.Command

/-!
# A refutation depends on no axiom but the three

The false-ensures `Events` bundle of Certify/Tests/SpecConnectRefute.lean, behind an application that
ignores an axiom: its search proposes the same call, and the refutation's proof reaches the axiom
through the bundle. That refutation checks nothing, so it is not reported refuted (nor added): it is a
proposal that did not check, naming the axiom. The axiom and the bundle are added only while the run
does (`withoutModifyingEnv`), so this module declares no axiom.
-/

open Lean Elab Command Certify.SpecConnect

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
#eval show CommandElabM Unit from withoutModifyingEnv do
  let extra := `Certify.Tests.extraFact
  liftCoreM <| addDecl (.axiomDecl { name := extra, levelParams := [], type := mkConst ``True, isUnsafe := false })
  let B := `Certify.Tests.badEventsAx
  let decl := Declaration.defnDecl
    { name := B, levelParams := [], type := mkConst ``SolidCore.Spec.Bundle,
      value := mkApp (.lam `h (mkConst ``True) (mkConst `Certify.Tests.badEvents) .default) (mkConst extra),
      hints := .abbrev, safety := .safe }
  liftCoreM do addDecl decl; enableRealizationsForConst B; compileDecl decl
  let cfg : Config :=
    { «namespace» := `SolidCore.Refinement.Solar.Events, bundle := B,
      «using» := #[`SolidCore.Refinement.Solar.Events.digest_eq], ghostFixed := true }
  let (_, s) ← (runSpec `Certify.Tests.BadEventsAx cfg).run { log := false }
  unless s.refuted.isEmpty do
    throwError "a refutation that depends on {extra} is reported refuted: {s.refuted}"
  unless s.unchecked.any (fun f => (f.reason.splitOn extra.toString).length > 1) do
    throwError "no proposal names the refutation's extra axiom: {s.unchecked.map (·.reason)}"
  if (← getEnv).contains `Certify.Tests.BadEventsAx.transfer_meets0_refuted then
    throwError "the refutation that depends on {extra} was added"
