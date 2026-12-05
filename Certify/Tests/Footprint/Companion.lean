import Certify.Tests.Footprint.Satisfiable
import Certify.Statement.Companion
import Certify.Audit.Premises

/-! # Non-vacuity of the footprint statements, as check-final checks it

* `TokFlat` and `TokNested` (each under its spec's footprint premise) and `TokPing` (no mapping, no
  premise) each have the companion `satisfiable` of their `Satisfiable` (Satisfiable.lean, a module
  apart), proved by `certify_sat` from the default context and the contract's type check, with the
  three axioms; `NonVacuity.holds` accepts each, and the premise audit, run as check-final runs it
  (no candidates, the companion covering), accepts each statement and sees the footprint premise as
  a witness premise in hypothesis position, covered by the certified shape's `inhabited` field.
* `TokGlobal`, conditional on the refuted `NestedSlotsSeparated [] [1]`, has no companion: no
  instance of it can be built (`certify_sat%` refuses it), `holds` refuses it, and so does the
  premise audit.
* The final proof the statement part generates under the premise checks against the statement from
  the Shape part's `published` and `nonvacuous` of the types `certifiedUnder_of_refines` gives,
  given there as hypotheses (CompanionFinal.lean for `TokFlat`, CompanionFinalNested.lean for
  `TokNested`, each a module of its own: elaborating one run's final proof needs about as much
  memory as this module's imports). The runs of Certify/Tests/Footprint/Run discharge them: a Lean-built
  program of Tok carried through every part, `published` the headline on every one of its
  hypotheses, and check-final accepting each run (Run/Check.lean).
* `TokPing`'s statement digest is the one it had before the footprint route (the same command at
  the branch's base gives it). -/

open Lean Meta Elab Command Certify.Statement

theorem Certified.TokFlat.Final.satisfiable : Certified.TokFlat.Final.Satisfiable := by
  delta Certified.TokFlat.Final.Satisfiable
  certify_sat [SolidCore.Verify.Generic.Context.default_ok, Certify.Tests.Footprint.Tok.contract_ok]

theorem Certified.TokNested.Final.satisfiable : Certified.TokNested.Final.Satisfiable := by
  delta Certified.TokNested.Final.Satisfiable
  certify_sat [SolidCore.Verify.Generic.Context.default_ok, Certify.Tests.Footprint.Tok.contract_ok]

theorem Certified.TokPing.Final.satisfiable : Certified.TokPing.Final.Satisfiable := by
  delta Certified.TokPing.Final.Satisfiable
  certify_sat [SolidCore.Verify.Generic.Context.default_ok, Certify.Tests.Footprint.Tok.contract_ok]

/-- info: def Certified.TokFlat.Final.Satisfiable : Prop :=
((∃ ctx, Certified.TokFlat.Final.spec.Contexts ctx) ∧
    ∃ ctx, Certified.TokFlat.Final.spec.Contexts ctx ∧ ∃ e, e ∈ Certified.TokFlat.Final.spec.entries) ∧
  Certified.TokFlat.Final.spec.Assumed ∧ ∃ ctx, Certified.TokFlat.Final.spec.Contexts ctx -/
#guard_msgs in
#print Certified.TokFlat.Final.Satisfiable

/-! The global premise is refused at non-vacuity: no instance of `TokGlobal` can be built (the refuted
premise is the spec's assumption, and the hypothesis that the assumptions hold, `∀ A ∈
spec.assumptions, A`, is one the instance cannot open), so it has no `Satisfiable`, and
check-final's rule refuses it. The spec's other fields name no premise: the entries' membership
reads only the `entries` field. -/

#eval show MetaM Unit from do
  let some (.defnInfo d) := (← getEnv).find? `Certified.TokGlobal.Final.Statement | throwError "no statement"
  let r ← try
      let i ← Certify.Audit.NonVacuity.instanceOf d.value
      pure (some (toString (← ppExpr i)))
    catch e => do
      let m : String ← e.toMessageData.toString
      for needle in ["a premise inside the hypothesis", "Certified.TokGlobal.Final.spec.assumptions"] do
        unless (m.splitOn needle).length > 1 do throwError "TokGlobal: refused, but not for {needle}: {m}"
      pure none
  if let some i := r then throwError "TokGlobal: an instance was built: {i}"

#eval show MetaM Unit from do
  match ← Certify.Audit.NonVacuity.holds `Certified.TokGlobal.Final with
  | .error ("nonvacuity_missing", _) => pure ()
  | .error (cls, why) => throwError "TokGlobal: refused as {cls}: {why}"
  | .ok _ => throwError "TokGlobal's companion holds"
  let some (.defnInfo d) := (← getEnv).find? `Certified.TokGlobal.Final.Statement | throwError "no statement"
  let (_, err?) ← Certify.Audit.Premises.audit d.value #[]
  unless err?.isSome do throwError "the premise audit accepts TokGlobal"

#eval show MetaM Unit from do
  let env ← getEnv
  for (ns, under) in [(`Certified.TokFlat.Final, true), (`Certified.TokNested.Final, true),
      (`Certified.TokPing.Final, false)] do
    match ← Certify.Audit.NonVacuity.holds ns with
    | .ok _ => pure ()
    | .error (cls, why) => throwError "{ns}: the companion is refused ({cls}): {why}"
    let some (.defnInfo d) := env.find? (ns ++ `Statement) | throwError "{ns}: no statement"
    let (fs, err?) ← Certify.Audit.Premises.audit d.value #[] (covered? := some (ns ++ `satisfiable))
    if let some e := err? then throwError "{ns}: the premise audit refuses: {e}"
    let seen := fs.any fun f => f.premise == ``SolidCore.Spec.ScopedSep && f.position == "hypothesis" &&
      f.covered? == some "the shape's inhabited field" && f.witness? == some (ns ++ `satisfiable)
    unless seen == under do
      throwError "{ns}: the footprint premise as a covered witness premise: {seen}, expected {under}: {fs.map (·.describe)}"

-- TokPing's statement digest: the same at the branch's base (5bd573639), where the same command
-- states it, as here.
run_cmd do
  match statementSha256 (← getEnv) `Certified.TokPing.Final with
  | .ok d => unless d == "0f48269ad6210b392a9f0d2d097fc3c9456718219a042ee9e2d12a9618de5952" do
      throwError "TokPing's statement digest moved: {d}"
  | .error e => throwError e
