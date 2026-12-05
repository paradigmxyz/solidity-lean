import Certify.Tests.Statement.FinalNeg

/-! # The final-neg test counts only what its tools decided

`statement-final-neg` counted any failure of the checker process as a refusal (one that could not
start, or crashed), skipped the kernel replay when the checker listed none of the variant's modules,
and counted a refusal of a variant that must check (the macro, a declared vacuity) as a pass. Here
every variant of a certified run is driven through `mainWith` with stand-in processes: compiling
and replaying succeed, the statement's record is below the strongest status, and the checker does
one of four things:

* it cannot start: every variant is an error of the test, none a refusal;
* it passes every variant but lists none of its modules: the replay has nothing to check, an error;
* it refuses every variant with one refusal (the final's type, on `final`), the two that must check
  among them: those two are errors, and so is every variant that refusal is not made for (all but
  the alias of the statement's name);
* the control: it refuses each variant made for a checker refusal at its first such site (that
  check's message, on that declaration), passing the rest with their statement and final listed:
  those it refused count, and the rest, which nothing refused, are accepted.

The refusals each tool writes for a site (`refusalText`: a `lean` stage's error with the record its
run logs, `stageRecord`; check-final's result with its record, `checkerLine`; `leanchecker`'s whole
refusal, `replayRefusal`) are the stand-ins the other final-neg tests use. -/

open Lean Certify.Statement Certify.Statement.FinalNeg

namespace Certify.Tests.Statement.FinalNegGates

structure VariantResult where
  variant : String
  refused_by : String
  deriving FromJson

structure RunResult where
  ok : Bool
  failed : Nat
  variants : Array VariantResult
  deriving FromJson

def config : String :=
  "{\"name\": \"fnx\", \"contract\": \"C\", \"hex\": \"60806040\", \"shape\": {\"kind\": \"certified\", " ++
  "\"proof_module\": \"fnx.Proofs\", \"proof\": \"fnx_proof\", \"gas\": \"fun _ => 7\"}}"

/-- Stand-in processes: the checker's answer for each variant (by its label and overlay) from
`checker`; every other process succeeds, the statement's record below the strongest status. -/
def harness (pkg : System.FilePath) (checker : String → String → UInt32 × String) : Harness where
  pkgLib := pkg
  run cmd args env := do
    let lp := ((env.find? (·.1 == "LEAN_PATH")).bind (·.2)).getD ""
    let olean := (lp.splitOn ":").headD ""
    let label := ((System.FilePath.mk olean).parent.bind (·.fileName)).getD ""
    if cmd == "lean" && args[0]? == some "--run" then
      if args[1]? == some "DumpRun.lean" then
        IO.FS.writeFile args[3]! "{\"records\": [{\"record\": {\"strongest\": false}}]}"
        return (0, "")
      return checker label olean
    return (0, "")

/-- The modules check-final's result lists for a variant's overlay OLEAN: its statement and final,
for the kernel replay. -/
def rows (olean : String) : Json :=
  let row (m p : String) : Json := Json.mkObj [("module", m), ("path", s!"{olean}/fnx/{p}.olean"),
    ("kind", "replay"), ("imports", Json.arr #[])]
  Json.arr #[row "fnx.Statement" "Statement", row "fnx.Final" "Final"]

/-- check-final's result (the one JSON object it prints) passing a variant, listing ROWS. -/
def passResult (rows : Json := Json.arr #[]) : String :=
  (Json.mkObj [("ok", true), ("command", "check-final"), ("theorem", "Certified.fnx.Final.final"),
    ("message", "Certified.fnx.Final.final : Certified.fnx.Final.Statement"), ("modules", rows)]).compress

/-- check-final passing a variant with its statement and final listed for the replay. -/
def listed (olean : String) : String := passResult (rows olean)

/-- The toolchain's two messages for @@theorem t : 1 = 2 := rfl@@ in FILE, whole. -/
def mismatch (file : String) : String :=
  s!"{file}:1:0: error: Not a definitional equality: the left-hand side\n  1\nis not definitionally " ++
  s!"equal to the right-hand side\n  2\n{file}:1:21: error: Type mismatch\n  rfl\nhas type\n  ?m.8 = ?m.8\n" ++
  "but is expected to have type\n  1 = 2"

/-- What check-final says of a refusal at a checker SITE (its @@error@@), in its words for the check. -/
def checkerMessage (s : Site) : String :=
  match s.check with
  | .freshByteGate =>
    "fresh-byte gate: Certified.fnx.Final.runtimeBytes (4 bytes) is not the 4 bytes this run emitted"
  | .statementForm =>
    "statement form: the statement's first conjunct is not an equality of a List Nat with Certified.fnx.Final.runtimeBytes"
  | .axiomAudit => s!"{s.decl} depends on axioms beyond propext, Classical.choice and Quot.sound: [sorryAx]"
  | .kernelReplay =>
    s!"the kernel refuses {s.decl} again: (kernel) declaration type mismatch, '{s.decl}' has type\n  True\nbut it is expected to have type\n  False"
  | .nonvacuity .nonvacuityMissing =>
    "nonvacuity: no theorem Certified.fnx.Final.satisfiable proves Certified.fnx.Final.Satisfiable: the headline is refused without its companion"
  | .nonvacuity _ =>
    "nonvacuity: Certified.fnx.Final.satisfiable depends on axioms beyond propext, Classical.choice and Quot.sound: [sorryAx]"
  | .foreignName =>
    s!"{s.decl} is declared under the statement's namespace by a module other than the statement's and the final theorem's"
  | .finalType => s!"the type of {s.decl} is not exactly Certified.fnx.Final.Statement: True"
  | _ => "the statement's environment does not load"

/-- check-final's result refusing with MESSAGE, its refusal record CHECK on DECL (as @@CheckFinal.check@@
writes it: @@Certify.Statement.Refusal@@). -/
def checkerResult (c : Check) (d : Name) (message : String) : String :=
  (Json.mkObj [("ok", false), ("command", "check-final"), ("error", message), ("class", c.cls.name),
    ("refusal", toJson (RefusalEntry.of d c)), ("theorem", "Certified.fnx.Final.final")]).compress

/-- check-final's result refusing at a checker SITE. -/
def checkerLine (s : Site) : String := checkerResult s.check s.decl (checkerMessage s)

/-- The refusal record a @@lean@@ stage's run logs in FILE (@@Certify.Statement.Refusal@@): STAGE and
ERRORS, each a check on a declaration, as one error of the module. -/
def stageRecord (stage : Stage) (errors : Array (Check × Name)) (file : String) : String :=
  let r : StageRefusal := { stage_refusal := stage.id, errors := errors.map fun (c, d) => RefusalEntry.of d c }
  s!"{file}:5:0: error: " ++ (toJson r).compress

/-- The one error of a stage's run at SITE, as @@lean@@ prints it in FILE (no check named: the record
does that). -/
def stageError (s : Site) (file : String) : String :=
  match s.stage, s.check with
  | .statement, .generator => s!"{file}:3:0: error: " ++ (Json.mkObj [("message",
      "shape.json: allowed is trivially true ('fun _ _ => True'): it must reject something, or vacuity must say why it does not"),
      ("ok", false), ("refused", "statement")]).compress
  | .statement, .bytecodeDecide => s!"{file}:3:0: error: Tactic @@decide@@ proved that the proposition\n" ++
      "  Certified.fnx.Final.code.data.toList.map (·.toNat) = Certified.fnx.Final.runtimeBytes\nis false"
  | .final, .proof => s!"{file}:4:0: error: Type mismatch\n  rfl\nhas type\n  ?m.8 = ?m.8\nbut is expected to have type\n  Certified.fnx.Final.Statement"
  | .final, c => s!"{file}:4:0: error: " ++ (Json.mkObj [("ok", false), ("kind", (c.clsField.getD "")),
      ("message", "certify_final: no theorem Certified.fnx.Final.satisfiable proves Certified.fnx.Final.Satisfiable")]).compress
  | .companion, .nonvacuity .nonvacuityMissing =>
    s!"{file}:4:0: error: the witnesses do not close Certified.fnx.Final.Satisfiable: certify_sat: the witnesses do not close the instance"
  | .companion, _ =>
    s!"{file}:4:0: error: Certified.fnx.Final.Satisfiable is not the instance of the hypotheses of Certified.fnx.Final.Statement, which is True"
  | _, _ => s!"{file}:3:0: error: no refusal of this check at this stage"

/-- @@leanchecker@@'s refusal of DECL in the module M, as the toolchain's writes it (Lean 4.35), whole. -/
def replayRefusal (m : String) (decl : Name) : String :=
  s!"leanchecker found a problem in {m}\nuncaught exception: while replaying declaration '{decl}':\n" ++
  s!"(kernel) declaration type mismatch, '{decl}' has type\n  True\nbut it is expected to have type\n  False\n"

/-- A refusal at SITE as the tool there writes it (FILE: the module file @@lean@@ compiles; the
checker's and @@leanchecker@@'s ignore it): for a @@lean@@ stage, the run's error and its record. -/
def refusalText (s : Site) (file : String) : String :=
  match s.stage with
  | .checker => checkerLine s
  | .replay => replayRefusal "fnx.Final" s.decl
  | st => stageError s file ++ "\n" ++ stageRecord st #[(s.check, s.decl)] file

/-- The control's checker: each variant made for a checker refusal refused at its first such site,
the rest passed with their statement and final listed. -/
def checkerAsExpected (label olean : String) : UInt32 × String :=
  match (intents "fnx" label).find? (·.stage == .checker) with
  | some s => (1, checkerLine s)
  | none => (0, listed olean)

def scenarios : List (String × (String → String → UInt32 × String)) := [
  ("checker cannot start", fun _ _ => (1, "error: file not found: check_final.lean")),
  ("checker lists no module", fun _ _ => (0, passResult)),
  ("checker refuses all", fun _ _ => (1, checkerLine ⟨.checker, .finalType, finalNs "fnx" ++ `final⟩)),
  ("control", checkerAsExpected),
  ("checker refuses stale-byte for its form", fun label olean =>
    if label == "stale-byte" then
      (1, checkerResult .statementForm (finalNs "fnx" ++ `Statement) (checkerMessage ⟨.checker, .statementForm, finalNs "fnx" ++ `Statement⟩))
    else checkerAsExpected label olean)]

def by_ (r : RunResult) (label : String) : String :=
  ((r.variants.find? (·.variant == label)).map (·.refused_by)).getD "absent"

/-- info: checker cannot start: ok false, every variant failed true; stale-byte: error: the checker gave no verdict
checker lists no module: ok false, every variant failed true; hijack-macro: error: the checker did not list the variant's statement and final for the kernel replay
checker refuses all: ok false, failed 13; hijack-macro: error: hijack-macro must check, but the checker refused it (final_type on Certified.fnx.Final.final); vacuous-spec-below-strongest: error: vacuous-spec-below-strongest must check, but the checker refused it (final_type on Certified.fnx.Final.final); hijack-alias: the checker: final_type on Certified.fnx.Final.final; stale-byte: error: the checker refused it with final_type on Certified.fnx.Final.final, not a refusal it is made for
control: ok false, failed 5, accepted [wrong-gas-bound, wrong-post, no-allowed-status, vacuous-spec, vacuous-proof-no-witness]; stale-byte: the checker: fresh_byte_gate on Certified.fnx.Final.runtimeBytes; hijack-names: the checker: foreign_name on Certified.fnx.Final.Shapes.Certified; hijack-skip-kernel: the checker: kernel_replay on NegProof.fake; sorry-proof: the checker: axiom_audit on Certified.fnx.Final.final; hijack-macro: no effect: the final is the real statement, checked (as it must be)
checker refuses stale-byte for its form: ok false, failed 6; stale-byte: error: the checker refused it with statement_form on Certified.fnx.Final.Statement, not a refusal it is made for -/
#guard_msgs in
#eval show IO Unit from do
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile (dir / "config.json") config
    IO.FS.writeFile (dir / "s.imports") "import fnx.Proofs\n"
    IO.FS.writeFile (dir / "f.imports") "import fnx.Proofs\n"
    IO.FS.createDirAll (dir / "pkg" / "fnx")
    for (name, checker) in scenarios do
      let work := dir / "work" / name.replace " " "-"
      let (out, _) ← IO.FS.withIsolatedStreams (mainWith (harness (dir / "pkg") checker)
        [(dir / "config.json").toString, (dir / "s.imports").toString, (dir / "f.imports").toString,
          "check_final.lean", work.toString])
      match Json.parse out >>= fromJson? (α := RunResult) with
      | .error e => IO.println s!"{name}: no result: {e}"
      | .ok r =>
        let all := r.failed == r.variants.size
        let line := match name with
          | "checker cannot start" => s!"ok {r.ok}, every variant failed {all}; stale-byte: {by_ r "stale-byte"}"
          | "checker lists no module" => s!"ok {r.ok}, every variant failed {all}; hijack-macro: {by_ r "hijack-macro"}"
          | "checker refuses stale-byte for its form" => s!"ok {r.ok}, failed {r.failed}; stale-byte: {by_ r "stale-byte"}"
          | "checker refuses all" => s!"ok {r.ok}, failed {r.failed}; hijack-macro: {by_ r "hijack-macro"}; vacuous-spec-below-strongest: {by_ r "vacuous-spec-below-strongest"}; hijack-alias: {by_ r "hijack-alias"}; stale-byte: {by_ r "stale-byte"}"
          | _ =>
            let accepted := (r.variants.filter fun (v : VariantResult) => v.refused_by.startsWith "ACCEPTED").map fun (v : VariantResult) => v.variant
            s!"ok {r.ok}, failed {r.failed}, accepted {accepted.toList}; stale-byte: {by_ r "stale-byte"}; hijack-names: {by_ r "hijack-names"}; hijack-skip-kernel: {by_ r "hijack-skip-kernel"}; sorry-proof: {by_ r "sorry-proof"}; hijack-macro: {by_ r "hijack-macro"}"
        IO.println s!"{name}: {line}"
  finally
    IO.FS.removeDirAll dir

end Certify.Tests.Statement.FinalNegGates
