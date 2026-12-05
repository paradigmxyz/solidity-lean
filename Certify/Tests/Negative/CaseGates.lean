import Certify.Negative.Run

/-! # A negative case credits only this attempt's evidence

`certify negatives` reused a case's directory, read whatever report was there and credited a part
with the role-classed errors of a process that wrote none; a control passed on a worker that exited
0 with no report or a report with no theorem. Each case here gives `judge` (and the report reader
and the directory's preparation) what a run would see:

* a report left by an earlier attempt (it names another request) beside a worker that failed before
  writing this attempt's: not this attempt's report, so the mutant is not refused;
* the directory of an earlier attempt: emptied before the next;
* a part that wrote no report, whose process was killed in the published theorem's
  module (classed `statement_check` by the module's role): not the semantic refusal;
* controls whose worker exited 0 with no report, or with a report of no theorem: not checked;
* the controls that do check: a control with its obligation's theorem checked, and a mutant
  refused at its obligation by this attempt's report. -/

open Lean Certify Certify.Schema Certify.Negative

namespace Certify.Tests.Negative.CaseGates

/-- The run `x` of `C`. -/
def lx : Layout := Layout.ofRun "x" "C"

def stageMutant : DocCase :=
  { name := "Evm1-add-sub", mutant := "<last>-add-sub", edit := .bytecode "", data := `x.gen.C.Evm1,
    check := .part "run_evm1" `x.Proofs.Runs.Evm1 #[], expect := .fail .stageCheck,
    obligation := { module := "x.Proofs.Runs.Evm1", theorems := #["evm1_run", "evm1_certified"] },
    target := lx.targetOf { module := "Proofs.Runs.Evm1", theorems := #["evm1_run", "evm1_certified"] } }

def stageControl : DocCase :=
  { stageMutant with
    name := "Evm1-control", mutant := "<last>-control", expect := .pass }

def finalMutant : DocCase :=
  { name := "final", mutant := "final", edit := .bytecode "", data := `x.gen.C.Bytecode,
    check := .part "final" `x.Final #[], expect := .fail .statementCheck,
    obligation := { module := "x.Final", theorems := #[] }, target := lx.targetOf { module := "Final", theorems := #[] } }

def ok : Worker.Outcome := { ok := true, errors := #[], ms := 0, peakKB := 0 }

def stopped (module text : String) : Worker.Outcome :=
  { ok := false, errors := #[{ line := 1, column := 0, text, module }], ms := 0, peakKB := 0 }

/-- A report of MODULE by the part that read REQUEST with SHA-256 SHA, with THEOREMS. -/
def writeReport (path : System.FilePath) (module request sha : String) (theorems : Array TheoremResult) : IO Unit :=
  let doc : DocumentRef := { kind := "certify_request", path := request, sha256 := sha }
  let report : LeanReport := { module, tool := "stages", theorems, probes := [("documents", toJson #[doc])] }
  writeDocument path "lean_report" (toJson report)

def kind : CaseReport → String
  | .absent => "absent"
  | .bound _ => "bound"
  | .unbound _ => "unbound"

def runFail : TheoremResult :=
  { name := "SolarTV.Milestone.X.evm1_run", status := .failed, failureClass := some "stage_check" }

def runOk : TheoremResult := { name := "SolarTV.Milestone.X.evm1_run", status := .checked }

/-- info: stale report: unbound, fail
earlier attempt's report after preparing: false
no report, process killed: fail
control without a report: fail
control with no theorem: fail
control with its theorem checked: ok
mutant refused by this attempt's report: ok -/
#guard_msgs in
#eval show IO Unit from do
  let dir ← IO.FS.createTempDir
  try
    let req := (dir / "certify_request.json").toString
    let sha := String.ofList (List.replicate 64 'a')
    let path := dir / "x.Proofs.Runs.Evm1.report.json"
    let m := "x.Proofs.Runs.Evm1"
    -- An earlier attempt's report: the mutant refused at its obligation, for another request.
    writeReport path m req (String.ofList (List.replicate 64 'b')) #[runFail]
    let rep ← readCaseReport path m req sha
    let j := judge stageMutant (stopped m "negatives worker: cannot start") rep
    IO.println s!"stale report: {kind rep}, {j.verdict}"
    prepareCase dir
    IO.println s!"earlier attempt's report after preparing: {← path.pathExists}"
    let j := judge finalMutant (stopped "x.Final" "the process was killed by signal 9") .absent
    IO.println s!"no report, process killed: {j.verdict}"
    IO.println s!"control without a report: {(judge stageControl ok .absent).verdict}"
    writeReport path m req sha #[]
    IO.println s!"control with no theorem: {(judge stageControl ok (← readCaseReport path m req sha)).verdict}"
    writeReport path m req sha #[runOk]
    IO.println s!"control with its theorem checked: {(judge stageControl ok (← readCaseReport path m req sha)).verdict}"
    writeReport path m req sha #[runFail]
    let j := judge stageMutant (stopped m "the part failed") (← readCaseReport path m req sha)
    IO.println s!"mutant refused by this attempt's report: {j.verdict}"
  finally
    IO.FS.removeDirAll dir

end Certify.Tests.Negative.CaseGates
