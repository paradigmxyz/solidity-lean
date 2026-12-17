import Certify.Negative.Run

/-! # A negative control shows the theorems it checks

`judge` passed a control of the run's own `Lowering` module (a `--tree` case, which no part reports
on) whenever its worker exited 0, whatever the module declared, and passed a part's control whose
obligation lists no theorem on any checked row of its report, an unrelated one among them. A
control now lists the theorems it checks (the mutant table's do), and one of them must be checked
in the obligation's module: among the theorems the module declares (`Worker.Outcome.theorems`) for
a tree, in the part's report for a part.

* `control-Lowering` with an obligation of no theorem, with its worker exiting 0 and no report: it
  fails, as it does when the module declares none of its theorems, or only another;
* a stage's control with an obligation of no theorem and only an unrelated row checked, with an
  unrelated row checked, or whose obligation names another module: each fails;
* the controls: `control-Lowering` whose module declares `check_sym_stage0`, and the stage's
  control with `evm1_run` checked. Both pass. -/

open Lean Certify Certify.Negative

namespace Certify.Tests.Negative.ControlGates

/-- The run `x` of `C`: its proofs declared in `SolarTV.Milestone.X`, its Lowering module's checks in
`Certified.x.Lowering`. -/
def lx : Layout := Layout.ofRun "x" "C"

def lowering (theorems : Array String) : DocCase :=
  { name := "control-Lowering", mutant := "control-Lowering", edit := .bytecode "", data := `x.gen.C.Stage0,
    check := .tree `x.Lowering, expect := .pass, obligation := { module := "x.Lowering", theorems },
    target := lx.targetOf { module := "Lowering", theorems } }

/-- The stage's control, its obligation at the module REL of the run. -/
def stage (theorems : Array String) (rel := "Proofs.Runs.Evm1") : DocCase :=
  { name := "Evm1-control", mutant := "<last>-control", edit := .bytecode "", data := `x.gen.C.Evm1,
    check := .part "run_evm1" `x.Proofs.Runs.Evm1 #[], expect := .pass,
    obligation := { module := lx.moduleOf rel, theorems }, target := lx.targetOf { module := rel, theorems } }

def ran (theorems : Array String := #[]) : Worker.Outcome :=
  { ok := true, errors := #[], ms := 0, peakKB := 0, theorems }

/-- This attempt's report of the stage's run module, every row checked. -/
def report (rows : Array String) : CaseReport :=
  .bound { module := "x.Proofs.Runs.Evm1", theorems := rows.map ({ name := ·, status := "checked" }), probes := {} }

def line (name : String) (j : Judgement) : String := s!"{name}: {j.verdict} ({j.reason})"

def both : Array String := #["check_sym_stage0", "checkValueSym_stage0"]
def runs : Array String := #["evm1_run", "evm1_certified"]

/-- info: control-Lowering, an obligation of no theorem: fail (the control's obligation at x.Lowering lists no theorem, so it shows nothing checked)
control-Lowering, its module declares none: fail (the control's module declares no theorem of x.Lowering (Certified.x.Lowering.check_sym_stage0, Certified.x.Lowering.checkValueSym_stage0))
control-Lowering, only another theorem declared: fail (the control's module declares no theorem of x.Lowering (Certified.x.Lowering.check_sym_stage0, Certified.x.Lowering.checkValueSym_stage0))
stage control, an obligation of no theorem, an unrelated row checked: fail (the control's obligation at x.Proofs.Runs.Evm1 lists no theorem, so it shows nothing checked)
stage control, an unrelated row checked: fail (the control's report checks no theorem at x.Proofs.Runs.Evm1 (SolarTV.Milestone.X.evm1_run, SolarTV.Milestone.X.evm1_certified))
stage control, the obligation of another module: fail (the control's report checks no theorem at x.Proofs.Runs.Evm2 (SolarTV.Milestone.X.evm1_run, SolarTV.Milestone.X.evm1_certified))
control-Lowering, check_sym_stage0 declared: ok (checks)
stage control, evm1_run checked: ok (checks) -/
#guard_msgs in
#eval show IO Unit from do
  IO.println (line "control-Lowering, an obligation of no theorem" (judge (lowering #[]) (ran) .absent))
  IO.println (line "control-Lowering, its module declares none" (judge (lowering both) (ran) .absent))
  IO.println (line "control-Lowering, only another theorem declared"
    (judge (lowering both) (ran #["Certified.x.Lowering.deployed_of"]) .absent))
  IO.println (line "stage control, an obligation of no theorem, an unrelated row checked"
    (judge (stage #[]) (ran) (report #["SolarTV.Milestone.X.helper"])))
  IO.println (line "stage control, an unrelated row checked" (judge (stage runs) (ran) (report #["SolarTV.Milestone.X.helper"])))
  IO.println (line "stage control, the obligation of another module"
    (judge (stage runs "Proofs.Runs.Evm2") (ran) (report #["SolarTV.Milestone.X.evm1_run"])))
  IO.println (line "control-Lowering, check_sym_stage0 declared"
    (judge (lowering both) (ran #["Certified.x.Lowering.deployed_of", "Certified.x.Lowering.check_sym_stage0"]) .absent))
  IO.println (line "stage control, evm1_run checked" (judge (stage runs) (ran) (report #["SolarTV.Milestone.X.evm1_run"])))

end Certify.Tests.Negative.ControlGates
