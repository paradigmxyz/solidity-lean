import Certify.Negative.Run
import Certify.Negative.Table
import Certify.Stages.Part

/-! # A negative case counts only the declarations its obligation names, by full name

`judge` compared a theorem with an obligation's by its last component, so an unrelated theorem of
the same last component satisfied it: a control of the run's `Lowering` module passed when the
module declared `Wrong.check_sym_stage0`, and a stage's control when its report checked
`Wrong.evm1_run`. A case now carries its `Target`: the module in full and each declaration the
table names, resolved in the namespace the run's part declares it in (`Layout.namespaceOf`), and
`judge` compares both exactly.

* the reviewer's two: `Wrong.check_sym_stage0` declared, `Wrong.evm1_run` checked: both fail; so do
  the same last components in the module's own namespace (`x.Lowering.check_sym_stage0`,
  `x.Proofs.Runs.Evm1.evm1_run`), and a mutant refused only at `Wrong.*` (a tree's error, a part's
  row) is not credited;
* the controls: the names the parts declare (`Certified.x.Lowering.check_sym_stage0`,
  `SolarTV.Milestone.X.evm1_run`) pass, and a mutant refused at them is credited;
* names are read back exactly (`x.«a.b»` is not `x.a.b`), and a case without a target obliges
  nothing;
* the harness's proof namespace is the parts' (`Certify.Stages.proofNamespace`);
* each module role resolves to its part's namespace, and every obligation of the committed table
  (which still decodes, its theorems last components) resolves to one declaration per theorem in
  it. -/

open Lean Certify Certify.Negative

namespace Certify.Tests.Negative.QualifiedNames

def lx : Layout := Layout.ofRun "x" "C"

def both : Array String := #["check_sym_stage0", "checkValueSym_stage0"]
def runs : Array String := #["evm1_run", "evm1_certified"]

def lowering (theorems : Array String) (expect : Expect := .pass) : DocCase :=
  { name := "control-Lowering", mutant := "control-Lowering", edit := .bytecode "", data := `x.gen.C.Stage0,
    check := .tree `x.Lowering, expect, obligation := { module := lx.moduleOf "Lowering", theorems },
    target := lx.targetOf { module := "Lowering", theorems } }

def stage (theorems : Array String) (expect : Expect := .pass) : DocCase :=
  { name := "Evm1-control", mutant := "<last>-control", edit := .bytecode "", data := `x.gen.C.Evm1,
    check := .part "run_evm1" `x.Proofs.Runs.Evm1 #[], expect,
    obligation := { module := lx.moduleOf "Proofs.Runs.Evm1", theorems },
    target := lx.targetOf { module := "Proofs.Runs.Evm1", theorems } }

def ran (theorems : Array String := #[]) : Worker.Outcome :=
  { ok := true, errors := #[], ms := 0, peakKB := 0, theorems }

/-- The tree's check failing in the declaration DECL of `x.Lowering`, as `decide` refutes a check. -/
def refusedIn (decl : String) : Worker.Outcome :=
  { ok := false, ms := 0, peakKB := 0, theorems := #[],
    errors := #[{ line := 3, column := 0, decl, module := "x.Lowering",
                  text := "decide failed: proved that the proposition\n  check stage0 = true\nis false" }] }

/-- This attempt's report of the stage's run module, every row checked. -/
def report (rows : Array String) : CaseReport :=
  .bound { module := "x.Proofs.Runs.Evm1", theorems := rows.map ({ name := ·, status := "checked" }), probes := {} }

/-- This attempt's report of the stage's run module, its one row failed with `stage_check`. -/
def refusedRow (row : String) : CaseReport :=
  .bound { module := "x.Proofs.Runs.Evm1", theorems := #[{ name := row, status := "failed", «class» := some "stage_check" }],
           probes := {} }

def line (name : String) (j : Judgement) : String := s!"{name}: {j.verdict} ({j.reason})"

/-- info: reviewer: Wrong.check_sym_stage0 declared: fail (the control's module declares no theorem of x.Lowering (Certified.x.Lowering.check_sym_stage0, Certified.x.Lowering.checkValueSym_stage0))
reviewer: Wrong.evm1_run checked: fail (the control's report checks no theorem at x.Proofs.Runs.Evm1 (SolarTV.Milestone.X.evm1_run, SolarTV.Milestone.X.evm1_certified))
x.Lowering.check_sym_stage0 declared: fail (the control's module declares no theorem of x.Lowering (Certified.x.Lowering.check_sym_stage0, Certified.x.Lowering.checkValueSym_stage0))
x.Proofs.Runs.Evm1.evm1_run checked: fail (the control's report checks no theorem at x.Proofs.Runs.Evm1 (SolarTV.Milestone.X.evm1_run, SolarTV.Milestone.X.evm1_certified))
mutant refused only at Wrong.check_sym_stage0: fail (refused with source_stage_check, but not at x.Lowering (Certified.x.Lowering.check_sym_stage0, Certified.x.Lowering.checkValueSym_stage0))
mutant refused only at Wrong.evm1_run: fail (refused with stage_check, but not at x.Proofs.Runs.Evm1 (SolarTV.Milestone.X.evm1_run, SolarTV.Milestone.X.evm1_certified))
a case without a target: fail (the control's obligation at [anonymous] lists no theorem, so it shows nothing checked)
control: Certified.x.Lowering.check_sym_stage0 declared: ok (checks)
control: SolarTV.Milestone.X.evm1_run checked: ok (checks)
control: mutant refused at Certified.x.Lowering.check_sym_stage0: ok (refused: source_stage_check at x.Lowering (Certified.x.Lowering.check_sym_stage0, Certified.x.Lowering.checkValueSym_stage0))
control: mutant refused at SolarTV.Milestone.X.evm1_run: ok (refused: stage_check at x.Proofs.Runs.Evm1 (SolarTV.Milestone.X.evm1_run, SolarTV.Milestone.X.evm1_certified)) -/
#guard_msgs in
#eval show IO Unit from do
  IO.println (line "reviewer: Wrong.check_sym_stage0 declared" (judge (lowering both) (ran #["Wrong.check_sym_stage0"]) .absent))
  IO.println (line "reviewer: Wrong.evm1_run checked" (judge (stage runs) (ran) (report #["Wrong.evm1_run"])))
  IO.println (line "x.Lowering.check_sym_stage0 declared" (judge (lowering both) (ran #["x.Lowering.check_sym_stage0"]) .absent))
  IO.println (line "x.Proofs.Runs.Evm1.evm1_run checked" (judge (stage runs) (ran) (report #["x.Proofs.Runs.Evm1.evm1_run"])))
  IO.println (line "mutant refused only at Wrong.check_sym_stage0"
    (judge (lowering both (.fail .sourceStageCheck)) (refusedIn "Wrong.check_sym_stage0") .absent))
  IO.println (line "mutant refused only at Wrong.evm1_run"
    (judge (stage runs (.fail .stageCheck)) (ran) (refusedRow "Wrong.evm1_run")))
  IO.println (line "a case without a target"
    (judge { lowering both with target := default } (ran #["Certified.x.Lowering.check_sym_stage0"]) .absent))
  IO.println (line "control: Certified.x.Lowering.check_sym_stage0 declared"
    (judge (lowering both) (ran #["Certified.x.Lowering.check_sym_stage0"]) .absent))
  IO.println (line "control: SolarTV.Milestone.X.evm1_run checked" (judge (stage runs) (ran) (report #["SolarTV.Milestone.X.evm1_run"])))
  IO.println (line "control: mutant refused at Certified.x.Lowering.check_sym_stage0"
    (judge (lowering both (.fail .sourceStageCheck)) (refusedIn "Certified.x.Lowering.check_sym_stage0") .absent))
  IO.println (line "control: mutant refused at SolarTV.Milestone.X.evm1_run"
    (judge (stage runs (.fail .stageCheck)) (ran) (refusedRow "SolarTV.Milestone.X.evm1_run")))

-- Names are read back exactly: a component with a dot in it is not two components.
#guard nameOf? (toString (Name.mkStr `x "a.b")) == some (Name.mkStr `x "a.b")
#guard nameOf? "x.a.b" == some `x.a.b
#guard nameOf? (toString (Name.mkStr `x "a.b")) != nameOf? "x.a.b"
#guard nameOf? "" == none
#guard !({ module := "x.Lowering", «theorem» := some (toString (Name.mkStr `Certified.x.Lowering "a.check_sym_stage0")),
           «class» := .sourceStageCheck } : NegativeFailure).meets ((lowering both).target)

-- The harness's proof namespace is the parts' own.
#guard ["x", "counter_6ed83fe1", "multi_modifiers_7a38452e", "callee_local_scope_b07c445c", "a__b"].all fun n =>
  (Layout.ofRun n "C").proofNs == Certify.Stages.proofNamespace n

-- Each module role resolves to the namespace its part declares in.
#guard lx.namespaceOf "Proofs.Assembly" == `SolarTV.Milestone.X
#guard lx.namespaceOf "Proofs.Runs.Evm5" == `SolarTV.Milestone.X
#guard (Layout.ofRun "counter_6ed83fe1" "Counter").namespaceOf "Proofs.Runs.Sched" == `SolarTV.Milestone.Counter6ed83fe1
#guard lx.namespaceOf "Lowering" == `Certified.x.Lowering
#guard lx.namespaceOf "Final" == `Certified.x.Final
#guard lx.namespaceOf "AnyCaller" == `Certified.x.AnyCaller
#guard lx.namespaceOf "CtxGas" == `Certified.x.CtxGas
#guard lx.namespaceOf "SpecConnect" == `x.SpecConnect
#guard lx.targetOf { module := "Proofs.Assembly", theorems := #["walk_eq"] } ==
  { module := `x.Proofs.Assembly, declarations := #[`SolarTV.Milestone.X.walk_eq] }
#guard (Layout.ofRun "x" "C" (proofs := some "p.Q")).targetOf { module := "Proofs.Assembly", theorems := #["walk_eq"] } ==
  { module := `p.Q.Assembly, declarations := #[`SolarTV.Milestone.X.walk_eq] }
#guard lx.targetOf { module := "Final", theorems := #["final"] } ==
  { module := `x.Final, declarations := #[`Certified.x.Final.final] }
-- A theorem that is not a last component is refused.
#guard (({ module := "Lowering", theorems := #["x.check_sym_stage0"] } : Obligation).validate).toOption.isNone

-- The committed table still decodes, every obligation valid and its theorems last components, and
-- each resolves, made a stage, to one declaration per theorem in its module's namespace.
/-- info: 77 entries, every obligation valid, every target one declaration per theorem in its namespace -/
#guard_msgs in
#eval show IO Unit from do
  let t ← readTable "Certify/Negative/table.json"
  let mut bad : Array String := #[]
  for e in t do
    let o := e.obligation.instantiate "Evm5" "evm5"
    let tg := lx.targetOf o
    unless e.obligation.validate.toOption.isSome && tg.module == (lx.moduleOf o.module).toName &&
        tg.declarations.size == o.theorems.size &&
        tg.declarations.all (·.getPrefix == lx.namespaceOf o.module) &&
        (tg.declarations.zip o.theorems).all (fun (n, s) => n.getString! == s) do
      bad := bad.push e.id
  if bad.isEmpty then
    IO.println s!"{t.size} entries, every obligation valid, every target one declaration per theorem in its namespace"
  else IO.println s!"not resolved: {bad}"

end Certify.Tests.Negative.QualifiedNames
