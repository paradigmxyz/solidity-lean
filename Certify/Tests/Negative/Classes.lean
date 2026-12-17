import Certify.Command

/-! # Every failure of a part has its class in the part's report

Parts made up for the test run on a request whose `negative` expects `assembly_check`; each part
fails the way a mutant makes a real part fail, and the report must class the failure as the mutant
table does: a `decide` that evaluates to false in the assembly part, a refusal record, a binding of
the bytecode that does not check, a proof resting on `sorryAx`, a stage procedure's mismatch. The
report's `negative` probe lists each failure at its module and theorem (none for the module
itself), with its class. The reports go under the build directory (`certify.reportDir`). -/

namespace Certify.Tests.Negative.Classes

open Lean Elab Command Certify

set_option certify.reportDir ".lake/build/certify-tests/negative-classes"

/-- One theorem of a report, as the test reads it. -/
structure ReportTheorem where
  name : String
  status : String
  «class» : Option String
  deriving FromJson

/-- The probes of a report the test reads. -/
structure ReportProbes where
  negative : Option NegativeProbe := none
  deriving FromJson

/-- A `lean_report` body, as the test reads it. -/
structure ReportBody where
  theorems : Array ReportTheorem
  probes : ReportProbes
  deriving FromJson

/-- The (name, status, class) of each theorem of this module's last report, and its `negative`
probe: each failure at its module and theorem, and whether one has the expected class. -/
def lastReport : IO Unit := do
  let p : System.FilePath := ".lake/build/certify-tests/negative-classes/Certify.Tests.Negative.Classes.report.json"
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
  IO.FS.removeFile p
  let b : ReportBody ← IO.ofExcept (fromJson? (← IO.ofExcept (Certify.Schema.openEnvelope "lean_report" j)))
  for t in b.theorems do
    IO.println s!"{t.name} {t.status} {t.«class».getD "-"}"
  let some n := b.probes.negative | IO.println "no negative probe"
  for f in n.failed do
    IO.println s!"failed at {f.module} {f.«theorem».getD "-"}: {f.«class».name}"
  IO.println s!"{n.id}: {n.expected_class} among them {n.failed.any (·.«class».name == n.expected_class)}"

syntax "certify_class_test " ident str : command

elab_rules : command
  | `(certify_class_test assembly $r) => runPart "assembly" r.getString do
    elabDeclCommand (← `(command| theorem walk_eq : (1 : Nat) = 2 := by decide))
  | `(certify_class_test refusal $r) => runPart "stages" r.getString do
    throwError "{(Json.mkObj [("ok", false), ("kind", "input"), ("message", "the request names no stage_manifest")]).compress}"
  | `(certify_class_test bound $r) => runPart "certify_statement" r.getString do
    elabDeclCommand (← `(command| theorem bound : [1, 2] = [1, 3] := by decide))
  | `(certify_class_test axioms $r) => runPart "stages" r.getString do
    liftCoreM <| addDecl (.thmDecl { name := `fx_sorry, levelParams := [], type := mkConst ``True,
                                     value := mkApp2 (mkConst ``sorryAx [.zero]) (mkConst ``True) (mkConst ``Bool.false) })
    let axs ← liftCoreM <| collectAxioms `fx_sorry
    PartM.record { name := "fx_sorry", status := .checked, axioms := axs.map toString }
  | `(certify_class_test stage $r) => runPart "stages" r.getString do
    logError "sym_exec: the runs end in different results on this path"

#guard_msgs (drop error) in
certify_class_test assembly "Certify/Tests/Negative/fixtures/class_request.json"

/--
info: Certify.Tests.Negative.Classes.walk_eq failed assembly_check
failed at Certify.Tests.Negative.Classes Certify.Tests.Negative.Classes.walk_eq: assembly_check
bytecode-opcode: assembly_check among them true
-/
#guard_msgs in #eval lastReport

#guard_msgs (drop error) in
certify_class_test refusal "Certify/Tests/Negative/fixtures/class_request.json"

/--
info: Certify.Tests.Negative.Classes refused infrastructure
failed at Certify.Tests.Negative.Classes -: infrastructure
bytecode-opcode: assembly_check among them false
-/
#guard_msgs in #eval lastReport

#guard_msgs (drop error) in
certify_class_test bound "Certify/Tests/Negative/fixtures/class_request.json"

/--
info: Certify.Tests.Negative.Classes.bound failed bytecode_bound
failed at Certify.Tests.Negative.Classes Certify.Tests.Negative.Classes.bound: bytecode_bound
bytecode-opcode: assembly_check among them false
-/
#guard_msgs in #eval lastReport

-- The part declares a theorem resting on `sorryAx` (the mutant), which the report must fail.
#guard_msgs (drop warning) in
certify_class_test axioms "Certify/Tests/Negative/fixtures/class_request.json"

/--
info: fx_sorry failed axiom_audit
failed at Certify.Tests.Negative.Classes fx_sorry: axiom_audit
bytecode-opcode: assembly_check among them false
-/
#guard_msgs in #eval lastReport

#guard_msgs (drop error) in
certify_class_test stage "Certify/Tests/Negative/fixtures/class_request.json"

/--
info: Certify.Tests.Negative.Classes failed stage_check
failed at Certify.Tests.Negative.Classes -: stage_check
bytecode-opcode: assembly_check among them false
-/
#guard_msgs in #eval lastReport

/-! The classifier on failures of today's modules, which no part ran (the worker's). -/

#guard Class.ofPart { module := "x.Proofs.Assembly", decl := "x.walk_eq",
                      text := "Tactic `decide` proved that the proposition\n  p\nis false" } == .assemblyCheck
#guard Class.ofPart { module := "x.CtxGas", decl := "x.CtxGas.pattern_control",
                      text := "Tactic `decide` proved that the proposition\n  p\nis false" } == .unclassified
#guard Class.ofPart { module := "x.Lowering", decl := "x.Lowering.check_sym_stage0",
                      text := "Tactic `decide` proved that the proposition\n  p\nis false" } == .sourceStageCheck
#guard Class.ofPart { module := "x.AnyCaller", decl := "x.AnyCaller.gas_le", text := "" } == .gasBound
#guard Class.ofPart { tool := "stages", text := "(deterministic) timeout at `whnf`" } == .timeout
#guard Class.ofPart { tool := "spec_connect", kind := "spec refuted" } == .specRefuted
#guard Class.ofPart { tool := "check_final", kind := "kernel_replay" } == .kernelReplay

end Certify.Tests.Negative.Classes
