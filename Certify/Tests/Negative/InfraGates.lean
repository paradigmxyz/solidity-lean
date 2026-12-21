import Certify.Negative.Run

/-! # A negative case credits no resource limit or killed process

`judge` credited a pattern control (a failing command appended to a module, which must fail
without the class the table names) whenever its run failed without that class, so a worker killed
before it wrote a result, or a heartbeat timeout, passed it as "refused without the class". Neither
is a refusal: here the run's own `Lowering` module (a case of `--tree`, which no part reports on)
is judged as a run would see it:

* the pattern control's worker killed (no result), or stopped by a heartbeat timeout: it fails;
* the source stage's mutant stopped only by a heartbeat timeout: it fails, saying so;
* the controls: the pattern control's module fails with an error of another declaration, and the
  mutant is refused by the source stage's check. Both pass. -/

open Lean Certify Certify.Negative

namespace Certify.Tests.Negative.InfraGates

def patternControl : DocCase :=
  { name := "control-Lowering-pattern", mutant := "control-Lowering-pattern", edit := .bytecode "",
    data := `x.gen.C.Stage0, check := .tree `x.Lowering, expect := .failWithout .sourceStageCheck,
    obligation := { module := "x.Lowering", theorems := #[] },
    target := (Layout.ofRun "x" "C").targetOf { module := "Lowering", theorems := #[] } }

def stage0Mutant : DocCase :=
  { name := "Stage0-value-branch", mutant := "Stage0-value-branch", edit := .bytecode "",
    data := `x.gen.C.Stage0, check := .tree `x.Lowering, expect := .fail .sourceStageCheck,
    obligation := { module := "x.Lowering", theorems := #["check_sym_stage0", "checkValueSym_stage0"] },
    target := (Layout.ofRun "x" "C").targetOf { module := "Lowering", theorems := #["check_sym_stage0", "checkValueSym_stage0"] } }

def stopped (decl text tag : String) : Worker.Outcome :=
  { ok := false, errors := #[{ line := 3, column := 0, text, decl, module := "x.Lowering", tag }], ms := 0, peakKB := 0 }

def timeout : Worker.Outcome :=
  stopped "x.Lowering.extra"
    "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached" "runtime.maxHeartbeats"

def line (name : String) (j : Judgement) : String := s!"{name}: {j.verdict} ({j.reason})"

/-- info: pattern control, worker killed: fail (nothing but a resource or the harness stopped the pattern control (memory))
pattern control, heartbeat timeout: fail (nothing but a resource or the harness stopped the pattern control (timeout))
mutant, heartbeat timeout: fail (only a resource or the harness stopped it (timeout), not a refusal with source_stage_check)
pattern control, another declaration's error: ok (refused without the class)
mutant refused by the source stage's check: ok (refused: source_stage_check at x.Lowering (Certified.x.Lowering.check_sym_stage0, Certified.x.Lowering.checkValueSym_stage0)) -/
#guard_msgs in
#eval show IO Unit from do
  IO.println (line "pattern control, worker killed"
    (judge patternControl (workerFail "worker exited 137 without a result (out of memory?): ") .absent))
  IO.println (line "pattern control, heartbeat timeout" (judge patternControl timeout .absent))
  IO.println (line "mutant, heartbeat timeout" (judge stage0Mutant timeout .absent))
  IO.println (line "pattern control, another declaration's error"
    (judge patternControl (stopped "x.Lowering.extra" "type mismatch" "") .absent))
  IO.println (line "mutant refused by the source stage's check"
    (judge stage0Mutant (stopped "Certified.x.Lowering.check_sym_stage0"
      "decide failed: proved that the proposition\n  check stage0 = true\nis false" "") .absent))

end Certify.Tests.Negative.InfraGates
