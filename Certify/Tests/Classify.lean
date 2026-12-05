import Certify.Command

/-! # A failed theorem's axiom check is not a second failure (`Certify.classify`)

When the kernel does not accept a stage's run theorem, Lean's error recovery declares the theorem as
an axiom, and the part's axiom check then refuses it as depending on itself. That refusal only
repeats the stage check's failure: `classify` gives it the class of the part's first check failure,
so the module has one failure class, as a negative control's obligation needs. The rows below are
those of a stage module whose last EVM stage's run theorem fails (a mutant that drops the call value
check): the recorded theorem with itself among its axioms, the procedure's mismatch, its summary, the
kernel's error and the axiom check's refusal.

An axiom a theorem that checked rests on is still `axiom_audit`: alone, beside another check
failure, and when the theorem is not among its own axioms. -/

open Lean Certify Certify.Schema

namespace Certify.Tests.Classify

def mod : Name := `p.Negative.m.Proofs.Runs.Evm4

def thm : String := "SolarTV.Milestone.P.evm4_run"

def msg (s : String) : Message := { fileName := "Evm4.lean", pos := ⟨11, 0⟩, data := s }

/-- The axiom check's refusal record of `n`, whose axioms outside the three are `bad`. -/
def axiomsText (n : String) (bad : List String) : String :=
  (Json.mkObj [("kind", "axioms"),
    ("message", s!"{n} depends on axioms outside [propext, Classical.choice, Quot.sound]: {bad}"),
    ("ok", false)]).compress

def err (s : String) : Name × Message × String := (.anonymous, msg s, s)

/-- The recorded run theorem, which the kernel did not accept: it is among its own axioms. -/
def failedRun : TheoremResult :=
  { name := thm, status := .checked, axioms := #["Quot.sound", thm, "propext"],
    statement := some "∀ o call, run o evm3 call 4 = run o evm4 call 2" }

def stageErrors : Array (Name × Message × String) := #[
  err "sym_exec: the runs end in different results on this path, or the procedure cannot tell",
  err "certify_vc: sym_exec does not prove the goal",
  err "(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit",
  err (axiomsText thm [thm])]

def classes (ts : Array TheoremResult) : List String :=
  (ts.toList.filterMap (·.failureClass)).eraseDups

-- (a) One failure class: every row is stage_check, the axiom check's refusal included.
#guard
  let out := classify "stages" mod #[failedRun] stageErrors
  out.size == 5 && out.all (·.status != .checked) && classes out == ["stage_check"]

-- Without a check failure for it to follow from, the same refusal is axiom_audit.
#guard (classify "stages" mod #[failedRun] #[err (axiomsText thm [thm])]).any
  (·.failureClass == some "axiom_audit")

-- (b) A theorem that checked and rests on a declared axiom is axiom_audit, alone and with its
-- axiom check's refusal.
def axiomRun : TheoremResult :=
  { name := thm, status := .checked, axioms := #["propext", "P.myAxiom"], statement := some "True" }

#guard classes (classify "stages" mod #[axiomRun] #[]) == ["axiom_audit"]

#guard classes (classify "stages" mod #[axiomRun] #[err (axiomsText thm ["P.myAxiom"])]) == ["axiom_audit"]

-- Beside another theorem's stage check failure, the declared axiom's refusal stays axiom_audit.
#guard
  let other : TheoremResult := { failedRun with name := "SolarTV.Milestone.P.evm3_run", axioms := #["propext"] }
  let out := classify "stages" mod #[other, axiomRun]
    #[err "sym_exec: the runs end in different results on this path, or the procedure cannot tell",
      err (axiomsText thm ["P.myAxiom"])]
  out.any fun t => t.failureClass == some "axiom_audit" && (t.why.getD "").endsWith (axiomsText thm ["P.myAxiom"])

-- A refusal that names the declaration among its axioms, for a declaration the part did not record
-- with itself among its axioms, is not covered.
#guard
  let out := classify "stages" mod #[axiomRun]
    #[err "sym_exec: the runs end in different results on this path, or the procedure cannot tell",
      err (axiomsText thm [thm])]
  out.any (·.failureClass == some "axiom_audit")

end Certify.Tests.Classify
