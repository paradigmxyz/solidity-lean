import Lean
import Certify.Class

/-!
# The typed refusal record a stage's run emits

When a stage of a published statement refuses (`certify_statement`, `certify_companion` and
`certify_final` on an inline config, and `check-final`), the run that refuses writes, as part of
its own output, one record of what refused: each error the run logged or threw, with the
declaration it belongs to, the check that refused it (`Check`) and that check's class
(`Certify.Class`). `statement-final-neg` credits a negative only from that record of that run
(`Certify.Statement.FinalNeg`), never from a second elaboration.

* `certify_statement`, `certify_companion` and `certify_final` log the record as one more error of
  the module (`StageRefusal`, as compressed JSON), after every error the run logged and before the
  exception it rethrows; so the module's errors are the record's entries, the exception among them,
  and the record itself. They log it when `CERTIFY_STAGE_REFUSAL=1`
  (`Certify.Statement.refusalRecordVar`), which `statement-final-neg` sets for every module it
  compiles; other compiles print only their own errors.
* `check-final` puts its one refusal in its result's `refusal` field (`RefusalEntry`).

A record says nothing of a module whose run never started (an import `lean` could not load), and
the record of one stage never stands in for another's.
-/

namespace Certify.Statement.FinalNeg

open Lean

/-- The stage of the test that refuses a variant: `lean` on one of the variant's modules, the
checker or the kernel replay, in the order the test runs them. -/
inductive Stage where
  /-- `lean` on NAME.Statement: `certify_statement`, the generator and the statement's declarations. -/
  | statement
  /-- `lean` on NAME.Satisfiable: `certify_sat%`, the instance of the statement's hypotheses. -/
  | satInstance
  /-- `lean` on NAME.Companion: `certify_companion`, the proof of that instance. -/
  | companion
  /-- `lean` on NAME.Final: `certify_final`, the companion's check and the proof of the statement. -/
  | final
  /-- CHECKER (check-final). -/
  | checker
  /-- `leanchecker` on the variant's modules. -/
  | replay
  deriving BEq, Repr, Inhabited, DecidableEq

def Stage.name : Stage → String
  | .statement => "statement"
  | .satInstance => "companion's instance"
  | .companion => "companion"
  | .final => "final"
  | .checker => "checker"
  | .replay => "kernel replay"

/-- The stage's id in a refusal record. -/
def Stage.id : Stage → String
  | .statement => "statement"
  | .satInstance => "sat_instance"
  | .companion => "companion"
  | .final => "final"
  | .checker => "checker"
  | .replay => "replay"

def Stage.ofId? (s : String) : Option Stage :=
  [Stage.statement, .satInstance, .companion, .final, .checker, .replay].find? (·.id == s)

/-- The last component of the module `lean` compiles at a stage (none for the checker and the
replay, which compile nothing). -/
def Stage.stem? : Stage → Option String
  | .statement => some "Statement"
  | .satInstance => some "Satisfiable"
  | .companion => some "Companion"
  | .final => some "Final"
  | .checker | .replay => none

/-- A check of the run, as its refusal record names it: the check a negative's mutation targets,
or what no negative is made for. -/
inductive Check where
  /-- The statement generator's refusal record (`{"ok": false, "refused": "statement"}`), on the
  statement it refuses to declare. -/
  | generator
  /-- The bytecode binding: the kernel decides the proposition of `bound` (or `runtime_is_fresh`),
  `code`'s bytes equal to this run's, false. -/
  | bytecodeDecide
  /-- `certify_final`'s proof of the statement: it does not elaborate against the constant
  `Statement`, an error of the declaration `final`. -/
  | proof
  /-- The non-vacuity companion, with its class (`nonvacuity_missing`, `nonvacuity_failed`). -/
  | nonvacuity (cls : Class)
  /-- The checker's fresh-byte gate refusing the bytes themselves, on `runtimeBytes`: a list literal of
  other bytes than this run's, the statement otherwise as the generator writes it. -/
  | freshByteGate
  /-- The checker's fresh-byte gate refusing anything but the bytes, on the statement: its form (the
  binding of the bytes, the claim, `code`, the shapes it applies), `runtimeBytes` missing or not a
  literal, or HEX. No negative is made for it. -/
  | statementForm
  /-- The checker's axiom audit of a declaration. -/
  | axiomAudit
  /-- The kernel refusing a declaration again (the checker's replay, `leanchecker`). -/
  | kernelReplay
  /-- The checker: a declaration under the statement's namespace from another module. -/
  | foreignName
  /-- The checker: the final theorem's type is not exactly the statement. -/
  | finalType
  /-- A name the module does not know (`lean.unknownIdentifier`): the harness's, no check's. -/
  | unknownName
  /-- A resource limit (a `runtime` tag): what stopped the tool, no check's. -/
  | resource
  /-- Any other error: no check a negative is made for. -/
  | other
  deriving BEq, Repr, Inhabited

def Check.id : Check → String
  | .generator => "generator"
  | .bytecodeDecide => "bytecode_decide"
  | .proof => "proof"
  | .nonvacuity _ => "nonvacuity"
  | .freshByteGate => "fresh_byte_gate"
  | .statementForm => "statement_form"
  | .axiomAudit => "axiom_audit"
  | .kernelReplay => "kernel_replay"
  | .foreignName => "foreign_name"
  | .finalType => "final_type"
  | .unknownName => "unknown_name"
  | .resource => "resource"
  | .other => "other"

/-- The class a check carries in a record besides its id (the companion's), or none. -/
def Check.clsField : Check → Option String
  | .nonvacuity c => some c.name
  | _ => none

/-- The check a record names by its id and class field; none for any other pair. -/
def Check.ofId? (id : String) (cls : Option String) : Option Check :=
  match id, cls with
  | "nonvacuity", some c =>
    match Class.ofName? c with
    | some .nonvacuityMissing => some (.nonvacuity .nonvacuityMissing)
    | some .nonvacuityFailed => some (.nonvacuity .nonvacuityFailed)
    | _ => none
  | i, none => [Check.generator, .bytecodeDecide, .proof, .freshByteGate, .statementForm, .axiomAudit, .kernelReplay,
      .foreignName, .finalType, .unknownName, .resource, .other].find? (·.id == i)
  | _, some _ => none

/-- The class of a check (`Certify.Class`, as the mutant table names it). -/
def Check.cls : Check → Class
  | .generator => .generatorRefused
  | .bytecodeDecide | .freshByteGate => .bytecodeBound
  | .proof => .statementCheck
  | .nonvacuity c => c
  | .axiomAudit => .axiomAudit
  | .kernelReplay => .kernelReplay
  | .foreignName | .finalType | .statementForm => .checkerRefused
  | .unknownName => .infrastructure
  | .resource | .other => .unclassified

/-- A name's components, root first: a record carries a declaration so, not as text that would
need escaping. -/
def nameParts (n : Name) : Array String :=
  n.components.toArray.map fun
    | .str _ s => s
    | .num _ k => toString k
    | .anonymous => ""

def ofParts (ps : Array String) : Name := ps.foldl Name.mkStr .anonymous

/-- One error of a stage's run, as its record carries it: the declaration it belongs to (its
components; none for an error outside every declaration), its check (`Check.id`, with the
companion's class in `cls`), the check's class (`Check.cls`) and where it was logged. -/
structure RefusalEntry where
  decl : Array String
  check : String
  cls : Option String := none
  «class» : String
  line : Nat := 0
  col : Nat := 0
  deriving ToJson, FromJson, Repr, BEq

def RefusalEntry.of (d : Name) (c : Check) (pos : Position := ⟨0, 0⟩) : RefusalEntry :=
  { decl := nameParts d, check := c.id, cls := c.clsField, «class» := c.cls.name,
    line := pos.line, col := pos.column }

/-- The entry's check and declaration, when its check is one records have and its class is that
check's own; an error otherwise. -/
def RefusalEntry.read (e : RefusalEntry) : Except String (Check × Name) :=
  match Check.ofId? e.check e.cls with
  | some c =>
    if c.cls.name == e.«class» then .ok (c, ofParts e.decl)
    else .error s!"the record gives {e.check} the class {e.«class»}, not {c.cls.name}"
  | none => .error s!"the record names a check it does not have: {e.check}"

/-- The record a refusing `lean` stage logs: its stage (`Stage.id`) and every error of its run. -/
structure StageRefusal where
  stage_refusal : String
  errors : Array RefusalEntry
  deriving ToJson, FromJson, Repr

/-- The check an error's tag (its message kind) settles: a name the module does not know, or a
resource limit; none for any other. -/
def tagCheck (kind : Name) : Option Check :=
  if [`lean.unknownIdentifier, `lean.unknownConstant].contains ((errorNameOfKind? kind).getD .anonymous) then
    some .unknownName
  else if kind.getRoot == `runtime then some .resource
  else none

/-- The companion's check of a class name (`nonvacuity_missing`, `nonvacuity_failed`), `other`
for any other. -/
def nonvacCheck (cls : String) : Check :=
  match Class.ofName? cls with
  | some .nonvacuityMissing => .nonvacuity .nonvacuityMissing
  | some .nonvacuityFailed => .nonvacuity .nonvacuityFailed
  | _ => .other

/-- The final namespace of the run NAME, `Certified.NAME.Final`, component by component (so that a
name Lean prints escaped, such as `Certified.«acc4-flag».Final`, reads back to it). -/
def finalNs (name : String) : Name := Name.mkStr (Name.mkStr (Name.mkStr .anonymous "Certified") name) "Final"

end Certify.Statement.FinalNeg
