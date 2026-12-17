import Lean.Data.Json

/-! # Failure classes

Why a check failed, as the `class` of a `lean_report` theorem result: the mutant table's classes
(`Certify/Negative/table.json`), which a negative control's `expected_class` names, so the driver
compares a class instead of reading Lean's output. Every part (`runPart`, Certify/Command.lean)
and `certify check-final` give each failure its class here.

A failure is read structurally: the part that ran (its report's `tool`), the declaration the part
names (when it names one), the part's own kind of refusal (`{"ok": false, "kind": ..}` records,
the class a part passed to its declaration), the message's runtime tag, and the diagnostic of the
procedure that failed (the stage procedures' mismatch, a `decide` that evaluated to false).
Resource and harness failures come first, whatever part they are in, so that a mutant is never
counted as refused when Lean ran out of heartbeats or a document was missing. -/

namespace Certify

/-- Why a check failed. -/
inductive Class where
  /-- The assembly walk of the final EVM IR against the bytecode is false (`walk_eq`), or the
  bytecode's layout does not fit the final EVM IR. -/
  | assemblyCheck
  /-- A backend stage's symbolic execution reaches a path whose runs end differently. -/
  | stageCheck
  /-- The checker with contexts and gas refuses the certificate (`check_ok`). -/
  | ctxGasCheck
  /-- The every-caller gas bound (`gas_le`) does not hold. -/
  | gasBound
  /-- The every-caller theorem does not check against its premises. -/
  | anyCallerCheck
  /-- The source stage's check of the first lowered MIR (`check*_stage0`) is false. -/
  | sourceStageCheck
  /-- The published theorem does not prove its statement (`Final`). -/
  | statementCheck
  /-- The statement's binding of the bytecode does not check (`bound`, `runtime_is_fresh`, the
  fresh-byte gate). -/
  | bytecodeBound
  /-- The statement generator refuses the shape before any proof. -/
  | generatorRefused
  /-- The published-theorem checker refuses the module (its statement constant, imports or names). -/
  | checkerRefused
  /-- The axiom audit refuses the closure (`sorryAx` or an axiom outside the allowed three). -/
  | axiomAudit
  /-- The kernel replay of the closure refuses a declaration. -/
  | kernelReplay
  /-- The kernel refutes the specification (`*_refuted`, `*_unsat`). -/
  | specRefuted
  /-- It checks, recorded below the strongest status (a declared vacuity). -/
  | belowStrongest
  /-- Heartbeats ran out. -/
  | timeout
  /-- The recursion depth ran out. -/
  | recursionDepth
  /-- Memory ran out. -/
  | memory
  /-- A module, constant, document or file is missing or unreadable: the harness, not the mutant. -/
  | infrastructure
  /-- An error the classes above do not name. -/
  | unclassified
  /-- The statement has no non-vacuity companion: no `Satisfiable` instance of its hypotheses, or
  no theorem `satisfiable` proving it (the generator found no witnesses for the shape). -/
  | nonvacuityMissing
  /-- The non-vacuity companion does not check: `Satisfiable` is not the instance of the statement's
  hypotheses, or `satisfiable` has another type, another module or an axiom outside the three. -/
  | nonvacuityFailed
  deriving BEq, Repr, Inhabited, DecidableEq

def Class.name : Class → String
  | .assemblyCheck => "assembly_check"
  | .stageCheck => "stage_check"
  | .ctxGasCheck => "ctx_gas_check"
  | .gasBound => "gas_bound"
  | .anyCallerCheck => "any_caller_check"
  | .sourceStageCheck => "source_stage_check"
  | .statementCheck => "statement_check"
  | .bytecodeBound => "bytecode_bound"
  | .generatorRefused => "generator_refused"
  | .checkerRefused => "checker_refused"
  | .axiomAudit => "axiom_audit"
  | .kernelReplay => "kernel_replay"
  | .specRefuted => "spec_refuted"
  | .belowStrongest => "below_strongest"
  | .timeout => "timeout"
  | .recursionDepth => "recursion_depth"
  | .memory => "memory"
  | .infrastructure => "infrastructure"
  | .unclassified => "unclassified"
  | .nonvacuityMissing => "nonvacuity_missing"
  | .nonvacuityFailed => "nonvacuity_failed"

def Class.all : List Class :=
  [.assemblyCheck, .stageCheck, .ctxGasCheck, .gasBound, .anyCallerCheck, .sourceStageCheck,
   .statementCheck, .bytecodeBound, .generatorRefused, .checkerRefused, .axiomAudit, .kernelReplay,
   .specRefuted, .belowStrongest, .timeout, .recursionDepth, .memory, .infrastructure, .unclassified,
   .nonvacuityMissing, .nonvacuityFailed]

def Class.ofName? (s : String) : Option Class := Class.all.find? (·.name == s)

/-- Whether the class is a check's refusal (what a negative control is made for), not a resource
or harness failure. -/
def Class.isCheck : Class → Bool
  | .timeout | .recursionDepth | .memory | .infrastructure | .unclassified => false
  | _ => true

instance : Lean.ToJson Class := ⟨fun c => .str c.name⟩
instance : Lean.FromJson Class := ⟨fun j => do
  let s ← j.getStr?
  match Class.ofName? s with
  | some c => .ok c
  | none => .error s!"unknown class {s}"⟩

/-- Whether `s` contains `t`, spaces and line breaks of either squeezed to one space. -/
def mentions (s t : String) : Bool :=
  let norm (x : String) : String := Id.run do
    let mut out := ""
    let mut space := false
    for c in x.toList do
      if c == ' ' || c == '\n' then space := true
      else
        if space && !out.isEmpty then out := out.push ' '
        space := false
        out := out.push c
    return out
  ((norm s).splitOn (norm t)).length > 1

/-- The last component of a dotted name. -/
def lastComponent (decl : String) : String :=
  (decl.splitOn ".").getLast?.getD decl

/-- A `decide` that evaluated its proposition to false, by the elaborator or the kernel. -/
def decideFalse (text : String) : Bool :=
  (mentions text "proved that the proposition" && mentions text "is false") ||
  (mentions text "(kernel)" && mentions text "Eq.refl true")

/-- The stage procedures' mismatch: two runs that end differently on a path. -/
def stageMismatch (text : String) : Bool :=
  mentions text "sym_exec: the runs end in different results on this path" ||
  mentions text "sym_seg: the segments end differently on this path"

/-- The fields of a part's refusal record that name its kind (the record's other fields are the
part's own). -/
structure RefusalRecord where
  kind : Option String := none
  refused : Option String := none
  deriving Lean.FromJson

/-- The kind of the refusal record a part's error carries: `{"ok": false, "kind": K, ..}` (the
stage and shape parts, the front end), `{"ok": false, "refused": "statement", ..}` (the statement
generator, read as `refused statement`). -/
def refusalKind? (text : String) : Option String :=
  match (Lean.Json.parse text >>= Lean.fromJson? : Except String RefusalRecord) with
  | .ok { kind := some k, .. } => some k
  | .ok { refused := some r, .. } => some s!"refused {r}"
  | _ => none

/-- One failure of a part, as `Class.ofPart` reads it. -/
structure PartFailure where
  /-- The part's tool (its report's `tool`: `stages`, `assembly`, `any_caller`, ...); empty for
  a module no part ran, whose role its name gives (`toolOfModule`). -/
  tool : String := ""
  /-- The module. -/
  module : String := ""
  /-- The declaration the failure belongs to, when known. -/
  decl : String := ""
  /-- The part's own kind: a refusal record's kind, or the class a part gave its declaration. -/
  kind : String := ""
  /-- The message. -/
  text : String := ""
  /-- The message's tag (`runtime.maxHeartbeats`, ...), or empty. -/
  tag : String := ""
  deriving Inhabited, Repr

/-- The resource or harness class of a failure, whatever part it is in. -/
def PartFailure.resource? (f : PartFailure) : Option Class :=
  if f.tag == "runtime.maxHeartbeats" || mentions f.text "(deterministic) timeout" then some .timeout
  else if f.tag == "runtime.maxRecDepth" || mentions f.text "maximum recursion depth" then some .recursionDepth
  else if f.tag == "runtime.memory" || mentions f.text "out of memory" ||
      mentions f.text "excessive memory consumption" then some .memory
  else if ["unknown module", "unknown constant", "unknown identifier", "object file",
      "the request names no", "SHA-256", "is not in the environment"].any (mentions f.text) ||
      ["input", "eval", "usage", "missing", "solc", "worker"].contains f.kind then some .infrastructure
  else none

/-- The tool a module's role implies, for a module no part ran (today's generated layout:
`Proofs.Assembly`, `Proofs.Runs.<S>`, `CtxGas`, `AnyCaller`, `Lowering`, `Statement`, `Final`). -/
def toolOfModule (module : String) : String :=
  let last := lastComponent module
  if last == "Assembly" then "assembly"
  else if (module.splitOn ".").contains "Runs" || last == "Stages" then "stages"
  else if last == "CtxGas" then "ctx_gas"
  else if last == "AnyCaller" then "any_caller"
  else if last == "Lowering" || last == "LoopCore" then "lowering"
  else if last == "Statement" then "statement"
  else if last == "Final" then "final"
  else if last == "SpecConnect" then "spec_connect"
  else ""

/-- The class of one failure of a part. A part that names the declaration and kind of a failure
gets the class they say; an error a part only logged is read from its part, its diagnostic and its
runtime tag. -/
def Class.ofPart (f : PartFailure) : Class := Id.run do
  if let some c := f.resource? then return c
  if let some c := Class.ofName? f.kind then return c
  if f.kind == "axioms" then return .axiomAudit
  if stageMismatch f.text then return .stageCheck
  let d := lastComponent f.decl
  let tool := if f.tool.isEmpty then toolOfModule f.module else f.tool
  match tool with
  | "stages" =>
    -- A run proof that does not check for another reason (a refusal of the fragment, a tactic
    -- error) is not what a stage mutant is made for.
    return .unclassified
  | "assembly" =>
    if ["assembly", "layout", "negative", "unbounded"].contains f.kind || decideFalse f.text then
      return .assemblyCheck
    return .unclassified
  | "ctx_gas" =>
    return if (d.isEmpty || d == "check_ok" || d == "blocks_ok") && decideFalse f.text then .ctxGasCheck else .unclassified
  | "any_caller" =>
    if d == "gas_le" || f.kind == "gas" then return .gasBound
    if f.decl.isEmpty && f.kind.isEmpty && !decideFalse f.text then return .unclassified
    return .anyCallerCheck
  | "lowering" =>
    -- Only the source stage's own checks count, not another command of the module.
    if !f.decl.isEmpty && !(d.startsWith "check" || d == "shape_eq") then return .unclassified
    return if decideFalse f.text || !f.kind.isEmpty then .sourceStageCheck else .unclassified
  | "shape" =>
    if f.kind == "gas" then return .gasBound
    if f.decl.isEmpty && !f.kind.isEmpty then return .generatorRefused
    return .statementCheck
  | "statement" | "certify_statement" =>
    if f.kind.startsWith "refused" then return .generatorRefused
    if d == "bound" || d == "runtime_is_fresh" then return .bytecodeBound
    return if f.decl.isEmpty then .unclassified else .statementCheck
  | "final" | "certify_final" =>
    if f.kind.startsWith "refused" then return .generatorRefused
    return .statementCheck
  | "spec_connect" =>
    return if f.kind == "spec refuted" then .specRefuted else .unclassified
  | "check_final" => return .checkerRefused
  | _ => return .unclassified

end Certify
