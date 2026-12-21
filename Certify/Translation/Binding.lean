import Certify.Translation.Proof
import Certify.Translation.InitialFailure
import Certify.Translation.Literal

/-!
# Match the selected inputs in the replayed environment

Rebuild the expected types from the request the caller selected. The proof
builder may choose budgets and an activation witness but cannot change a
source item, selector, row, byte or claim. In particular the digest of a
conjunction of *names* is not evidence about those names' definitions.

The comparison runs in the replay call, on the kernel's own declarations.
The JSON is an index to the checked data, not a way to import a verdict.
-/

namespace Certify.Translation

open Lean SolidCore.Refinement.Universal

namespace Binding

abbrev Lookup := Name → Option ConstantInfo

structure Leaf where
  root : Name
  literal : Expr
  creation : Expr
  policy : Option Expr
  file : Option Expr := none
  violation : Option Violation := none
  linking : Option Expr := none

/-- Only witness values cross from discovery. Do not take the producer's
source, interface, path, assembly, code or claimed bound even as a hint. -/
def fromInput (i : Input) (fuel blocks : Nat) (activation : Option (List Nat))
    (cyclic : Bool) (sourceText : Bool := false)
    (violation : Option Violation := none) : Leaf :=
  let cert : Certificate := ⟨fuel, blocks, activation, i.path, i.assembly⟩
  let bound := if cyclic then none else Subject.boundFor cert
  let s : Subject := ⟨i.unit, i.contract, i.interface, cert, i.bytes, bound⟩
  ⟨`Translation ++ Name.mkSimple ("r" ++ i.request), subjectExpr s,
    creationOptionExpr i.creation, i.policy.map (fun p => toExpr p.bundle),
    if sourceText then some (toExpr (i.fileBytes.data.toList.map UInt8.toNat)) else none, violation,
    i.linking.map toExpr⟩

private def Leaf.claim (l : Leaf) (plain policy file unannotated negative initial : Name) : Expr :=
  match l.policy, l.file, l.violation with
  | some b, text, some v =>
    let raw := match text with
      | none => toExpr (none : Option (List Nat))
      | some bs => mkApp2 (mkConst ``Option.some [0]) (toTypeExpr (List Nat)) bs
    match v with
    | .call t => mkApp5 (mkConst negative) l.literal l.creation b raw (toExpr t)
    | .creation t => mkApp5 (mkConst initial) l.literal l.creation b raw (toExpr t)
  | some b, some bytes, none => mkApp4 (mkConst file) bytes l.literal l.creation b
  | some b, none, none => mkApp3 (mkConst policy) l.literal l.creation b
  | none, some bytes, none => mkApp3 (mkConst unannotated) bytes l.literal l.creation
  | none, none, none => mkApp2 (mkConst plain) l.literal l.creation
  | _, _, _ => mkConst ``False

def Leaf.statement (l : Leaf) : Expr :=
  if let some plan := l.linking then
    if l.policy.isSome || l.violation.isSome then mkConst ``False
    else if let some bytes := l.file then
      mkApp4 (mkConst ``SourceFile.Plain.Deployment) bytes l.literal l.creation plan
    else mkApp3 (mkConst ``Link.Statement) l.literal l.creation plan
  else l.claim ``Subject.Claim ``Policy.Statement ``SourceFile.Statement
    ``SourceFile.Plain.Statement ``Counterexample.Statement ``InitialFailure.Statement

def Leaf.companion (l : Leaf) : Expr :=
  l.claim ``Subject.Scope ``Policy.Scope ``SourceFile.Scope
    ``SourceFile.Plain.Scope ``Counterexample.Scope ``InitialFailure.Scope

def leafDigest (l : Leaf) : String :=
  Audit.digest (Audit.canon false l.statement)

/-- The exact statement definition, and a theorem with that exact constant
as its type. A proposition provably equivalent to the statement is not it. -/
private def checkPair (find : Lookup) (ns claim proof : Name) (expected : Expr) :
    Except String Unit := do
  let stmt := ns ++ claim
  let thm := ns ++ proof
  let some (.defnInfo d) := find stmt | throw s!"missing replayed definition: {stmt}"
  unless d.name == stmt && d.levelParams.isEmpty && d.type == mkSort .zero &&
      d.value.equal expected do
    throw s!"wrong replayed statement: {stmt}"
  let some (.thmInfo t) := find thm | throw s!"missing replayed proof: {thm}"
  unless t.name == thm && t.levelParams.isEmpty && t.type.equal (mkConst stmt) do
    throw s!"wrong replayed theorem type: {thm}"

def Leaf.check (l : Leaf) (find : Lookup) : Except String Unit := do
  checkPair find l.root `Statement `final l.statement
  checkPair find l.root `Satisfiable `satisfiable l.companion

private def conjunction (first : Leaf) (rest : List Leaf) (claim : Name) : Expr :=
  rest.foldl (fun acc l => mkApp2 (mkConst ``And) acc (mkConst (l.root ++ claim)))
    (mkConst (first.root ++ claim))

/-- Check the fixed claims before traversing or printing any proposed
statement. The check runs *again* on the actual replayed constants. -/
def checkStatements (ls : List Leaf) (find : Lookup) : Except String Unit := do
  let l :: rest := ls | throw "missing translation inputs"
  unless (ls.map (·.root)).eraseDups.length == ls.length do throw "duplicate translation input"
  checkPair find `Translation.Batch `Statement `final (conjunction l rest `Statement)
  checkPair find `Translation.Batch `Satisfiable `satisfiable (conjunction l rest `Satisfiable)
  for leaf in ls do
    if leaf.violation.isSome && leaf.policy.isNone then throw "refutation without a policy"
    leaf.check find

/-- All theorems in the plan must be theorems of the replayed
environment. No theorem can stand in as a shard assumption. -/
def check (p : Audit.Replay.Plan) (ls : List Leaf) (find : Lookup) : Except String Unit := do
  unless p.thm == `Translation.Batch.final && p.stmt == `Translation.Batch.Statement &&
      p.companion.isSome do throw "unexpected translation root"
  checkStatements ls find
  for name in p.names do
    if let some (.thmInfo _) := p.closure[name]? then
      let some (.thmInfo _) := find name | throw s!"unreplayed proof: {name}"

/-- Keep the file chain accessible, including the schedule boundary.
The request digest also covers the AST, interface and assembly documents. -/
def rows (i : Input) : Json := toJson <| i.manifest.stages.map fun row =>
  Json.mkObj [("file", toJson row.file), ("index", toJson row.index), ("kind", toJson row.kind),
    ("pass", toJson row.pass), ("pass_run", toJson row.passRun), ("sha256", toJson row.sha256)]

/-- A reproducible inventory, not a signature. Wall times and user paths
to request files are deliberately excluded. No serialized proof is trusted. -/
def inventory (p : Audit.Replay.Plan) (proofs : Array Name) (leaves : Array Json) : Json :=
  let axioms := p.names.filter fun name => p.closure[name]! matches .axiomInfo _
  let body := Json.mkObj [
    ("version", toJson "translation-in-memory-v3"), ("lean_commit", toJson Lean.githash),
    ("closure_plan", toJson (Audit.digest p.text)),
    ("proofs", toJson proofs.size), ("constants", toJson p.names.size),
    ("trusted_theorem_skips", toJson 0), ("axioms", toJson (axioms.map toString)),
    ("leaves", .arr leaves)]
  Json.mkObj [("sha256", toJson (Audit.digest body.compress)), ("body", body)]

end Binding
end Certify.Translation
