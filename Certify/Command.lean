import Lean
import Certify.Schema.Document
import Certify.Schema.AsmCert
import Certify.Class

/-!
# `#certify <part> "<request>"`

The one command a generated module holds, besides its imports. The certify driver writes a
`certify_request` (`Certify.Schema`) and `lake exe certify modules <request>` writes the run's
modules, each `#certify <part> "<request>"` for one part: the data a run exports (stages,
bytecode, spec, source), the source stage, the backend stages, the spec connection, the published
statement and its proof. Each part reads the request and its documents (after their digests
check), adds its declarations as terms, and writes its `lean_report` beside the request.

Every failure of a part is in its report with its class (`Certify.Class`, the mutant table's
classes), so a negative control's run (a request with `negative`) is judged by the classes of its
report: what the part recorded itself (a refusal, a declaration that did not check), every error
it logged (with the declaration `withDecl` names), and an exception it did not catch.

A part is a command `certify_<part> "<request>"` defined by the part's module, which registers it
here with `macro_rules | \`(#certify <part> $r) => \`(certify_<part> $r)`. A part nobody
registered is an error.
-/

namespace Certify

open Lean Elab Command Schema

/-- `#certify <part> "<request>"`: run one part of a certification on a request. -/
syntax (name := certifyCmd) "#certify " ident ppSpace str : command

@[command_elab certifyCmd]
def elabCertifyUnknown : CommandElab := fun stx =>
  throwErrorAt stx[1] "#certify: no part {stx[1].getId} (is its module imported?)"

/-- Where the parts of a module write their reports: empty (the default, what the driver's runs
use) for beside the request's report path; otherwise this directory (relative to the working
directory, created when missing), so a test of a part on a request kept in the source tree
writes its report under the build directory (`.lake/build`), not beside the request. -/
register_option certify.reportDir : String := {
  defValue := ""
  descr := "the directory #certify parts write their lean_report in (default: beside the request's report path)"
}

/-- The report of the part `part` of the module `module`: beside the request's report path,
named for the module, so every module of a run has its own. -/
def reportPath (dir : System.FilePath) (req : CertifyRequest) (module : Name) : System.FilePath :=
  let base := (dir / req.report).parent.getD dir
  base / s!"{module}.report.json"

/-- The theorems and probes a part collects while it runs, written as its `lean_report`. -/
structure PartState where
  theorems : Array TheoremResult := #[]
  probes : List (String × Json) := []
  /-- The documents the part read (after their digests checked), in the order first read. -/
  documents : Array DocumentRef := #[]

/-- The Lean budget a part runs within, and where it comes from (`partBudget`): `heartbeats` in thousands
(as `maxHeartbeats`), and the recursion depth, `none` to keep the depth in force. -/
structure PartBudget where
  heartbeats : Nat
  maxRecDepth : Option Nat
  /-- `"module"`: the module's entry in the request's `lean.budgets`; `"request"`: the request's own
  `lean.heartbeats` and `lean.max_rec_depth`. -/
  source : String
  deriving Repr, Inhabited

/-- The budget of the part elaborating `module` under `req`: the module's entry in `lean.budgets` when
the request has one, keyed by the module's full name (`req.moduleRoot ++ "." ++ rel`, a negative
control's `NAME.Negative.<id'>.<rel>`, as the module plan names it), else the request's own
`lean.heartbeats` and `lean.max_rec_depth`. An entry may be above the request's values (the driver
caps it, and the reader refuses one past solar's caps or of 0); within the part, a proof's own
budget only lowers it (`withBudget`, `budgetUnder`, `heartbeatBudget`, the spec connection's helper). -/
def partBudget (req : CertifyRequest) (module : Name) : PartBudget :=
  match req.lean.budgets.get? (module.toString (escape := false)) with
  | some b => { heartbeats := b.heartbeats, maxRecDepth := some b.maxRecDepth, source := "module" }
  | none => { heartbeats := req.lean.heartbeats, maxRecDepth := req.lean.maxRecDepth, source := "request" }

/-- The `budget` probe of a part's report: the heartbeats (thousands, as `maxHeartbeats`) and the
recursion depth the part ran within, the depth in force when its budget leaves it, and where they
come from (`source`: `"module"` or `"request"`, `partBudget`). -/
structure BudgetProbe where
  heartbeats : Nat
  max_rec_depth : Nat
  source : String
  deriving ToJson, FromJson, Inhabited

/-- What a part runs in: the request, the directory its references are relative to, the budget it
runs within (`partBudget`), and the report it accumulates. -/
structure PartCtx where
  req : CertifyRequest
  dir : System.FilePath
  budget : PartBudget
  state : IO.Ref PartState

abbrev PartM := ReaderT PartCtx CommandElabM

/-- Records one theorem's result. -/
def PartM.record (t : TheoremResult) : PartM Unit := do
  (← read).state.modify fun s => { s with theorems := s.theorems.push t }

/-- Records a probe the report documents. -/
def PartM.probe (k : String) (v : Json) : PartM Unit := do
  (← read).state.modify fun s => { s with probes := s.probes ++ [(k, v)] }

/-- Records that the part read the document `d` (its report's `documents` probe): what the driver's
binding check ties the part's terms to. -/
def PartM.noteDocument (d : DocumentRef) : PartM Unit := do
  (← read).state.modify fun s =>
    if s.documents.any (fun e => e.kind == d.kind && e.path == d.path && e.sha256 == d.sha256) then s
    else { s with documents := s.documents.push d }

/-- Every document of kind `kind` the request names, in the request's order, each read after its
digest checks (and its whole shape, for a kind with a form: `Schema.Form.ofKind?`), decoded once
into `α`, the document's body as a structure, and refused when that decoded body is about another
contract than the request's (`CertifyRequest.bindDocument`). -/
def PartM.documents (α : Type) [FromJson α] [AboutContract α] (kind : String) : PartM (Array α) := do
  let c ← read
  (c.req.documents.filter (·.kind == kind)).mapM fun d => do
    let body ← (readChecked (c.dir / d.path) kind d.sha256 : IO Json)
    match fromJson? body with
    | .ok v =>
      if let .error e := c.req.bindDocument (c.dir / d.path) kind (AboutContract.about v) then throwError e
      PartM.noteDocument d
      return v
    | .error e => throwError "the request's {kind} document {d.path}: {e}"

/-- Every `asm_cert` document the request names, in the request's order, each read once after its digest
checks and decoded once, at its version, into its typed value (`Certify.Schema.CertifyRequest.asmCerts`),
and noted as read. `PartM.documents` refuses the kind, whose body it would read without its version. -/
def PartM.asmCerts : PartM (Array (DocumentRef × Certify.Stages.AsmCertJ)) := do
  let c ← read
  let ds ← (c.req.asmCerts c.dir : IO _)
  for (d, _) in ds do PartM.noteDocument d
  return ds

/-- The one document of kind `kind` the request names, read and decoded as `PartM.documents` reads
it; `none` when it names none, an error when it names several. -/
def PartM.document? (α : Type) [FromJson α] [AboutContract α] (kind : String) : PartM (Option α) := do
  match ← PartM.documents α kind with
  | #[] => return none
  | #[d] => return some d
  | _ => throwError "the request names several {kind} documents"

/-- The declarations parts named while elaborating them (`withDecl`): the range of message
indices each one's elaboration logged, and its name. -/
initialize declSpans : IO.Ref (Array (Nat × Nat × Name)) ← IO.mkRef #[]

/-- The number of messages logged so far in this command. -/
def messageCount : CommandElabM Nat := return (← get).messages.toList.length

/-- Elaborates `k` as the declaration `n`: the errors it logs belong to `n` in the part's report. -/
def withDecl {α} (n : Name) (k : CommandElabM α) : CommandElabM α := do
  let a ← messageCount
  try k finally
    let b ← messageCount
    if b > a then declSpans.modify (·.push (a, b, n))

/-- The name a declaration command declares (its `declId`), if any. -/
partial def declIdOf? (stx : Syntax) : Option Name :=
  if stx.getKind == ``Lean.Parser.Command.declId then some stx[0].getId
  else stx.getArgs.findSome? declIdOf?

/-- Elaborates a declaration command; its errors belong to the name it declares (in the current
namespace). -/
def elabDeclCommand (stx : Syntax) : CommandElabM Unit := do
  match declIdOf? stx with
  | some id => withDecl ((← getCurrNamespace) ++ id.eraseMacroScopes) (elabCommand stx)
  | none => elabCommand stx

/-- The allowed axioms of a part's theorems. -/
def partAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The message of a refusal record (`{"ok": false, "kind": K, "message": M, ..}`), the only field
`classify` reads besides its kind (`refusalKind?`). -/
structure RefusalMessage where
  message : Option String := none
  deriving FromJson

/-- The message a refusal record's text carries, or the text itself when it is no such record. -/
def refusalMessage (text : String) : String :=
  match (Json.parse text >>= fromJson? : Except String RefusalMessage) with
  | .ok { message := some m } => m
  | _ => text

/-- Whether `text` is the axiom check's refusal of a declaration `n` that is among its own axioms,
where the part recorded `n` as a theorem with `n` among its axioms: Lean did not accept the theorem
(the kernel refused its proof) and its error recovery declared `n` as an axiom, so the check only
repeats that failure. A theorem that checked is never among its own axioms, so an axiom a checked
theorem rests on is never such a refusal. -/
def selfAxiomRefusal (theorems : Array TheoremResult) (text : String) : Bool :=
  match (refusalMessage text).splitOn " depends on axioms outside " with
  | [n, rest] =>
    match rest.splitOn "]: [" with
    | [_, bad] =>
      ((bad.replace "]" "").splitOn ", ").contains n &&
        theorems.any fun t => t.name == n && t.axioms.contains n
    | _ => false
  | _ => false

/-- Whether an error of class `c` and kind `kind` only follows from the part's first refusal by a
check `p`: an error the part does not class, or the axiom check of a proof that refusal stopped
(`sorryAx`) or of a theorem the kernel did not accept (`selfAxiomRefusal`). -/
def followsFromFailure (theorems : Array TheoremResult) (p c : Class) (kind text : String) : Bool :=
  p.isCheck && (c == Class.unclassified ||
    (kind == "axioms" && (mentions text "sorryAx" || selfAxiomRefusal theorems text)))

/-- The report's theorems with every failure classed (`Certify.Class`):
* a failure the part recorded keeps its own kind (a refusal's kind, the class it gave its
  declaration) in `why` and gets its class from the part, the declaration and that kind;
* a declaration the part recorded as not declared, or whose proof rests on `sorryAx` because an
  error stopped it, gets the class of the part's first error; a `checked` theorem resting on
  axioms outside the three, with no error logged, is failed with `axiom_audit`;
* each error the part logged or threw that no recorded failure already carries is a failed result
  (`refused` for a refusal record) under its declaration, or the module, with its position; an
  error that only follows from the part's first refusal by a check (the axiom check of a proof that
  refusal stopped, or of a theorem the kernel did not accept, a tactic's summary of it) has that
  refusal's class (`followsFromFailure`). -/
def classify (tool : String) (module : Name) (theorems : Array TheoremResult)
    (errors : Array (Name × Message × String)) : Array TheoremResult := Id.run do
  let mod := toString module
  let ofError (decl : Name) (text : String) : Class × String :=
    let kind := (refusalKind? text).getD ""
    (Class.ofPart { tool, module := mod, decl := if decl.isAnonymous then "" else toString decl, kind, text }, kind)
  let errCls := errors.map fun (d, _, text) => (ofError d text).1
  let primary : Option Class := (errCls.find? (·.isCheck)).orElse fun _ => errCls[0]?
  let mut out : Array TheoremResult := #[]
  for t in theorems do
    match t.status with
    | .checked =>
      let bad := t.axioms.filter fun a => !partAxioms.contains a.toName
      if bad.isEmpty then out := out.push t
      else
        let c := if errors.isEmpty then Class.axiomAudit else primary.getD .axiomAudit
        let why := s!"axioms outside the allowed three: {bad.toList}"
        out := out.push { t with status := .failed, failureClass := some c.name, why := some why }
    | .refuted =>
      let why := s!"{t.failureClass.getD ""}: {t.why.getD ""}"
      out := out.push { t with failureClass := some Class.specRefuted.name, why := some why }
    | _ =>
      let kind := t.failureClass.getD ""
      if (Class.ofName? kind).isSome then out := out.push t
      else
        let why := t.why.getD ""
        let decl := if t.name == mod then "" else t.name
        let c := if why == "not declared" || kind == "proof" || kind == "missing" then
            primary.getD (if kind == "proof" then .axiomAudit else .infrastructure)
          else Class.ofPart { tool, module := mod, decl, kind, text := why }
        let why := if kind.isEmpty || why.startsWith kind then why else s!"{kind}: {why}"
        out := out.push { t with failureClass := some c.name, why := some why }
  for (decl, m, text) in errors do
    -- A refusal record's message, or the error's text, that a recorded failure already carries.
    let msg := refusalMessage text
    if out.any (fun t => t.status != .checked && ((t.why.getD "").endsWith text || (t.why.getD "").endsWith msg)) then
      continue
    let (c, kind) := ofError decl text
    -- What follows from the part's first refusal by a check (the axiom check of the declaration
    -- whose proof it stopped or that the kernel did not accept, the tactic's own summary) has that
    -- refusal's class.
    let c := match primary with
      | some p => if followsFromFailure theorems p c kind text then p else c
      | none => c
    let name := if decl.isAnonymous then mod else toString decl
    let status := if kind.isEmpty then TheoremStatus.failed else .refused
    let err : LeanError := { file := m.fileName, line := m.pos.line, column := m.pos.column, message := text }
    out := out.push { name, status, why := some text, failureClass := some c.name, error := some err }
  return out

/-- One failure of a negative control's run, where it is credited: the report's module, the
theorem that failed (`none` for the module itself: an error outside any declaration the part
named) and its class. A mutant's obligation (`Certify.Negative.Obligation`) is met by a failure of
the expected class at its module and theorem. -/
structure NegativeFailure where
  module : String
  «theorem» : Option String
  «class» : Class
  deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- The `negative` probe of a negative control's report: its id and expected class, and every
failure the run produced, each at its module and theorem. -/
structure NegativeProbe where
  id : String
  expected_class : String
  failed : Array NegativeFailure
  deriving ToJson, FromJson, Inhabited

/-- The `negative` probe of the report of `module` with these theorems: each one not checked, with
its class. -/
def negativeProbe (neg : Negative) (module : String) (theorems : Array TheoremResult) : NegativeProbe :=
  let failed := theorems.filterMap fun t =>
    match t.status, t.failureClass.bind Class.ofName? with
    | .checked, _ | _, none => none
    | _, some c => some { module, «theorem» := if t.name == module then none else some t.name, «class» := c }
  { id := neg.id, expected_class := neg.expectedClass, failed }

/-- Runs a part on the request at `path` (relative to the working directory), and writes its
report. An exception the part does not catch is recorded as a failed theorem named for the
module, then rethrown, so the module fails and the report still says why. The part elaborates
synchronously (`Elab.async` off), so every error its declarations log is in its log, and so in
its report with its class (`classify`), before the report is written. -/
def runPart (tool : String) (path : String) (k : PartM Unit) : CommandElabM Unit := do
  let (req, dir, reqSha) ← (readRequestOnce path : IO _)
  let module := (← getEnv).mainModule
  let state ← IO.mkRef ({} : PartState)
  -- The part's budget (its module's entry in the request's `lean.budgets`, else the request's own
  -- limits) holds for everything the part elaborates: the options, and the recursion depth the command
  -- state keeps beside them (which `set_option` sets, and which every `CoreM` step of the command reads),
  -- restored after the part.
  let budget := partBudget req module
  let opts (o : Options) : Options :=
    let o := Elab.async.set (maxHeartbeats.set o budget.heartbeats) false
    match budget.maxRecDepth with
    | some d => maxRecDepth.set o d
    | none => o
  let depth0 := (← get).maxRecDepth
  let start ← messageCount
  declSpans.set #[]
  let failure ← withScope (fun sc => { sc with opts := opts sc.opts }) do
    if let some d := budget.maxRecDepth then modify fun s => { s with maxRecDepth := d }
    try k.run { req, dir, budget, state }; pure none catch e => pure (some e)
  modify fun s => { s with maxRecDepth := depth0 }
  let spans ← declSpans.get
  let mut errors : Array (Name × Message × String) := #[]
  for (m, i) in ((← get).messages.toList.drop start).zipIdx do
    if m.severity == .error then
      let decl := match spans.findRev? (fun (a, b, _) => a ≤ start + i && start + i < b) with
        | some (_, _, n) => n
        | none => .anonymous
      errors := errors.push (decl, m, ← m.data.toString)
  if let some e := failure then
    let text ← e.toMessageData.toString
    let pos := (← getFileMap).toPosition (e.getRef.getPos?.getD 0)
    errors := errors.push (.anonymous, { fileName := (← getFileName), pos, data := text }, text)
  let s ← state.get
  let theorems := classify tool module s.theorems errors
  let probes := match req.negative with
    | some neg => s.probes ++ [("negative", toJson (negativeProbe neg s!"{module}" theorems))]
    | none => s.probes
  -- What the part read: the request itself (the digest of the bytes it was decoded from) and every
  -- document, each with its SHA-256, so the driver's binding check ties the elaborated terms to
  -- exactly those bytes.
  let docs : Array DocumentRef := #[{ kind := "certify_request", path, sha256 := reqSha }] ++ s.documents
  -- The budget the part ran within, and whether it is its module's or the request's.
  let budgetProbe : BudgetProbe :=
    { heartbeats := budget.heartbeats, max_rec_depth := budget.maxRecDepth.getD depth0, source := budget.source }
  let reportDir := certify.reportDir.get (← getOptions)
  let report ← if reportDir.isEmpty then pure (reportPath dir req module) else do
    IO.FS.createDirAll reportDir
    pure ((reportDir : System.FilePath) / s!"{module}.report.json")
  writeDocument report "lean_report" (toJson
    ({ module := s!"{module}", tool, theorems, probes := probes ++ [("budget", toJson budgetProbe), ("documents", toJson docs)] } : LeanReport))
  if let some e := failure then throw e

end Certify
