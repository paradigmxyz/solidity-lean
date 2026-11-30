import Lean
import Certify.Schema.Document

/-!
# `#certify <part> "<request>"`

The one command a generated module holds, besides its imports. The certify driver writes a
`certify_request` (`Certify.Schema`) and the run's modules, each `#certify <part> "<request>"`
for one part of the certification (such as the data a run exports, a stage proof, the published
statement or its proof). Each part reads the request and its documents (after their digests
check), adds its declarations as terms, and writes its `lean_report` beside the request.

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

/-- The report of the part `part` of the module `module`: beside the request's report path,
named for the module, so every module of a run has its own. -/
def reportPath (dir : System.FilePath) (req : CertifyRequest) (module : Name) : System.FilePath :=
  let base := (dir / req.report).parent.getD dir
  base / s!"{module}.report.json"

/-- The theorems and probes a part collects while it runs, written as its `lean_report`. -/
structure PartState where
  theorems : Array TheoremResult := #[]
  probes : List (String × Json) := []

/-- What a part runs in: the request, the directory its references are relative to, and the
report it accumulates. -/
structure PartCtx where
  req : CertifyRequest
  dir : System.FilePath
  state : IO.Ref PartState

abbrev PartM := ReaderT PartCtx CommandElabM

/-- Records one theorem's result. -/
def PartM.record (t : TheoremResult) : PartM Unit := do
  (← read).state.modify fun s => { s with theorems := s.theorems.push t }

/-- Records a probe the report documents. -/
def PartM.probe (k : String) (v : Json) : PartM Unit := do
  (← read).state.modify fun s => { s with probes := s.probes ++ [(k, v)] }

/-- The one document of kind `kind` the request names, read after its digest checks (and its whole
shape, for a kind with a form: `Schema.Form.ofKind?`), decoded once into `α`, the document's body as
a structure. -/
def PartM.document? (α : Type) [FromJson α] (kind : String) : PartM (Option α) := do
  let c ← read
  let some body ← (c.req.document? c.dir kind : IO _) | return none
  match fromJson? body with
  | .ok v => return some v
  | .error e => throwError "the request's {kind} document: {e}"

/-- Runs a part on the request at `path` (relative to the working directory), and writes its
report. An exception the part does not catch is recorded as a failed theorem named for the
module, then rethrown, so the module fails and the report still says why. -/
def runPart (tool : String) (path : String) (k : PartM Unit) : CommandElabM Unit := do
  let (req, dir) ← (readRequest path : IO _)
  let module := (← getEnv).mainModule
  let state ← IO.mkRef ({} : PartState)
  -- The request's Lean resource settings hold for everything the part elaborates: the options, and
  -- the recursion depth the command state keeps beside them (which `set_option` sets, and which every
  -- `CoreM` step of the command reads), restored after the part.
  let opts (o : Options) : Options :=
    let o := maxHeartbeats.set o req.lean.heartbeats
    match req.lean.maxRecDepth with
    | some d => maxRecDepth.set o d
    | none => o
  let depth0 := (← get).maxRecDepth
  let failure ← withScope (fun sc => { sc with opts := opts sc.opts }) do
    if let some d := req.lean.maxRecDepth then modify fun s => { s with maxRecDepth := d }
    try k.run { req, dir, state }; pure none catch e => pure (some e)
  modify fun s => { s with maxRecDepth := depth0 }
  if let some e := failure then
    let why ← e.toMessageData.toString
    let t : TheoremResult := { name := s!"{module}", status := .failed, why := some why }
    state.modify fun s => { s with theorems := s.theorems.push t }
  let s ← state.get
  writeDocument (reportPath dir req module) "lean_report" (toJson
    ({ module := s!"{module}", tool, theorems := s.theorems, probes := s.probes } : LeanReport))
  if let some e := failure then throw e

end Certify
