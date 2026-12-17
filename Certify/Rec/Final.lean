import Lean.Data.Json
import Certify.Loop.Record
import Certify.Schema.Document

/-!
# The self-recursive route's program table and refusals

The recursion route publishes a final theorem for a self-recursive function only when solidity-lean
has that function's measure-induction proofs (`Verify/Phase3/RecSource`). This module holds what the
route decides before any proof is built:

* `programs`: the programs that have recursion proofs, keyed by contract and recursive function, with
  the modules and constants of each (the source proofs, the cut-point stage proofs, the statement's
  inputs and the joined theorem);
* `route`: which function of a contract takes the route, from the contract's recursion cycles and
  the documentation of its functions (the `@custom:decreases` measure);
* `program`: the program of a function, or the refusal at step `program`;
* `shapeJson`: the statement's inputs as the published statement reads them;
* `manifestKey` and `exportProblem`: when a run's stage export is the pinned one the stage proofs
  are about (exactly the program's stage files, each byte for byte, the manifest's argument list up
  to order).

Every refusal is a `Refusal` whose rendering is one compact JSON object
`{"ok":false,"step":…,"reason":…}`; commands throw it as their error message and the command line
prints it and exits 2.

The recursion cycles of a contract (on its linearization and the sibling library and free functions
it runs inline) and their `@custom:decreases` measures are read from the solc AST by the front end
and arrive as a `source_facts` document (`SourceFacts`): SolidCore's AST carries no NatSpec.
-/

namespace Certify.Rec.Final

open Lean

/-- Why the run publishes no recursion final theorem, and at which step. -/
structure Refusal where
  step : String
  reason : String
  deriving Repr, BEq, Inhabited

/-- The refusal as the JSON record commands report. -/
def Refusal.toJson (r : Refusal) : Json := Certify.Loop.StepRefusal.json r.step r.reason

/-- The refusal as one compact JSON line: the error message of a refusing command. -/
def Refusal.render (r : Refusal) : String := r.toJson.compress

/-- The statement's inputs for a program: the published statement is
`∃ c, contract = .ok c ∧ Shapes.Certified (sourceSem fuel) c code valid allowed post gas`. -/
structure Shape where
  kind : String
  contract : Name
  fuel : Name
  sourceSem : Name
  valid : Name
  allowed : Name
  post : Name
  nonvacuous : Name
  /-- The gas bound as a constant of type `Call → Nat`. -/
  gasFn : Name
  /-- The same bound in the interchange record's notation (its `gas` field), unchanged. -/
  gasText : String
  env : List String
  spec : String
  proof : Name
  excluded : List String
  deriving Repr, Inhabited

/-- A program that has recursion proofs. -/
structure Program where
  contract : String
  fname : String
  astModule : Name
  /-- The SHA-256 of the Solidity source the AST module is the front end's AST of (the digest its
  `importedSourceName` carries): the source a request for the program must name. -/
  sourceSha256 : String
  exportDir : String
  /-- The files of the pinned export, by name: its `Manifest.lean` and the stage modules the stage
  proofs are about. A run's export must be exactly these files (`exportProblem`). -/
  stageFiles : List String
  pinnedBytes : Name
  pinnedModule : Name
  sourceModules : List Name
  stageModules : List Name
  specModules : List Name
  proofModule : Name
  shape : Shape
  deriving Repr, Inhabited

/-- RecSum's `sum`: `Verify/Phase3/RecSource` (source proofs by induction on `n`) and
`Verify/Phase3/RecSum` (the pinned export and its cut-point stage proofs). -/
def recSum : Program where
  contract := "RecSum"
  fname := "sum"
  astModule := `Verify.Phase3.RecSource.Ast
  sourceSha256 := "81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f"
  exportDir := "Verify/Phase3/RecSum/gen/RecSum"
  stageFiles := ["Bytecode.lean", "Evm1.lean", "Evm2.lean", "Evm3.lean", "Evm4.lean", "Evm5.lean",
    "Evm6.lean", "Manifest.lean", "Mir1.lean", "Sched.lean", "Stage0.lean"]
  pinnedBytes := `SolarTV.Export.RecSum.bytecode
  pinnedModule := `Verify.Phase3.RecSum.gen.RecSum.Bytecode
  sourceModules := [`Verify.Phase3.RecSource.Ast, `Verify.Phase3.RecSource.Source,
    `Verify.Phase3.RecSource.Runs, `Verify.Phase3.RecSource.Total, `Verify.Phase3.RecSource.Join]
  stageModules := [`Verify.Phase3.RecSum.Proofs.Stages, `Verify.Phase3.RecSum.Proofs.Execution,
    `SolidCore.Refinement.Solar.AssembleRecWithin, `Verify.Phase3.RecSource.Gas]
  specModules := [`Verify.Phase3.RecSource.CertSpec]
  proofModule := `Verify.Phase3.RecSource.Certified
  shape := {
    kind := "certified"
    contract := `Verify.Phase3.RecSource.contract?
    fuel := `Verify.Phase3.RecSource.fuel
    sourceSem := `SolidCore.Refinement.Generic.Loop.solidCoreRuntime
    valid := `Verify.Phase3.RecSource.Cert.Valid
    allowed := `Verify.Phase3.RecSource.Cert.Allowed
    post := `Verify.Phase3.RecSource.Cert.Post
    nonvacuous := `Verify.Phase3.RecSource.Cert.nonvacuous
    gasFn := `Verify.Phase3.RecSource.Cert.gas
    gasText := "fun call => 618800 * (2 * (SolarTV.Machine.calldataWord call 4).toNat + 4) + 9"
    env := []
    spec := "a Lean specification (Verify.Phase3.RecSource.Cert.Post) written for total's " ++
      "@custom:ensures n <= 64 ==> result == n * (n + 1) / 2, not solar-verify's export; the valid " ++
      "calls are its @custom:succeeds-if domain (msg.value == 0 && n <= 64) and the allowed status " ++
      "is success"
    proof := `Verify.Phase3.RecSource.Cert.shape_ok
    excluded := [
      "calls: total(a) with a <= 64, no value, any storage; calls with a > 64 (the source " ++
        "reverts) and other call data are outside the statement",
      "gas: the bound is 618800 * (2 * a + 4) + 9 (at most 81681609); below it the bytecode may " ++
        "run out of gas, which equivalence admits as a failure that changes nothing",
      "frame: one caller (Target.message's), the runtime code only; deployment is not covered",
      "source model trusted: SolidCore's checked RecSum (Verify.Phase3.RecSource.contract?, the " ++
        "front end's AST of the source, bound by rec_source.py) is the meaning of RecSum.sol " ++
        "(frontend trust boundary)",
      "proof route: the recursion proofs (RecSource.Runs.sum_runs, RecSource.Gas.fn_steps) are " ++
        "RecSum's own; the route refuses any other recursive body"]
  }

/-- The programs whose recursion proofs exist. -/
def programs : List Program := [recSum]

/-- The program of CONTRACT's FNAME, or the refusal at step `program`. -/
def program (contract fname : String) : Except Refusal Program :=
  match programs.find? (fun p => p.contract == contract && p.fname == fname) with
  | some p => .ok p
  | none =>
    let have_ := ", ".intercalate (programs.map fun p => s!"{p.contract}.{p.fname}")
    .error { step := "program", reason := s!"no source proof for {contract}.{fname}: the recursion " ++
      s!"route has the measure-induction proofs of {have_} only (Verify/Phase3/RecSource); a " ++
      "generator for other bodies is open" }

/-! ## Which function takes the route -/

/-- A source span (`interface::Span`). -/
structure Span where
  file : String
  start : Nat
  «end» : Nat
  line : Nat
  column : Nat
  deriving FromJson, ToJson, Inhabited, Repr

/-- One recursion cycle of the posted `source_facts` document: the functions on the cycle (from
the first reached, each `Contract.f` or a free function's name) and the `@custom:decreases` measure
the first declares, if any, with its span. -/
structure Recursion where
  functions : List String
  decreases : Option String := none
  span : Span
  deriving FromJson, ToJson, Inhabited

/-- A construct outside the certified subset (`source_facts`'s `features`). -/
structure Feature where
  feature : String
  span : Span
  detail : String
  creation_only : Bool
  deriving FromJson, ToJson, Inhabited

/-- What the route reads of a `source_facts` document's body: its contract, recursion cycles and
features (its `loops` belong to the loop routes; the reader checks the whole body against the
schema's form before it decodes these fields). -/
structure SourceFacts where
  contract : String
  recursion : List Recursion
  features : List Feature
  deriving FromJson, ToJson, Inhabited

instance : Certify.Schema.AboutContract SourceFacts := ⟨(.contract ·.contract)⟩

/-- A `source_facts` document's body, checked against the schema's form (every field, and no
other) before it is read. -/
def SourceFacts.ofBody (b : Json) : Except String SourceFacts := do
  Certify.Schema.checkForm "source_facts" Certify.Schema.Form.sourceFacts b
  fromJson? b

/-- A `source_facts` document's text: its keys checked for duplicates, its envelope opened. -/
def SourceFacts.parse (text : String) : Except String SourceFacts := do
  let j ← Certify.Schema.parseDocument text
  SourceFacts.ofBody (← Certify.Schema.openEnvelope "source_facts" j)

/-- The function that takes the route and its measure. -/
structure Route where
  fname : String
  measure : String
  deriving Repr, BEq, Inhabited

instance : ToJson Route where
  toJson r := Json.mkObj [("function", r.fname), ("measure", r.measure)]

private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 11 || c.toNat == 12 || c.isWhitespace

private def startsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => a == b && startsWithChars as bs

private def trimWs (cs : List Char) : List Char :=
  ((cs.dropWhile isWs).reverse.dropWhile isWs).reverse

/-- The first `@custom:decreases M` of a documentation text: the marker, at least one whitespace
character, then the rest of the line from its first non-blank character, trimmed (the measure).
The front end that writes `source_facts` reads the measure this way. -/
def decreases (doc : String) : Option String :=
  let marker := "@custom:decreases".toList
  let rec go : List Char → Option String
    | [] => none
    | cs@(_ :: rest) =>
      if startsWithChars cs marker then
        let after := cs.drop marker.length
        let ws := after.takeWhile isWs
        let tail := after.drop ws.length
        if ws.isEmpty || tail.isEmpty then go rest
        else some (String.ofList (trimWs (tail.takeWhile (· != '\n'))))
      else go rest
  go doc.toList

/-- A function's name without its contract: `RecSum.sum` ↦ `sum`. -/
def bareName (f : String) : String :=
  match f.splitOn "." with
  | [] => f
  | parts => parts.getLast!

/-- The route's function of the contract, `none` when the source has no recursion; refuses at step
`recursion` for recursion the route does not take: a call through an internal function value
(VALUES), not exactly one function calling itself, or a function without a measure. -/
def route (cycles : List Recursion) (values : Bool := false) : Except Refusal (Option Route) := do
  if cycles.isEmpty && !values then return none
  if values then
    throw { step := "recursion", reason := "a call through an internal function value" }
  match cycles with
  | [{ functions := [f], decreases := d, .. }] =>
    let fname := bareName f
    match (d.map fun m => String.ofList (trimWs m.toList)).filter (!·.isEmpty) with
    | some measure => return some { fname, measure }
    | none =>
      throw { step := "recursion", reason := s!"{fname} calls itself without a @custom:decreases measure" }
  | cs =>
    throw { step := "recursion", reason := "not exactly one function calling itself: " ++
      "; ".intercalate (cs.map fun c => " and ".intercalate (c.functions.map bareName)) }

/-- What the route decides before building anything, from the source's facts: the function and its
program, refusing at `recursion` (including a source without recursion) or `program`. -/
def plan (facts : SourceFacts) : Except Refusal (Route × Program) := do
  let some r ← route facts.recursion
    | throw { step := "recursion", reason := "the source has no recursion" }
  let p ← program facts.contract r.fname
  return (r, p)

/-! ## The statement's inputs -/

private def nameStr (n : Name) : String := n.toString

/-- The interchange record of the statement's inputs (shape.json), with the program's modules. -/
def shapeJson (p : Program) : Json :=
  let s := p.shape
  Json.mkObj [
    ("kind", s.kind), ("contract", nameStr s.contract), ("fuel", nameStr s.fuel),
    ("source_sem", nameStr s.sourceSem), ("valid", nameStr s.valid),
    ("allowed", nameStr s.allowed), ("post", nameStr s.post),
    ("nonvacuous", nameStr s.nonvacuous), ("gas", s.gasText), ("env", toJson s.env),
    ("spec", s.spec), ("proof", nameStr s.proof), ("excluded", toJson s.excluded),
    ("spec_modules", toJson (p.specModules.map nameStr)),
    ("pinned_bytes", nameStr p.pinnedBytes), ("pinned_module", nameStr p.pinnedModule),
    ("proof_module", nameStr p.proofModule)]

/-- The program's record (everything the table holds, names as strings). -/
def programJson (p : Program) : Json :=
  Json.mkObj [
    ("contract", p.contract), ("function", p.fname), ("ast_module", nameStr p.astModule),
    ("export_dir", p.exportDir), ("stage_files", toJson p.stageFiles),
    ("pinned_bytes", nameStr p.pinnedBytes),
    ("pinned_module", nameStr p.pinnedModule),
    ("source_modules", toJson (p.sourceModules.map nameStr)),
    ("stage_modules", toJson (p.stageModules.map nameStr)),
    ("spec_modules", toJson (p.specModules.map nameStr)),
    ("proof_module", nameStr p.proofModule), ("shape", shapeJson p)]

/-! ## The pinned stage export -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def u4 (n : Nat) : String :=
  String.ofList [hexDigit (n / 4096 % 16), hexDigit (n / 256 % 16), hexDigit (n / 16 % 16),
    hexDigit (n % 16)]

/-- A string as a JSON string literal with ASCII output, escaped as Python's `json.dumps` does. -/
def jsonAsciiString (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    let n := c.toNat
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\r' then out := out ++ "\\r"
    else if c == '\t' then out := out ++ "\\t"
    else if n == 8 then out := out ++ "\\b"
    else if n == 12 then out := out ++ "\\f"
    else if n < 0x20 || (0x7e < n && n < 0x10000) then out := out ++ "\\u" ++ u4 n
    else if n ≥ 0x10000 then
      let m := n - 0x10000
      out := out ++ "\\u" ++ u4 (0xD800 + m / 1024) ++ "\\u" ++ u4 (0xDC00 + m % 1024)
    else out := out.push c
  return out ++ "\""

/-- The body of a double-quoted literal up to its closing quote, escapes kept as written. -/
private def litBody : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '"' :: r, b => some (b.reverse, r)
  | '\\' :: x :: r, b => litBody r (x :: '\\' :: b)
  | ['\\'], _ => none
  | x :: r, b => litBody r (x :: b)

/-- The double-quoted string literals of a text, their contents as written. -/
private partial def quoted (cs : List Char) (acc : Array String) : Array String :=
  match cs with
  | [] => acc
  | '"' :: rest =>
    match litBody rest [] with
    | some (b, r) => quoted r (acc.push (String.ofList b))
    | none => quoted rest acc
  | _ :: rest => quoted rest acc

private def findClose : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | ']' :: '\n' :: r, b => some (b.reverse, r)
  | c :: r, b => findClose r (c :: b)

/-- A manifest's text with its solar argument list in sorted order: the driver passes the source
before the options and the pinned export was made with it after them; every other line is compared
byte for byte. -/
def manifestKey (text : String) : String :=
  let head := "def arguments : List String :=\n  [".toList
  let rec scan : List Char → List Char → Bool → Option String
    | [], _, _ => none
    | cs@(c :: rest), pre, atLineStart =>
      let hit := if atLineStart && startsWithChars cs head then
          match findClose (cs.drop head.length) [] with
          | some (inner, after) =>
            let args := (quoted inner #[]).qsort (· < ·)
            some (String.ofList pre.reverse ++ "def arguments (sorted) : [" ++
              ", ".intercalate (args.toList.map jsonAsciiString) ++ "]\n" ++ String.ofList after)
          | none => none
        else none
      match hit with
      | some r => some r
      | none => scan rest (c :: pre) (c == '\n')
  (scan text.toList [] true).getD text

private def pyRepr (xs : List String) : String :=
  "[" ++ ", ".intercalate (xs.map fun x => "'" ++ x ++ "'") ++ "]"

/-- The names of a list of files, sorted. -/
private def sortedNames (fs : List String) : List String := (fs.toArray.qsort (· < ·)).toList

/-- Why a run's stage files RUN are not the pinned export PINNED (each a list of file name and
text), or `none`: both are exactly the program's inventory EXPECTED (`Program.stageFiles`: its
`Manifest.lean` and at least one stage module), each file the same text, `Manifest.lean` up to
its argument order. An empty pinned directory, a pinned export without its `Manifest.lean`, an
inventory without a stage module, and a directory holding only some of the stage modules (a
`Manifest.lean` alone included) bind nothing and are refused. -/
def exportProblem (exportDir : String) (expected : List String) (run pinned : List (String × String)) :
    Option String :=
  let want := sortedNames expected
  if pinned.isEmpty then some s!"the pinned export {exportDir} has no stage files" else
  if !pinned.any (·.1 == "Manifest.lean") then some s!"the pinned export {exportDir} has no Manifest.lean" else
  if !want.contains "Manifest.lean" || (want.filter (· != "Manifest.lean")).isEmpty ||
      (want.zip (want.drop 1)).any (fun (a, b) => a == b) then
    some s!"the program's inventory of {exportDir} is not a Manifest.lean and distinct stage modules: {pyRepr want}"
  else
  let key (p : String × String) := if p.1 == "Manifest.lean" then (p.1, manifestKey p.2) else p
  let mine := ((run.map key).toArray.qsort (·.1 < ·.1)).toList
  let theirs := ((pinned.map key).toArray.qsort (·.1 < ·.1)).toList
  if theirs.map (·.1) != want then
    some s!"the pinned export {exportDir} is not the program's stage modules: pinned {pyRepr (theirs.map (·.1))}, expected {pyRepr want}"
  else if mine.map (·.1) != want then
    some s!"stage files differ: run {pyRepr (mine.map (·.1))}, pinned {pyRepr (theirs.map (·.1))}"
  else
    (mine.zip theirs).findSome? fun (a, b) =>
      if a.2 != b.2 then some s!"{a.1} differs from the pinned {exportDir}/{a.1}" else none

/-- The program whose pinned export is EXPORT_DIR. -/
def programOfExport (exportDir : String) : Except Refusal Program :=
  match programs.find? (·.exportDir == exportDir) with
  | some p => .ok p
  | none => .error { step := "export", reason := s!"no program's pinned export is {exportDir}: " ++
      ", ".intercalate (programs.map (·.exportDir)) }

end Certify.Rec.Final
