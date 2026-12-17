import Certify.Command
import Certify.Frontend.Command
import Certify.Frontend.Closure

/-!
# `#certify source "<request>"`

The source part of a run: the module `Certified/<name>/Source.lean`, whose body is

    #certify source "<request>"

reads the request's `solc_ast` document (its SHA-256 checked against the request, its version and
form by the schema's reader, `Certify.Schema`), binds it to the request's source
(`bindSource`), checks that
the pinned solc wrote it, translates solc's AST of the request's contract (`translate`) and adds
the source module's constants in namespace `Certified.<name>.Src`, as `certify_source` does.
Its report records the translation as a probe (`source`) and the digests it is bound to
(`source_binding`), or the refusal (status `refused`, class the refusal's) before the module
fails.

The AST is read only through the request: the one `solc_ast` document the request names, by the
SHA-256 it names. Lean runs no solc, so the document's own record of its source (`source.sha256`)
is a label until it is bound: it must be the request's source's SHA-256, and the request's source
file (its path relative to the request, read once) must hold bytes with that SHA-256. A closure
run's listing must list its entry with that same SHA-256; every listed file's bytes are checked
against the listing when the closure is loaded (`Closure.checkFiles`). What this rests on: the
driver wrote the request and the `solc_ast` document it names from the pinned solc's output on
the source's bytes; a request naming a forged document by that document's own SHA-256 is outside
this check.

A run of a frozen import closure (a 2.4 `solc_ast` with a `closure`, and a request naming its
`source_closure_sha256`) translates the closure's units joined into one source unit
(`Closure.translateDoc`), adds `importedClosureSha256` and `importedClosureSources`, and proves
`importedClosureSha256_eq_request : importedClosureSha256 = "<the request's source_closure_sha256>"`
by `rfl`, which the kernel checks: a request whose digest is not the closure's fails to build.
-/

namespace Certify.Frontend

open Lean Elab Command Certify Closure

/-- A unit's `absolutePath`. -/
structure UnitPath where
  absolutePath : Option String := none
  deriving FromJson

/-- The AST of a `solc_ast` document, after checking the solc that wrote it. -/
def solcAstOf (d : SolcAstDoc) : M (String × Json) := do
  checkPin d
  match d.ast with
  | ast@(.obj _) =>
    match (fromJson? ast : Except String UnitPath).toOption.bind (·.absolutePath) with
    | some p => return (p, ast)
    | none => refuse "input" "SourceUnit missing absolutePath"
  | _ => refuse "input" "the solc_ast document holds no AST"

/-- The translation a request's `solc_ast` document `d` gives in namespace `ns`, its references
relative to `dir`: the document's own AST (`solcAstOf`, `translate`) when it holds no closure and
the request names no `source_closure_sha256`, the joined closure (`Closure.translateDoc`) when it
holds one and the request names a digest, and a refusal when only one of them is there. -/
def translateRequest (dir : System.FilePath) (req : Schema.CertifyRequest) (d : SolcAstDoc) (ns : String) :
    IO (Except Refusal Translation) :=
  match d.closure, req.sourceClosureSha256 with
  | none, none => pure do
    let (src, ast) ← solcAstOf d
    translate ast.compress.utf8ByteSize src ast req.contract ns
  | some cl, some _ => Closure.translateDoc dir d cl req.contract ns
  | some _, none =>
    pure (refuse "input" "the solc_ast document holds a source closure, and the request names no source_closure_sha256")
  | none, some _ =>
    pure (refuse "input" "the request names a source_closure_sha256, and its solc_ast document holds no source closure")

/-- A file a source part is bound to: its path (relative to the request) and SHA-256. -/
structure BoundFile where
  path : String
  sha256 : String
  deriving ToJson, FromJson, Repr, BEq

/-- A closure run's part of a source binding: the listing's digest, its entry as listed (path and
SHA-256: the request's source's), and how many sources it lists (each checked against its
SHA-256 when the closure is loaded). -/
structure ClosureBinding where
  source_closure_sha256 : String
  entry : BoundFile
  sources : Nat
  deriving ToJson, FromJson, Repr, BEq

/-- What a source part's translation is bound to (its report's `source_binding` probe): the
request's source (the path and SHA-256 the request names, which the bytes read there have), the
`solc_ast` document the request names (path and SHA-256), the SHA-256 of the source the document
says it is solc's AST of (the request's source's), and a closure run's listing. -/
structure SourceBinding where
  source : BoundFile
  solc_ast : BoundFile
  ast_source_sha256 : String
  closure : Option ClosureBinding
  deriving ToJson, FromJson, Repr, BEq

/-- Binds the request's `solc_ast` document `d` (read through the request: `ref` names it, with
the SHA-256 its bytes have) to the request's source, whose file holds `bytes` (or why they could
not be read): the document is solc's AST of a source with the request's source's SHA-256, the
bytes have that SHA-256, and a closure run's listing lists its entry with it. -/
def bindSource (req : Schema.CertifyRequest) (ref : Schema.DocumentRef) (d : SolcAstDoc)
    (bytes : Except String ByteArray) : M SourceBinding := do
  let src := req.source
  unless d.source.sha256 == src.sha256 do
    refuse "input" s!"the request's solc_ast document {ref.path} is solc's AST of a source with SHA-256 {d.source.sha256}, not {src.sha256}, the request's source {src.path}"
  let bytes ← match bytes with
    | .ok b => pure b
    | .error e => refuse "input" s!"the request's source {src.path} cannot be read: {e}"
  let sha := Certify.Sha256.hexDigest bytes
  unless sha == src.sha256 do
    refuse "input" s!"the request's source {src.path} holds bytes with SHA-256 {sha}, not the {src.sha256} the request names"
  let closure ← match d.closure with
    | none => pure none
    | some cl =>
      let l := cl.listing
      let some e := l.sources.find? (·.path == l.entry)
        | refuse "input" s!"the closure's entry {l.entry} is not a source it lists"
      unless e.sha256 == src.sha256 do
        refuse "input" s!"the closure lists its entry {l.entry} with SHA-256 {e.sha256}, not {src.sha256}, the request's source {src.path}"
      pure (some { source_closure_sha256 := l.source_closure_sha256, entry := { path := e.path, sha256 := e.sha256 },
                   sources := l.sources.size })
  return { source := { path := src.path, sha256 := sha }, solc_ast := { path := ref.path, sha256 := ref.sha256 },
           ast_source_sha256 := d.source.sha256, closure }

/-- The bytes of the request's source file, relative to the request's directory `dir`, read once,
or why they could not be read. -/
def readSourceBytes (dir : System.FilePath) (req : Schema.CertifyRequest) : IO (Except String ByteArray) := do
  try return .ok (← IO.FS.readBinFile (dir / req.source.path))
  catch e => return .error (toString e)

/-- Proves `importedClosureSha256_eq_request` in `ns`: the module's closure digest is the request's,
by `rfl`; whether it checked: a theorem whose value is free of `sorryAx` (one whose proof failed is
added, if at all, without a value or resting on `sorryAx`, beside the error that fails the module). -/
def addClosureBinding (ns : Lean.Name) (requested : String) : CommandElabM Bool := do
  let thm := ns ++ `importedClosureSha256_eq_request
  let lhs := mkIdent (ns ++ `importedClosureSha256)
  withDecl thm <| elabCommand (← `(theorem $(mkIdent thm) : $lhs = $(quote requested) := rfl))
  return match (← getEnv).find? thm with
    | some (.thmInfo t) => !t.value.hasSorry
    | _ => false

syntax (name := certifySourcePart) "certify_source " str : command

@[command_elab certifySourcePart] def elabCertifySourcePart : CommandElab := fun stx => do
  match stx with
  | `(certify_source $r:str) => runPart "certify source" r.getString do
    let c ← read
    let ns : Lean.Name := `Certified ++ Lean.Name.mkSimple c.req.name ++ `Src
    let some d ← PartM.document? SolcAstDoc "solc_ast" | throwError "the request names no solc_ast document"
    let some ref := c.req.documents.find? (·.kind == "solc_ast") | throwError "the request names no solc_ast document"
    let bytes ← (readSourceBytes c.dir c.req : IO _)
    let result : Except Refusal Translation ← match bindSource c.req ref d bytes with
      | .error r => pure (.error r)
      | .ok b => do
        PartM.probe "source_binding" (toJson b)
        let t ← (translateRequest c.dir c.req d ns.toString : IO _)
        pure t
    match result with
    | .error r =>
      PartM.record { name := s!"{ns}.importedSourceUnit", status := .refused, why := some r.message,
                     failureClass := some r.kind }
      throwError r.toJson.compress
    | .ok t =>
      liftM (m := CommandElabM) (addSource ns t)
      let closureProbe : List (String × Json) := match t.closure with
        | none => []
        | some (digest, sources) => [("closure", Json.mkObj [("sha256", digest), ("sources", sources.length)])]
      let fields : List (String × Json) := [("namespace", toString ns), ("sourceName", t.sourceName),
        ("contracts", toJson (t.contracts.toList.map (·.name))), ("selected", t.selected),
        ("items", t.items.length)]
      PartM.probe "source" (Json.mkObj (fields ++ closureProbe))
      if let (some (digest, _), some requested) := (t.closure, c.req.sourceClosureSha256) then
        let thm := ns ++ `importedClosureSha256_eq_request
        let ok ← liftM (m := CommandElabM) (addClosureBinding ns requested)
        let why : Option String := if ok then none else
          some s!"the closure's digest {digest} is not the request's source_closure_sha256 {requested}"
        let status : Schema.TheoremStatus := if ok then .checked else .failed
        PartM.record { name := toString thm, status, why,
                       statement := some s!"{ns}.importedClosureSha256 = {requested.quote}" }
  | _ => throwUnsupportedSyntax

macro_rules | `(#certify source $r) => `(certify_source $r)

end Certify.Frontend
