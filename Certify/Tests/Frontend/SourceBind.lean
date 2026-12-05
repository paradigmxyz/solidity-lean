import Certify.Frontend

/-!
# The source part binds solc's AST to the request's source

`#certify source` reads the `solc_ast` document the request names (by the SHA-256 it names), and
binds it to the request's source before it translates it (`Certify.Frontend.bindSource`): the
document must be solc's AST of a source with the request's source's SHA-256, and the request's
source file, relative to the request, must hold bytes with that SHA-256. Each run here is written at
elaboration under the build directory from committed files only: the Entry source and solc's AST of
it (`fixtures/entry_f4f02513.sol`, `fixtures/solc_ast.json`), the event fixture's source and solc's
AST of it (`fixtures/sol/event_payable.sol`, `fixtures/event_payable.ast.json`, wrapped here in a
`solc_ast` document) and the closure run's files (`fixtures/closure`).

Refused: a request for the event source naming Entry's AST, every digest otherwise consistent
(`other-source`); the same for a closure run whose request names a listed source other than the
entry (`closure-other`); a request whose source file does not hold the bytes its digest names
(`bad-bytes`, `closure-bad-bytes`) or is missing (`no-source`). Accepted, with the bound digests
in the report's `source_binding` probe: Entry, the event fixture and the closure run.
-/

namespace Certify.Tests.Frontend.SourceBind

open Lean Certify.Schema

/-- Where the runs go. -/
def root : System.FilePath := ".lake/build/certify-tests/frontend-source"

/-- The committed fixtures. -/
def fixtures : System.FilePath := "Certify/Tests/Frontend/fixtures"

/-- Entry.sol's SHA-256. -/
def entrySha : String := "f4f025137b9fbabcb0e9855fc8717c5ecf415615261ec55b613b2ee7e546a2f1"

/-- The closure run's digest, its entry Top.sol's SHA-256 and lib/Base.sol's. -/
def closureSha : String := "895325a45f645166663f1812a6243c97b9058401270eea8a0c3a5cf2e5c8d33b"
def topSha : String := "d55a160e765eb78e633d121051223e7807173c3d0ba055a5189d10e902f324d7"
def baseSha : String := "cd40f5011b1ba4b2759f665eb666da6ee98a6ecb066f21e131f7739e56adeb8f"

/-- The run's name for `case`. -/
def runName (case : String) : String := s!"source_bind_{case.replace "-" "_"}"

/-- Writes the run `case` afresh: the files `files` (path in the run, bytes), and `request.json`
for the contract `contract` of the source `source` with the SHA-256 `sourceSha`, naming the
`solc_ast` document `solc_ast.json` by its bytes' SHA-256 and the closure digest `closure`. -/
def write (case : String) (files : List (String × ByteArray)) (contract source sourceSha : String)
    (closure : Option String := none) : IO Unit := do
  let dir := root / case
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  for (p, b) in files do
    let f := dir / p
    if let some d := f.parent then IO.FS.createDirAll d
    IO.FS.writeBinFile f b
  let doc ← IO.FS.readBinFile (dir / "solc_ast.json")
  let req : CertifyRequest := {
    name := runName case, contract, module := s!"Certified.{runName case}", tier := .compiled,
    source := { path := source, sha256 := sourceSha },
    documents := #[{ kind := "solc_ast", path := "solc_ast.json", sha256 := Certify.Sha256.hexDigest doc }],
    constructorArgs := #[], lean := { heartbeats := 200000, maxRecDepth := none }, report := "report.json",
    sourceClosureSha256 := closure }
  writeDocument (dir / "request.json") "certify_request" (toJson req)

/-- The bytes of a committed fixture. -/
def fixture (p : System.FilePath) : IO ByteArray := IO.FS.readBinFile (fixtures / p)

/-- The event fixture's `solc_ast` document: solc's committed AST of `sol/event_payable.sol`
(pinned solc 0.8.35, `Tests/Frontend/Context`), with that source's SHA-256. -/
def eventDoc : IO ByteArray := do
  let src ← fixture "sol/event_payable.sol"
  let ast ← IO.ofExcept (Json.parse (← IO.FS.readFile (fixtures / "event_payable.ast.json")))
  let body := Json.mkObj [
    ("source", toJson ({ path := "event_payable.sol", sha256 := Certify.Sha256.hexDigest src } : SourceFile)),
    ("solc", Json.mkObj [("version", Certify.Frontend.Closure.pinnedSolc.1),
      ("sha256", Certify.Frontend.Closure.pinnedSolc.2)]),
    ("ast", ast), ("closure", Json.null)]
  return (documentText "solc_ast" body).toUTF8

/-- The closure run's frozen files. -/
def closureFiles : IO (List (String × ByteArray)) :=
  return [("solc_ast.json", ← fixture "closure/solc_ast.json"),
          ("closure/Top.sol", ← fixture "closure/closure/Top.sol"),
          ("closure/lib/Base.sol", ← fixture "closure/closure/lib/Base.sol")]

/-- A bound file of the report's `source_binding` probe. -/
structure BoundJ where
  path : String
  sha256 : String
  deriving FromJson, ToJson

/-- A closure run's part of the probe. -/
structure ClosureJ where
  source_closure_sha256 : String
  entry : BoundJ
  sources : Nat
  deriving FromJson, ToJson

/-- The report's `source_binding` probe (its fields, read here as the driver would read them). -/
structure BindingJ where
  source : BoundJ
  solc_ast : BoundJ
  ast_source_sha256 : String
  closure : Option ClosureJ
  deriving FromJson, ToJson

/-- The fields of a part's report this test reads. -/
structure Probes where
  source_binding : BindingJ
  deriving FromJson

structure ReportBody where
  probes : Probes
  deriving FromJson

/-- The `source_binding` probe of the run `case`'s report, printed, and whether the document's
SHA-256 it records is that of the run's `solc_ast.json`. -/
def binding (case : String) : IO Unit := do
  let dir := root / case
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "Certify.Tests.Frontend.SourceBind.report.json")))
  let b ← IO.ofExcept (openEnvelope "lean_report" j)
  let r ← IO.ofExcept (fromJson? b : Except String ReportBody)
  let doc ← IO.FS.readBinFile (dir / "solc_ast.json")
  let p := r.probes.source_binding
  IO.println s!"{case}: {(toJson p).compress}"
  IO.println s!"{case}: the solc_ast document's SHA-256 is the one bound: {p.solc_ast.sha256 == Certify.Sha256.hexDigest doc}"

#eval show IO Unit from do
  let entry ← fixture "entry_f4f02513.sol"
  let entryDoc ← fixture "solc_ast.json"
  let event ← fixture "sol/event_payable.sol"
  let cl ← closureFiles
  -- Genuine runs.
  write "entry" [("entry_f4f02513.sol", entry), ("solc_ast.json", entryDoc)] "Entry" "entry_f4f02513.sol" entrySha
  write "events" [("event_payable.sol", event), ("solc_ast.json", ← eventDoc)] "E" "event_payable.sol"
    (Certify.Sha256.hexDigest event)
  write "closure" cl "Top" "closure/Top.sol" topSha (closure := some closureSha)
  -- Another source's AST: the event source, named by its own SHA-256, and Entry's solc_ast.
  write "other-source" [("event_payable.sol", event), ("solc_ast.json", entryDoc)] "Entry" "event_payable.sol"
    (Certify.Sha256.hexDigest event)
  -- A closure run whose request names a listed source other than the entry.
  write "closure-other" cl "Top" "closure/lib/Base.sol" baseSha (closure := some closureSha)
  -- The request's digest is the AST's source's, and its file holds other bytes.
  write "bad-bytes" [("entry_f4f02513.sol", entry ++ "// changed\n".toUTF8), ("solc_ast.json", entryDoc)] "Entry"
    "entry_f4f02513.sol" entrySha
  write "closure-bad-bytes" (cl ++ [("Top.sol", (← fixture "closure/closure/Top.sol") ++ "// changed\n".toUTF8)])
    "Top" "Top.sol" topSha (closure := some closureSha)
  -- The request's source file is missing.
  write "no-source" [("solc_ast.json", entryDoc)] "Entry" "entry_f4f02513.sol" entrySha

end Certify.Tests.Frontend.SourceBind

/-! ## Genuine runs: bound, with the digests in the report -/

#certify source ".lake/build/certify-tests/frontend-source/entry/request.json"
#certify source ".lake/build/certify-tests/frontend-source/events/request.json"
#certify source ".lake/build/certify-tests/frontend-source/closure/request.json"

#guard Certified.source_bind_entry.Src.importedContractAccepted
#guard Certified.source_bind_events.Src.importedContractAccepted
example : Certified.source_bind_closure.Src.importedClosureSha256 =
    "895325a45f645166663f1812a6243c97b9058401270eea8a0c3a5cf2e5c8d33b" := rfl

/--
info: entry: {"ast_source_sha256":"f4f025137b9fbabcb0e9855fc8717c5ecf415615261ec55b613b2ee7e546a2f1","closure":null,"solc_ast":{"path":"solc_ast.json","sha256":"79ce24cb30f01d68239138fffdbcbceba7efeeb99812df8d785f1e568efb5b0c"},"source":{"path":"entry_f4f02513.sol","sha256":"f4f025137b9fbabcb0e9855fc8717c5ecf415615261ec55b613b2ee7e546a2f1"}}
entry: the solc_ast document's SHA-256 is the one bound: true
events: {"ast_source_sha256":"5b8169bfff643dbdc4a4bbaeb4901528b690d5a93b4e9c84cbafff78a6cc9e1c","closure":null,"solc_ast":{"path":"solc_ast.json","sha256":"ee32c059f937282a092f1337f81d39bab7f93e8c15bec62960393c462cfed0cb"},"source":{"path":"event_payable.sol","sha256":"5b8169bfff643dbdc4a4bbaeb4901528b690d5a93b4e9c84cbafff78a6cc9e1c"}}
events: the solc_ast document's SHA-256 is the one bound: true
closure: {"ast_source_sha256":"d55a160e765eb78e633d121051223e7807173c3d0ba055a5189d10e902f324d7","closure":{"entry":{"path":"Top.sol","sha256":"d55a160e765eb78e633d121051223e7807173c3d0ba055a5189d10e902f324d7"},"source_closure_sha256":"895325a45f645166663f1812a6243c97b9058401270eea8a0c3a5cf2e5c8d33b","sources":2},"solc_ast":{"path":"solc_ast.json","sha256":"7fdedf8a4b268de458e358989d495fded29ede247fd1102ba9270de98737f799"},"source":{"path":"closure/Top.sol","sha256":"d55a160e765eb78e633d121051223e7807173c3d0ba055a5189d10e902f324d7"}}
closure: the solc_ast document's SHA-256 is the one bound: true
-/
#guard_msgs in #eval show IO Unit from do
  Certify.Tests.Frontend.SourceBind.binding "entry"
  Certify.Tests.Frontend.SourceBind.binding "events"
  Certify.Tests.Frontend.SourceBind.binding "closure"

/-! ## Refused -/

/-- error: {"class":"input","message":"the request's solc_ast document solc_ast.json is solc's AST of a source with SHA-256 f4f025137b9fbabcb0e9855fc8717c5ecf415615261ec55b613b2ee7e546a2f1, not 5b8169bfff643dbdc4a4bbaeb4901528b690d5a93b4e9c84cbafff78a6cc9e1c, the request's source event_payable.sol","stage":"frontend"} -/
#guard_msgs in #certify source ".lake/build/certify-tests/frontend-source/other-source/request.json"

/-- error: {"class":"input","message":"the request's solc_ast document solc_ast.json is solc's AST of a source with SHA-256 d55a160e765eb78e633d121051223e7807173c3d0ba055a5189d10e902f324d7, not cd40f5011b1ba4b2759f665eb666da6ee98a6ecb066f21e131f7739e56adeb8f, the request's source closure/lib/Base.sol","stage":"frontend"} -/
#guard_msgs in #certify source ".lake/build/certify-tests/frontend-source/closure-other/request.json"

/-- error: {"class":"input","message":"the request's source entry_f4f02513.sol holds bytes with SHA-256 cab25fd7c0b2d260ce393d4ca1e6036b6b0e1e899455d95fcdc0de5dfbf09dc9, not the f4f025137b9fbabcb0e9855fc8717c5ecf415615261ec55b613b2ee7e546a2f1 the request names","stage":"frontend"} -/
#guard_msgs in #certify source ".lake/build/certify-tests/frontend-source/bad-bytes/request.json"

/-- error: {"class":"input","message":"the request's source Top.sol holds bytes with SHA-256 97a698fd2fca5cc7dec922241ee99167cb0320081cfbadf6a423c4a63d1ff403, not the d55a160e765eb78e633d121051223e7807173c3d0ba055a5189d10e902f324d7 the request names","stage":"frontend"} -/
#guard_msgs in #certify source ".lake/build/certify-tests/frontend-source/closure-bad-bytes/request.json"

/-- error: {"class":"input","message":"the request's source entry_f4f02513.sol cannot be read: no such file or directory (error code: 2)\n  file: .lake/build/certify-tests/frontend-source/no-source/entry_f4f02513.sol","stage":"frontend"} -/
#guard_msgs in #certify source ".lake/build/certify-tests/frontend-source/no-source/request.json"
