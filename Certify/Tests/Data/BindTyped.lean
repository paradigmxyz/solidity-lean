import Certify.Command
import Certify.Data.Documents

/-! Tests that a document is bound to the request on the body the part decodes, once: the binding
reads what the decoded structure says the document is about (`Schema.AboutContract`), not a
second decoding of the body. The fixture `interface` (of `Entry`) for a request that certifies
`Entry` is read into `Doc.Interface`, which keeps its contract; read into a structure that does
not keep it (`FunctionsOnly`), it is refused, in a part (`PartM.document?`) and in `IO`
(`Doc.read?`), since nothing then binds it; and the same document for a request that certifies
`Other` is refused as about `Entry`. -/

open Lean Certify Certify.Data Certify.Schema

namespace Certify.Tests.Data.BindTyped

def tdir : System.FilePath := ".lake/certify-data-bind-typed"

/-- An `interface` body's functions, without the contract the body is about. -/
structure FunctionsOnly where
  functions : Array Json
  deriving FromJson

def fixtureBody (path kind : String) : IO Json := do
  readChecked path kind (Sha256.hexDigest (← IO.FS.readBinFile path))

/-- Writes the case `name`: the fixture `interface` and a request for `contract` naming it. -/
def writeCase (name contract : String) : IO Unit := do
  let d := tdir / name
  IO.FS.createDirAll d
  writeDocument (d / "interface.json") "interface" (← fixtureBody "Certify/Tests/fixtures/interface.json" "interface")
  let isha := Sha256.hexDigest (← IO.FS.readBinFile (d / "interface.json"))
  writeDocument (d / "certify_request.json") "certify_request" (Json.mkObj [("name", name),
    ("contract", contract), ("module", name), ("tier", "compiled"),
    ("source", Json.mkObj [("path", "interface.json"), ("sha256", isha)]),
    ("documents", Json.arr #[Json.mkObj [("kind", "interface"), ("path", "interface.json"), ("sha256", isha)]]),
    ("constructor_args", Json.arr #[]),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])

#eval show IO Unit from do
  writeCase "entry" "Entry"
  writeCase "other" "Other"

/-- What reading the case's `interface` gives, in `IO`, as `read` reads it. -/
def outcome (read : CertifyRequest → System.FilePath → IO Bool) (case : String) : IO String := do
  let (req, dir) ← readRequest (tdir / case / "certify_request.json")
  try
    return if ← read req dir then "read" else "none"
  catch e =>
    let e := toString e
    if (e.splitOn "without the contract it is about").length > 1 then return "refused: not bound"
    if (e.splitOn "is about \"Entry\"").length > 1 then return "refused: about Entry"
    return s!"refused: {e}"

/-- info: Interface, Entry: read
FunctionsOnly, Entry: refused: not bound
Interface, Other: refused: about Entry -/
#guard_msgs in #eval show IO Unit from do
  let asInterface (req : CertifyRequest) dir : IO Bool :=
    return (← Doc.read? Doc.Interface req dir "interface").isSome
  let asFunctions (req : CertifyRequest) dir : IO Bool :=
    return (← Doc.read? FunctionsOnly req dir "interface").isSome
  IO.println s!"Interface, Entry: {← outcome asInterface "entry"}"
  IO.println s!"FunctionsOnly, Entry: {← outcome asFunctions "entry"}"
  IO.println s!"Interface, Other: {← outcome asInterface "other"}"

/-- Reads the case's `interface` into `FunctionsOnly` in a part. -/
syntax "certify_bind_typed " str : command
elab_rules : command
  | `(certify_bind_typed $r) => runPart "bind" r.getString do
    let some f ← PartM.document? FunctionsOnly "interface" | throwError "no interface"
    PartM.record { name := "functions", status := .checked, statement := some s!"{f.functions.size} functions" }

-- In a part: refused, and the part declares and records nothing as checked.
#guard_msgs (drop error) in
certify_bind_typed ".lake/certify-data-bind-typed/entry/certify_request.json"
run_cmd do
  let p := tdir / "entry" / "Certify.Tests.Data.BindTyped.report.json"
  let r ← IO.FS.readFile p
  IO.FS.removeFile p
  unless (r.splitOn "without the contract it is about").length > 1 && (r.splitOn "\"status\": \"checked\"").length == 1 do
    throwError "entry: the part read the interface unbound: {r}"

end Certify.Tests.Data.BindTyped
