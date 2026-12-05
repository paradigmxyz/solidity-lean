import Certify.Schema.Document
import Certify.Schema.Sha256

/-!
# Runs for the source binding's tests

A run directory under the build directory, as the driver writes one for the recursion route: a
source, a `solc_ast` document and a `certify_request` naming both by their SHA-256. Each test
writes its runs at elaboration from the committed sources and solc's committed ASTs of them
(`Certify/Tests/Rec/Source`), so no generated file is committed for them.
-/

namespace Certify.Tests.Rec.SourceRun

open Lean Certify.Schema

/-- Where the runs go. -/
def root : System.FilePath := ".lake/build/certify-tests/rec-source"

/-- The bytes of a committed file. -/
def bytesOf (path : System.FilePath) : IO ByteArray := IO.FS.readBinFile path

/-- The bytes of the UTF-8 text `t` with every `a` replaced by `b`. -/
def replaced (t : ByteArray) (a b : String) : IO ByteArray := do
  let some s := String.fromUTF8? t | throw (IO.userError "not UTF-8")
  return (s.replace a b).toUTF8

/-- Writes the run `case`: the bytes `src` as `<srcName>`, the bytes `doc` as `solc_ast.json` and
`request.json`, the request for the contract `contract` of that source, naming the document by
`docSha` (its bytes' SHA-256 when none is given), or naming the documents `documents` instead
when given. Returns the request's path. -/
def write (case srcName : String) (src doc : ByteArray) (docSha : Option String := none)
    (contract : String := "RecSum") (documents : Option (Array DocumentRef) := none) : IO String := do
  let dir := root / case
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / srcName) src
  IO.FS.writeBinFile (dir / "solc_ast.json") doc
  let ref : DocumentRef :=
    { kind := "solc_ast", path := "solc_ast.json", sha256 := docSha.getD (Sha256.hexDigest doc) }
  let req : CertifyRequest := {
    name := s!"rec_source_{case.replace "-" "_"}", contract, module := "Certified.rec_source", tier := .certified,
    source := { path := srcName, sha256 := Sha256.hexDigest src },
    documents := documents.getD #[ref], constructorArgs := #[],
    lean := { heartbeats := 2000000, maxRecDepth := none }, report := "report.json" }
  writeDocument (dir / "request.json") "certify_request" (toJson req)
  return (dir / "request.json").toString

/-- The committed RecSum.sol and solc's committed AST of it. -/
def recSum : IO (ByteArray × ByteArray) :=
  return (← bytesOf "Certify/Tests/Rec/Source/RecSum.sol",
          ← bytesOf "Certify/Tests/Rec/Source/RecSum.solc_ast.json")

/-- RecSum.sol's SHA-256. -/
def recSumSha : String := "81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f"

/-- The empty file's SHA-256. -/
def emptySha : String := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

end Certify.Tests.Rec.SourceRun
