import Verify.Phase3.RecSource.Ast
import Certify.Tests.Rec.SourceForged.Probe
import Certify.Tests.Rec.SourceRun
import Certify.Tests.Rec.FinalMain
import Certify.Tests.LeanRun

/-!
# The source binding reads solc's AST only through the run's request

The reviewer's reproduction: RecSum's `solc_ast` document with its AST and solc fields kept and
every RecSum.sol digest in it (the source's SHA-256 and the one in the AST's source name) replaced
by the empty file's, and a namespace that is RecSum's front-end AST recorded under that name
(`SourceForged/Probe`), bound against an empty file. Given as a free AST path and a free source
path (A), `rec-source bind` accepted it; now no AST is read from a path a request does not name,
so that form is a usage error. Through a request, as the driver records its solc run (the request
names the source and the `solc_ast` document by their SHA-256), it is refused: the request for the
empty file that names RecSum's AST (B) names solc's AST of another source, and the forged document
put in place of the one a request names (C) does not have the SHA-256 the request names. The
genuine run binds the committed AST (D). Tests/Rec/SourceAuth refuses the reproduction's namespace
in the genuine run and requests naming no `solc_ast` document or two.

Everything here goes through `Certify.Rec.Source.runCli`, as `lake exe certify rec-source` runs it,
so the same file runs on the commit before the fix (where A is accepted). Each call imports the
committed module afresh, so each runs in a process of its own (`lean --run` of
Certify/Tests/Rec/FinalMain.lean, `Certify.Tests.LeanRun`), and the cases are kept to these four.
-/

namespace Certify.Tests.Rec.SourceForged

open Lean Certify.Tests.Rec.SourceRun

def probeModule : String := "Certify.Tests.Rec.SourceForged.Probe"
def probeNs : String := "Certify.Tests.Rec.SourceForged.Probe.Ast"
def astModule : String := "Verify.Phase3.RecSource.Ast"

/-- The fields of a binding's record this test checks. -/
structure DocJ where
  path : String
  sha256 : String
  deriving FromJson, ToJson

/-- A binding's record, as `rec-source bind` prints it (the fields this test checks). -/
structure RecordJ where
  ok : Bool
  «namespace» : String
  contract : String
  source : String
  source_sha256 : String
  solc_ast : DocJ
  decls : Array String
  deriving FromJson, ToJson

/-- `rec-source` with the arguments `args`, run in a process of its own: its exit code, and what it
printed (a binding's record by the fields `RecordJ` keeps). -/
def cli (args : List String) : IO Unit := do
  let o ← Certify.Tests.LeanRun.leanRun "Certify/Tests/Rec/FinalMain.lean" ("rec-source" :: args)
  let rc := o.exitCode
  let out := String.ofList ((o.stdout ++ o.stderr).toList.reverse.dropWhile Char.isWhitespace).reverse
  let shown := if rc == 0 then
      match Json.parse out >>= fun j => (fromJson? j : Except String RecordJ) with
      | .ok r => (toJson r).compress
      | .error e => s!"not a binding's record: {e}: {out}"
    else out
  IO.println s!"exit {rc}: {shown}"

/-- The forged document: RecSum's, every RecSum.sol digest in it replaced by the empty file's. -/
def forged : IO ByteArray := do
  let (_, doc) ← recSum
  replaced doc recSumSha emptySha

/-- info: exit 2: {"error":"usage","message":"rec-source bind COMMITTED_MODULE COMMITTED_NS REQUEST","ok":false} -/
#guard_msgs in
#eval show IO Unit from do
  -- A: the reviewer's form, a free AST path and a free source path.
  let dir := root / "forged-free"
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "empty.sol") .empty
  IO.FS.writeBinFile (dir / "forged.solc_ast.json") (← forged)
  cli ["bind", probeModule, probeNs, "RecSum", (dir / "forged.solc_ast.json").toString,
    (dir / "empty.sol").toString]

/-- info: exit 2: {"ok":false,"reason":"Certify/Tests/Rec/SourceForged/Probe/Ast.lean is not the front end's AST of empty.sol: the request's solc_ast document solc_ast.json is solc's AST of a source with SHA-256 81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f, not e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855, the request's source","step":"source"} -/
#guard_msgs in
#eval show IO Unit from do
  -- B: the request for the empty file names RecSum's AST by its SHA-256.
  let (_, doc) ← recSum
  cli ["bind", probeModule, probeNs, ← write "forged-other" "empty.sol" .empty doc]

/-- info: exit 2: {"ok":false,"reason":"Certify/Tests/Rec/SourceForged/Probe/Ast.lean is not the front end's AST of empty.sol: the request's solc_ast document: .lake/build/certify-tests/rec-source/forged-swap/solc_ast.json: SHA-256 3325d2492ff479a80f4a6994979b6d6e7556dcbed14e2034827505974b3f499a, the request names ad3f4e7156d7057b6c041e9a8cca24e4b9bf2f016eaf3537373f12f81f226f2e","step":"source"} -/
#guard_msgs in
#eval show IO Unit from do
  -- C: the forged document in place of RecSum's, which the request names.
  let (_, doc) ← recSum
  cli ["bind", probeModule, probeNs,
    ← write "forged-swap" "empty.sol" .empty (← forged) (docSha := some (Certify.Sha256.hexDigest doc))]

/-- info: exit 0: {"contract":"RecSum","decls":["importedContract","importedContractAccepted","importedContractDecl0","importedContracts","importedSourceName","importedSourceUnit"],"namespace":"Verify.Phase3.RecSource.Ast","ok":true,"solc_ast":{"path":"solc_ast.json","sha256":"ad3f4e7156d7057b6c041e9a8cca24e4b9bf2f016eaf3537373f12f81f226f2e"},"source":"RecSum.sol","source_sha256":"81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f"} -/
#guard_msgs in
#eval show IO Unit from do
  -- D: the genuine run binds the committed AST.
  let (src, doc) ← recSum
  cli ["bind", astModule, astModule, ← write "genuine" "RecSum.sol" src doc]

end Certify.Tests.Rec.SourceForged
