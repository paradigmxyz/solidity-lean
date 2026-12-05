import Verify.Phase3.RecSource.Ast
import Certify.Tests.Rec.SourceFresh
import Certify.Tests.Rec.SourceForged.Probe
import Certify.Tests.Rec.SourceRun
import Certify.Rec.SourceCli
import Certify.Tests.Rec.FinalMain
import Certify.Tests.LeanRun

/-! The source binding authenticates the AST it compares through the run's request: the request's
source file must hold the bytes the request names, the `solc_ast` document must be the one the
request names (by its SHA-256) and solc's AST of that source, written by the pinned solc, and the
front end generates the AST from it, so a namespace is bound only to the AST the front end makes of
those bytes, declaration for declaration (the AST inventory). Refused: the reviewer's reproduction A
(a namespace holding only `importedSourceName` with the empty source's digest, over the empty
source and solc's AST of it, which holds no contract), the same namespace over RecSum.sol (it lacks
the AST's declarations), the AST of another source than the request's, a source that cannot be
read, a missing document, a missing request, a request naming no `solc_ast` document or two,
another solc, another contract, the reviewer's forged namespace (`SourceForged/Probe`) in the
genuine run, and a namespace with one declaration more than the AST; on the command line too. A namespace `rec_source_ast` defines
from the front end's value binds. (Tests/Rec/SourceForged has the reproduction with a forged
document.) -/

namespace Certify.Tests.Rec.SourceAuth

open Lean Certify.Tests.Rec.SourceRun

namespace OnlyA
def importedSourceName :=
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
end OnlyA

#eval show IO Unit from do
  let (src, doc) ← recSum
  discard <| write "auth-empty" "empty.sol" .empty
    (← bytesOf "Certify/Tests/Rec/Source/empty/empty.solc_ast.json")
  discard <| write "auth-recsum" "RecSum.sol" src doc
  discard <| write "auth-mutant" "RecSum.sol" (← bytesOf "Certify/Tests/Rec/Source/mutant/RecSum.sol") doc
  discard <| write "auth-solc" "RecSum.sol" src (← replaced doc "\"version\": \"0.8.35\"" "\"version\": \"0.8.34\"")
  discard <| write "auth-other" "RecSum.sol" src doc (contract := "Other")
  discard <| write "auth-nosrc" "RecSum.sol" src doc
  IO.FS.removeFile (root / "auth-nosrc" / "RecSum.sol")
  discard <| write "auth-nodoc" "RecSum.sol" src doc
  IO.FS.removeFile (root / "auth-nodoc" / "solc_ast.json")
  discard <| write "auth-none" "RecSum.sol" src doc (documents := some #[])
  let ref : Certify.Schema.DocumentRef :=
    { kind := "solc_ast", path := "solc_ast.json", sha256 := Certify.Sha256.hexDigest doc }
  discard <| write "auth-two" "RecSum.sol" src doc (documents := some #[ref, ref])
  let msrc ← bytesOf "Certify/Tests/Rec/Source/mutant/RecSum.sol"
  discard <| write "auth-cli-mutant" "RecSum.sol" msrc
    (← bytesOf "Certify/Tests/Rec/Source/mutant/RecSum.solc_ast.json")

/-- `bindRequest` on the committed namespace NS with the run `case`'s request: the refusal's
reason, or the record. -/
def bindWith (ns : Name) (case : String) : CoreM String := do
  return match ← (Certify.Rec.Source.bindRequest (← getEnv) ns (root / case / "request.json") : IO _) with
    | .ok j => j.compress
    | .error r => r.reason

/-- info: Certify/Tests/Rec/SourceAuth/OnlyA.lean is not the front end's AST of empty.sol: the front end refuses the solc_ast document: contract 'RecSum' not found in solc AST -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← bindWith `Certify.Tests.Rec.SourceAuth.OnlyA "auth-empty")

/-- info: Certify/Tests/Rec/SourceAuth/OnlyA.lean is not the front end's AST of RecSum.sol: importedContract is not declared (the front end's AST declares [importedContract, importedContractAccepted, importedContractDecl0, importedContracts, importedSourceName, importedSourceUnit]) -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← bindWith `Certify.Tests.Rec.SourceAuth.OnlyA "auth-recsum")

/-- info: Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: the request's solc_ast document solc_ast.json is solc's AST of a source with SHA-256 81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f, not 767c5661d806c81534dfb130b18541ba4b9ac80eded36fa9219bbbdf5d98f1f6, the request's source -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← bindWith `Verify.Phase3.RecSource.Ast "auth-mutant")

/-- info: Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: the AST was written by solc "0.8.34" ("fa8ac9a32d301ad023a36ee5a29f8e291fe3200c60244e43c142539e82a617f4"), not the pinned 0.8.35 (fa8ac9a32d301ad023a36ee5a29f8e291fe3200c60244e43c142539e82a617f4) -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← bindWith `Verify.Phase3.RecSource.Ast "auth-solc")

/-- error: {"ok":false,"reason":"Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: the source cannot be read: no such file or directory (error code: 2)\n  file: .lake/build/certify-tests/rec-source/auth-nosrc/RecSum.sol","step":"source"} -/
#guard_msgs in
rec_source_bind Verify.Phase3.RecSource.Ast request ".lake/build/certify-tests/rec-source/auth-nosrc/request.json"

/-- error: {"ok":false,"reason":"Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: the request's solc_ast document: no such file or directory (error code: 2)\n  file: .lake/build/certify-tests/rec-source/auth-nodoc/solc_ast.json","step":"source"} -/
#guard_msgs in
rec_source_bind Verify.Phase3.RecSource.Ast request ".lake/build/certify-tests/rec-source/auth-nodoc/request.json"

/-- error: {"ok":false,"reason":"Verify/Phase3/RecSource/Ast.lean is not the front end's AST of does/not/exist.json: the request cannot be read: no such file or directory (error code: 2)\n  file: does/not/exist.json","step":"source"} -/
#guard_msgs in
rec_source_bind Verify.Phase3.RecSource.Ast request "does/not/exist.json"

/-- info: Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: the request names no solc_ast document -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← bindWith `Verify.Phase3.RecSource.Ast "auth-none")

/-- info: Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: the request names several solc_ast documents -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← bindWith `Verify.Phase3.RecSource.Ast "auth-two")

/-- info: Certify/Tests/Rec/SourceForged/Probe/Ast.lean is not the front end's AST of RecSum.sol: importedSourceName: value differs -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← bindWith `Certify.Tests.Rec.SourceForged.Probe.Ast "auth-recsum")

/-- error: {"ok":false,"reason":"Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: the front end refuses the solc_ast document: contract 'Other' not found in solc AST","step":"source"} -/
#guard_msgs in
rec_source_bind Verify.Phase3.RecSource.Ast request ".lake/build/certify-tests/rec-source/auth-other/request.json"

-- `rec-source bind` on the command line: RecSum.sol binds (exit 0), its mutant does not (exit 2).
-- Each call imports the committed module afresh, so each runs `Certify.Rec.Source.runCli` in a
-- process of its own (`lean --run` of Certify/Tests/Rec/FinalMain.lean, `Certify.Tests.LeanRun`).
#eval show IO Unit from do
  let cli (case : String) : IO IO.Process.Output :=
    Certify.Tests.LeanRun.leanRun "Certify/Tests/Rec/FinalMain.lean" ["rec-source", "bind",
      "Verify.Phase3.RecSource.Ast", "Verify.Phase3.RecSource.Ast", (root / case / "request.json").toString]
  let ok ← cli "auth-recsum"
  let bad ← cli "auth-cli-mutant"
  unless ok.exitCode == 0 && bad.exitCode == 2 do
    throw (IO.userError s!"rec-source bind: RecSum.sol exits {ok.exitCode}, its mutant {bad.exitCode}: {ok.stdout}{ok.stderr} / {bad.stdout}{bad.stderr}")

end Certify.Tests.Rec.SourceAuth

-- The front end's value under a namespace of its own binds; with one more declaration it does not.
rec_source_ast Certify.Tests.Rec.SourceAuthGen
  source_name "/tmp/solar-certify-src/81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f/recsum_81875f1d.sol"
  contract "RecSum" := Certify.Tests.Rec.SourceFresh.Ast.importedSourceUnit

#guard_msgs (drop info) in
rec_source_bind Certify.Tests.Rec.SourceAuthGen request ".lake/build/certify-tests/rec-source/auth-recsum/request.json"

def Certify.Tests.Rec.SourceAuthGen.extra : Nat := 0

/-- error: {"ok":false,"reason":"Certify/Tests/Rec/SourceAuthGen.lean is not the front end's AST of RecSum.sol: extra is not in the front end's AST","step":"source"} -/
#guard_msgs in
rec_source_bind Certify.Tests.Rec.SourceAuthGen request ".lake/build/certify-tests/rec-source/auth-recsum/request.json"
