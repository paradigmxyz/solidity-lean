import Verify.Phase3.RecSource.Ast
import Certify.Tests.Rec.SourceFresh
import Certify.Tests.Rec.SourceRun
import Certify.Rec.Source

/-!
# Tests of `rec_source_bind`

The committed AST binds RecSum.sol (`Certify/Tests/Rec/Source`) through the request's `solc_ast`
document, the pinned solc's AST of it (`RecSum.solc_ast.json`), from which the front end generates
the AST; so does the reference translator's module of the same source (`SourceFresh`) under its
own namespace. The committed AST is refused for RecSum.sol with a changed body (`mutant`, the
pinned solc's AST of it, and the same AST recorded under RecSum.sol's name, so only the body
differs) and with a trailing comment (`comment`: the same contract from a different source
digest). Each run is a request naming its source and document by their SHA-256
(`Tests/Rec/SourceRun`), written here from the committed files.
-/

open Certify.Tests.Rec.SourceRun in
#eval show IO Unit from do
  let (src, doc) ← recSum
  discard <| write "bind-recsum" "RecSum.sol" src doc
  let msrc ← bytesOf "Certify/Tests/Rec/Source/mutant/RecSum.sol"
  discard <| write "bind-mutant" "RecSum.sol" msrc (← bytesOf "Certify/Tests/Rec/Source/mutant/RecSum.solc_ast.json")
  discard <| write "bind-renamed" "RecSum.sol" msrc
    (← bytesOf "Certify/Tests/Rec/Source/mutant/RecSum.renamed.solc_ast.json")
  discard <| write "bind-comment" "RecSum.sol" (← bytesOf "Certify/Tests/Rec/Source/comment/RecSum.sol")
    (← bytesOf "Certify/Tests/Rec/Source/comment/RecSum.solc_ast.json")

#guard_msgs (drop info) in
rec_source_bind Verify.Phase3.RecSource.Ast request ".lake/build/certify-tests/rec-source/bind-recsum/request.json"

#guard_msgs (drop info) in
rec_source_bind Certify.Tests.Rec.SourceFresh.Ast request ".lake/build/certify-tests/rec-source/bind-recsum/request.json"

/-- error: {"ok":false,"reason":"Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: importedSourceName: value differs","step":"source"} -/
#guard_msgs in
rec_source_bind Verify.Phase3.RecSource.Ast request ".lake/build/certify-tests/rec-source/bind-mutant/request.json"

/-- error: {"ok":false,"reason":"Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: importedContractDecl0: value differs","step":"source"} -/
#guard_msgs in
rec_source_bind Verify.Phase3.RecSource.Ast request ".lake/build/certify-tests/rec-source/bind-renamed/request.json"

/-- error: {"ok":false,"reason":"Verify/Phase3/RecSource/Ast.lean is not the front end's AST of RecSum.sol: importedSourceName: value differs","step":"source"} -/
#guard_msgs in
rec_source_bind Verify.Phase3.RecSource.Ast request ".lake/build/certify-tests/rec-source/bind-comment/request.json"
