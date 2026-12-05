import Verify.Phase3.RecSource.Ast
import Verify.Phase3.RecSource.Source
import Verify.Phase3.RecSource.Runs
import Verify.Phase3.RecSource.Total
import Verify.Phase3.RecSource.Join
import Verify.Phase3.RecSum.Proofs.Stages
import Verify.Phase3.RecSum.Proofs.Execution
import SolidCore.Refinement.Solar.AssembleRecWithin
import Verify.Phase3.RecSource.Gas
import Verify.Phase3.RecSource.CertSpec
import Verify.Phase3.RecSource.Certified
import Verify.Phase3.RecSum.gen.RecSum.Bytecode
import Certify.Rec.Part

-- The part's report goes under the build directory, not beside the request in the source tree.
set_option certify.reportDir ".lake/build/certify-tests/reports"

/-! `#certify rec_final` records RecSum's theorem only for a request about it: the request's
contract is the one its source_facts are about and the program's, its source digest is the source
of RecSum's AST and its stage_manifest's bytecode digest is that of the pinned bytes. A request for
another contract whose facts select RecSum's program, facts about another contract, another source
and another bytecode are refused. The request's digests must authenticate the bytes it supplies: a
source path that does not exist (`srcmissing`), a source file whose bytes are not the named digest
(`srcbytes`), and a stage_manifest that keeps the pinned bytecode digest but supplies the bytes
`00` (`hex`, its document digest recomputed) are refused. The program's AST must be the front
end's AST of the request's own `solc_ast` document: the bound request without one (`nosolc`), or
naming solc's AST of another source (`mutantsolc`, RecSum.sol's mutant), is refused; these two
are written below from `ok`'s request. The bound request, whose headline has no non-vacuity companion
here, is refused at the companion (Tests/Rec/NvBind records a bound request with one). The two
documents about another contract are refused as the part reads them
(`CertifyRequest.bindDocument`), before its own check. -/

/-- error: {"ok":false,"reason":"Certify/Tests/Rec/Bind/contract/source_facts.json: the source_facts document is about \"RecSum\"; the request certifies \"Other\"","step":"input"} -/
#guard_msgs in
#certify rec_final "Certify/Tests/Rec/Bind/contract/request.json"

/-- error: {"ok":false,"reason":"Certify/Tests/Rec/Bind/facts/source_facts.json: the source_facts document is about \"Other\"; the request certifies \"RecSum\"","step":"input"} -/
#guard_msgs in
#certify rec_final "Certify/Tests/Rec/Bind/facts/request.json"

/-- error: {"ok":false,"reason":"the request's source RecSum.sol has SHA-256 0000000000000000000000000000000000000000000000000000000000000000, not 81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f, the source of RecSum's proofs","step":"source"} -/
#guard_msgs in
#certify rec_final "Certify/Tests/Rec/Bind/source/request.json"

/-- error: {"ok":false,"reason":"the stage_manifest's bytecode has SHA-256 d9298a10d1b0735837dc4bd85dac641b0f3cef27a47e5d53a54f2f3f5b2fcffa, not 54fc908d64d9873de4a6b50ea2fb25aaa652411a6c34c1a065791a3a63a882ba, the bytes of SolarTV.Export.RecSum.bytecode","step":"bytes"} -/
#guard_msgs (error, drop info) in
#certify rec_final "Certify/Tests/Rec/Bind/bytes/request.json"

/-- error: {"ok":false,"reason":"rec_final: Certified.rec_bind_ok.Final.Statement is not a definition of the environment","step":"nonvacuity_failed"} -/
#guard_msgs (error, drop info) in
#certify rec_final "Certify/Tests/Rec/Bind/ok/request.json"

/-- error: {"ok":false,"reason":"the request's source missing/RecSum.sol cannot be read: no such file or directory (error code: 2)\n  file: Certify/Tests/Rec/Bind/srcmissing/missing/RecSum.sol","step":"source"} -/
#guard_msgs (error, drop info) in
#certify rec_final "Certify/Tests/Rec/Bind/srcmissing/request.json"

/-- error: {"ok":false,"reason":"the request's source RecSum.sol holds bytes with SHA-256 3a30cdda929034e1f207fced0df67934a433d5aaa15a405c758aa6097203567a, not the 81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f the request names","step":"source"} -/
#guard_msgs (error, drop info) in
#certify rec_final "Certify/Tests/Rec/Bind/srcbytes/request.json"

/-- error: {"ok":false,"reason":"the stage_manifest's bytecode hex has SHA-256 6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d, not the 54fc908d64d9873de4a6b50ea2fb25aaa652411a6c34c1a065791a3a63a882ba it names","step":"bytes"} -/
#guard_msgs (error, drop info) in
#certify rec_final "Certify/Tests/Rec/Bind/hex/request.json"

open Lean Certify.Schema in
#eval show IO Unit from do
  let (req, _, _) ← readRequestOnce "Certify/Tests/Rec/Bind/ok/request.json"
  let up := "../../../../../Certify/Tests/Rec/"
  let moved (d : DocumentRef) : DocumentRef := { d with path := up ++ "Bind/ok/" ++ d.path }
  let docs := (req.documents.filter (·.kind != "solc_ast")).map moved
  let mutant := "Source/mutant/RecSum.solc_ast.json"
  let msha := Certify.Sha256.hexDigest (← IO.FS.readBinFile ("Certify/Tests/Rec/" ++ mutant))
  let mref : DocumentRef := { kind := "solc_ast", path := up ++ mutant, sha256 := msha }
  let src : SourceFile := { req.source with path := up ++ "Bind/ok/" ++ req.source.path }
  for (run, ds) in [("nosolc", docs), ("mutantsolc", docs.push mref)] do
    let dir : System.FilePath := ".lake/build/certify-tests/rec-final" / run
    IO.FS.createDirAll dir
    let r : CertifyRequest := { req with documents := ds, source := src }
    writeDocument (dir / "request.json") "certify_request" (toJson r)

/-- error: {"ok":false,"reason":"the request names no solc_ast document","step":"source"} -/
#guard_msgs (error, drop info) in
#certify rec_final ".lake/build/certify-tests/rec-final/nosolc/request.json"

/-- error: {"ok":false,"reason":"Verify/Phase3/RecSource/Ast.lean is not the front end's AST of ../../../../../Certify/Tests/Rec/Bind/ok/RecSum.sol: the request's solc_ast document ../../../../../Certify/Tests/Rec/Source/mutant/RecSum.solc_ast.json is solc's AST of a source with SHA-256 767c5661d806c81534dfb130b18541ba4b9ac80eded36fa9219bbbdf5d98f1f6, not 81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f, the request's source","step":"source"} -/
#guard_msgs (error, drop info) in
#certify rec_final ".lake/build/certify-tests/rec-final/mutantsolc/request.json"
