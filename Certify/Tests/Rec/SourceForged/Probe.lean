import Certify.Tests.Rec.SourceFresh
import Certify.Rec.Source

/-! The namespace of the reviewer's reproduction: the front end's AST of RecSum.sol, recorded under
a source name carrying the empty file's SHA-256 instead of RecSum.sol's, the name RecSum's AST
gets once every RecSum.sol digest in its `solc_ast` document is replaced by the empty file's. -/

rec_source_ast Certify.Tests.Rec.SourceForged.Probe.Ast
  source_name "/tmp/solar-certify-src/e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855/recsum_81875f1d.sol"
  contract "RecSum" := Certify.Tests.Rec.SourceFresh.Ast.importedSourceUnit
