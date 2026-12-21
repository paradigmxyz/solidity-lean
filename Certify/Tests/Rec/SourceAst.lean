import Certify.Tests.Rec.SourceFresh
import Certify.Rec.Source

/-!
# `rec_source_ast` over the front end's value

Defines `Verify.Phase3.RecSource.Ast` from the front end's `SourceUnit` of RecSum.sol. Its
declarations are compared with the committed module's by the declaration dump
(Certify/Tests/Loop/Dump.lean): same names, types and values.
-/

rec_source_ast Verify.Phase3.RecSource.Ast
  source_name "/tmp/solar-certify-src/81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f/recsum_81875f1d.sol"
  contract "RecSum" := Certify.Tests.Rec.SourceFresh.Ast.importedSourceUnit
