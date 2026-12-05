import Certify.Tests.Footprint.Run.Docs
import Certify.Tests.Footprint.Tok
import Certify.Data.Stage
import Certify.Data.Spec

/-! # The nested run's exported data, from its documents

What a run's `Source`, `gen/Tok/*` and `Spec` modules hold, read from the documents
`Certify.Tests.Footprint.Run.Docs` wrote: the stages, the bytecode and the manifest (`certify_stage`),
the export's bundle (`#certify spec`), and the run's source unit, the Lean-built Tok's (no solc AST:
the source is SolidCore's own). -/

def Certified.tok_nested.Src.importedSourceUnit : SolidCore.Solidity.SourceUnit :=
  Certify.Tests.Footprint.Tok.importedSourceUnit

certify_stage ".lake/build/certify-tests/footprint_run/nested/request.json" for "Stage0"
certify_stage ".lake/build/certify-tests/footprint_run/nested/request.json" for "Sched"
certify_stage ".lake/build/certify-tests/footprint_run/nested/request.json" for "Evm1"
certify_stage ".lake/build/certify-tests/footprint_run/nested/request.json" for "Bytecode"
certify_stage ".lake/build/certify-tests/footprint_run/nested/request.json" for "Manifest"

-- The documents carry exactly the Lean values.
example : Certified.tok_nested.gen.Tok.stage0 = Certify.Tests.Footprint.Run.stage0 := rfl
example : Certified.tok_nested.gen.Tok.sched = Certify.Tests.Footprint.Run.sched := rfl
example : Certified.tok_nested.gen.Tok.evm1 = Certify.Tests.Footprint.Run.evm1 := rfl
example : Certified.tok_nested.gen.Tok.bytecode = Certify.Tests.Footprint.Run.bytecode := by decide

#certify spec ".lake/build/certify-tests/footprint_run/nested/request.json"
