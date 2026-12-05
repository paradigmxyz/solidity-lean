import Certify.Frontend

/-! Tests of the source front end: `certify_source` over solc's AST of the Entry
contract and `#certify source` over a request naming the same AST as a digest-checked
`solc_ast` document give the same source unit, which SolidCore's type checker accepts; a source
with inline assembly is refused with the reference translator's message; the part's report
records the translation. -/

certify_source Certify.Tests.Frontend.Direct from "fixtures/entry.ast.json" contract "Entry"

#certify source "Certify/Tests/Frontend/fixtures/certify_request.json"

example : Certified.entry_f4f02513.Src.importedSourceUnit =
    Certify.Tests.Frontend.Direct.importedSourceUnit := rfl

example : Certified.entry_f4f02513.Src.importedSourceName =
    "/tmp/solar-certify-src/f4f025137b9fbabcb0e9855fc8717c5ecf415615261ec55b613b2ee7e546a2f1/entry_f4f02513.sol" := rfl

-- The type checker accepts it (evaluated; its well-founded recursion does not reduce in the kernel).
#guard Certify.Tests.Frontend.Direct.importedContractAccepted

/-- error: {"class":"excluded-node","message":"excluded Solidity AST nodes present: InlineAssembly (inline assembly/Yul is intentionally out of scope); YulAssignment (Yul AST nodes are intentionally out of scope); YulBlock (Yul AST nodes are intentionally out of scope); YulIdentifier (Yul AST nodes are intentionally out of scope); YulLiteral (Yul AST nodes are intentionally out of scope)","stage":"frontend"} -/
#guard_msgs in
certify_source Certify.Tests.Frontend.Asm from "fixtures/asm.ast.json" contract "A"

namespace Certify.Tests.Frontend.EntryPart

/-- The source probe of the part's report. -/
structure SourceProbe where
  «namespace» : String
  contracts : Array String
  deriving Lean.FromJson

structure Probes where
  source : SourceProbe
  deriving Lean.FromJson

structure ReportBody where
  probes : Probes
  deriving Lean.FromJson

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/Frontend/fixtures/Certify.Tests.Frontend.Entry.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  let j ← IO.ofExcept (Lean.Json.parse s)
  let b ← IO.ofExcept (Certify.Schema.openEnvelope "lean_report" j)
  let r ← IO.ofExcept (Lean.fromJson? b : Except String ReportBody)
  IO.println (r.probes.source.contracts == #["Entry"] && r.probes.source.«namespace» == "Certified.entry_f4f02513.Src")

end Certify.Tests.Frontend.EntryPart
