import Certify.Tests.Modules

/-! Tests of the backend's part of a run's plan (`Certify.Modules.plan` with a `backend_output`):
after `Final`, the match, the backend's propositions (`Statement`), their companions' instances
(`Satisfiable`: no part, importing only `Statement` and the walk, defining the composition's and
the receipt's instances), the composition (`Certificate`, which imports the instances) and the
receipt; the compiled tier's composition is `source_to_bytecode`; another tier has no backend plan. -/

open Lean Certify.Schema Certify.Modules

namespace Certify.Tests.ModulesBackend

open Certify.Tests.Modules in
/-- The backend's modules of the plan of `entry_f4f02513` at `tier`: each module, its part, its
imports and its body when it has one; or the refusal. -/
def showBackend (tier : String) : IO Unit := do
  let req := reqOf (reqBody #[] [("tier", tier), ("any_caller", false)])
  match plan req { inputs0 with backend := true, specExport := tier == "certified" } with
  | .ok ps =>
    for p in ps.filter (fun p => (p.module.splitOn ".Backend.").length > 1) do
      IO.println s!"{p.module} {p.part} {p.imports.toList}"
      if let some b := p.body then IO.print b
  | .error e => IO.println s!"refused: {e}"

/-- info: entry_f4f02513.Backend.EntryMatch backend_match [ModelAdapters, entry_f4f02513.gen.Entry.Stage0, Certify.Backend.Match]
entry_f4f02513.Backend.EntryStatement backend_statement [entry_f4f02513.Backend.EntryMatch, entry_f4f02513.Statement, Certify.Backend.Statement]
entry_f4f02513.Backend.EntrySatisfiable backend_satisfiable [entry_f4f02513.Backend.EntryStatement, Certify.Audit.NonVacuity]
def EntryCertificate.spec_to_bytecode.Satisfiable : Prop := certify_sat% EntryCertificate.spec_to_bytecode.Statement
def EntryCertificate.Satisfiable : Prop := certify_sat% EntryCertificate.Statement
entry_f4f02513.Backend.EntryCertificate backend_certificate [entry_f4f02513.Backend.EntryMatch, entry_f4f02513.Final, SolidCore.Refinement.Generic.Value, Verify.ShapeGeneric, entry_f4f02513.Backend.EntrySatisfiable, Certify.Backend.Certificate]
entry_f4f02513.Backend.EntryReceipt backend_receipt [entry_f4f02513.Backend.EntryCertificate, Certify.Backend.Certificate] -/
#guard_msgs in #eval showBackend "certified"

/-- info: entry_f4f02513.Backend.EntryMatch backend_match [ModelAdapters, entry_f4f02513.gen.Entry.Stage0, Certify.Backend.Match]
entry_f4f02513.Backend.EntryStatement backend_statement [entry_f4f02513.Backend.EntryMatch, entry_f4f02513.Statement, Certify.Backend.Statement]
entry_f4f02513.Backend.EntrySatisfiable backend_satisfiable [entry_f4f02513.Backend.EntryStatement, Certify.Audit.NonVacuity]
def EntryCertificate.source_to_bytecode.Satisfiable : Prop := certify_sat% EntryCertificate.source_to_bytecode.Statement
def EntryCertificate.Satisfiable : Prop := certify_sat% EntryCertificate.Statement
entry_f4f02513.Backend.EntryCertificate backend_certificate [entry_f4f02513.Backend.EntryMatch, entry_f4f02513.Final, SolidCore.Refinement.Generic.Value, Verify.ShapeGeneric, entry_f4f02513.Backend.EntrySatisfiable, Certify.Backend.Certificate]
entry_f4f02513.Backend.EntryReceipt backend_receipt [entry_f4f02513.Backend.EntryCertificate, Certify.Backend.Certificate] -/
#guard_msgs in #eval showBackend "compiled"

/-- info: refused: the backend composes the tiers certified and compiled, not Certify.Schema.Tier.functional -/
#guard_msgs in #eval showBackend "functional"

-- The instances' module reaches neither the composition's proof nor the receipt's.
/-- info: true -/
#guard_msgs in
#eval show IO Unit from do
  let req := Certify.Tests.Modules.reqOf (Certify.Tests.Modules.reqBody #[] [("any_caller", false)])
  let .ok ps := plan req { Certify.Tests.Modules.inputs0 with backend := true } | IO.println "refused"
  let some sat := ps.find? (·.module == "entry_f4f02513.Backend.EntrySatisfiable") | IO.println "none"
  IO.println (sat.imports.all fun m => !["Certificate", "Receipt", "Final"].any (m.endsWith ·))

end Certify.Tests.ModulesBackend
