import Certify.Audit.CheckFinal

/-! # check-final's report names the non-vacuity capability (schema 2.4)

check-final enforces each headline theorem's non-vacuity companion, so its `lean_report` lists the
capability `nonvacuity` and the companion as a theorem of its own, whose `companion_of` is the
headline. `fixtures/lean_report_nonvacuity.json` is solar's 2.4 fixture of that report (this
library's names); the report check-final writes for a checked run has its capabilities, tool and
theorems exactly, and a refused run's report still names the capability. Solar's 2.4 schema
(pinned by its digest) requires the field, an array of strings. -/

open Lean Certify.Schema Certify.Audit

namespace Certify.Tests.Capabilities

/-- What this test reads of a report's theorem. -/
structure RowView where
  name : String
  status : String
  statement : Option String
  axioms : Array String
  companion_of : Option String
  «class» : Option String
  deriving FromJson, BEq, Repr, Inhabited

/-- What this test reads of a `lean_report` body. -/
structure ReportView where
  capabilities : Array String
  tool : String
  module : String
  theorems : Array RowView
  deriving FromJson, BEq, Repr

/-- The body of a `lean_report` fixture, decoded once. -/
def fixtureView (file : String) : IO ReportView := do
  let text ← IO.FS.readFile s!"Certify/Tests/fixtures/{file}.json"
  IO.ofExcept (parseDocument text >>= openEnvelope "lean_report" >>= fromJson?)

/-- check-final's result fields for a run `entry_example`, its companion's row given. -/
def resultOf (row : NonVacuity.Row) : Array (String × JVal) :=
  #[("axioms", JVal.strs ["propext", "Classical.choice", "Quot.sound"]),
    ("nonvacuity", Premises.jvalOf (toJson row))]

def checkedRow : NonVacuity.Row :=
  { «theorem» := "Certified.entry_example.Final.satisfiable",
    statement := "Certified.entry_example.Final.Satisfiable", status := "checked",
    axioms := #["Classical.choice", "Quot.sound", "propext"] }

-- The fixture: the capability, and the companion of the headline.
/-- info: (#["nonvacuity"], some "Certified.entry_example.Final.final") -/
#guard_msgs in #eval show IO Unit from do
  let v ← fixtureView "lean_report_nonvacuity"
  IO.println (repr (v.capabilities, (v.theorems.find? (·.name.endsWith ".satisfiable")).bind (·.companion_of)))

-- check-final's report of a checked run is the fixture's, capabilities, tool, module and theorems.
#eval show IO Unit from do
  let want ← fixtureView "lean_report_nonvacuity"
  let rep := CheckFinal.report "entry_example" 0 (resultOf checkedRow)
  let got : ReportView ← IO.ofExcept (fromJson? (toJson rep))
  unless got == want do throw (IO.userError s!"check-final's report {repr got}, the fixture's {repr want}")

def failedRow : NonVacuity.Row :=
  { «theorem» := checkedRow.«theorem», statement := checkedRow.statement, status := "failed",
    «class» := some "nonvacuity_missing", why := some "no theorem proves it" }

-- A refused run's report still names the capability, with the companion's failure in its row.
/-- info: (#["nonvacuity"], "failed", some "nonvacuity_missing", some "Certified.entry_example.Final.final") -/
#guard_msgs in #eval show IO Unit from do
  let rep := CheckFinal.report "entry_example" 1
    (resultOf failedRow ++ #[("error", .str "nonvacuity: no theorem proves it"), ("class", .str "nonvacuity_missing")])
  let got : ReportView ← IO.ofExcept (fromJson? (toJson rep))
  let c := got.theorems[1]!
  IO.println (repr (got.capabilities, c.status, c.«class», c.companion_of))

-- The plain 2.4 fixture (a report of a tool that checks no companion) has none.
/-- info: #[] -/
#guard_msgs in #eval show IO Unit from do
  IO.println (repr (← fixtureView "lean_report").capabilities)

/-! ## Solar's 2.4 schema: `capabilities` is required, an array of strings -/

structure ItemsDef where
  type : String
  deriving FromJson

structure CapabilitiesDef where
  type : String
  items : ItemsDef
  deriving FromJson

structure LeanReportProps where
  capabilities : CapabilitiesDef
  deriving FromJson

structure LeanReportDef where
  properties : LeanReportProps
  required : Array String
  deriving FromJson

structure SchemaDefs where
  LeanReport : LeanReportDef
  deriving FromJson

/-- The schema's `$defs`, read under the key `defs` (a field name the derived reader can spell). -/
structure SchemaDoc where
  defs : SchemaDefs
  deriving FromJson

/-- info: ("9d5aaa13aedd7e48cd0598748379088a3642c0da21ef17b790cb2c5054598001", true, "array", "string") -/
#guard_msgs in #eval show IO Unit from do
  let bytes ← IO.FS.readBinFile "Certify/Tests/fixtures/schema/2.4.schema.json"
  let text ← IO.FS.readFile "Certify/Tests/fixtures/schema/2.4.schema.json"
  let doc : SchemaDoc ← IO.ofExcept (Json.parse (text.replace "\"$defs\":" "\"defs\":") >>= fromJson?)
  let lr := doc.defs.LeanReport
  IO.println (repr (Certify.Sha256.hexDigest bytes, lr.required.contains "capabilities",
    lr.properties.capabilities.type, lr.properties.capabilities.items.type))

end Certify.Tests.Capabilities
