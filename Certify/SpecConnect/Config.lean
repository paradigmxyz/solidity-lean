import Lean.Data.Json

/-!
# What the spec connection is asked to do

`Config` is the Lean side's input to `certify_spec` (Certify/SpecConnect/Command.lean): one field
for each option of the spec connection, and the outputs of the tools that read the source bytes as
data. The Lean side runs no exporter, compiler or front end: the driver runs them and hands their
results here (hashes as strings, the export and the checked AST as modules the generated module
imports, named by `FreshInputs`).

`#certify spec_connect` builds it from a run's request (`configOfRequest`,
Certify/SpecConnect/Part.lean), or a module states it as a Lean term.
-/

namespace Certify.SpecConnect

open Lean

instance : FromJson System.FilePath := ⟨fun j => return System.FilePath.mk (← fromJson? (α := String) j)⟩
instance : ToJson System.FilePath := ⟨fun p => toJson p.toString⟩

/-- `--while NAME=MODULE:NS`: the spec function `name`, whose loop is a while loop, is connected
through the while route, with the obligation module `module` whose namespace `ns` defines the loop
data `wd` and the erased tree `Te`. -/
structure WhileInput where
  name : String
  module : Name
  ns : Name
  deriving FromJson, ToJson, Repr, Inhabited, BEq

/-- `--loops` provenance: the source bytes' hashes and the outputs of the tools that read them, which
the driver produced in this run. The module states them as literals, and the kernel checks the spec
module's bundle and the core module's contract against the two outputs. -/
structure FreshInputs where
  /-- The source file the export's manifest names, a relative path inside the checkout. -/
  source : String
  /-- SHA-256 of the source bytes the driver read once, exported and translated. -/
  sourceSha256 : String
  /-- SHA-256 of the text of the exported bundle's definition as solar-verify printed it. -/
  exportedSha256 : String
  exporterSha256 : String
  astToolSha256 : String
  astToolCacheSha256 : String
  solcSha256 : String
  solcVersion : String
  /-- The constant holding this run's export of the bundle (in a module the driver wrote from
  solar-verify's output and the generated module imports). -/
  exportedBundle : Name
  /-- The namespace holding the front end's AST of the source bytes (`importedSourceUnit`). -/
  freshSource : Name
  deriving FromJson, ToJson, Repr, Inhabited

/-- The spec connection's options (spec_connect.py's flags). -/
structure Config where
  /-- `--core-module`: the module defining the checked contract (the generated module imports it). -/
  coreModule : Name := .anonymous
  /-- `--namespace`: the core module's namespace (`contract?`, `fuel`, `selector_eq`). -/
  «namespace» : Name
  /-- `--spec-module`: the exported spec module (the generated module imports it). -/
  specModule : Name := .anonymous
  /-- `--bundle`: the exported spec bundle's constant. -/
  bundle : Name
  /-- `--module-name`: the generated namespace; `certify_spec`'s argument wins when given. -/
  moduleName : Name := .anonymous
  /-- `--ghost-fixed`. -/
  ghostFixed : Bool := false
  /-- `--only`: spec function names to connect; empty for all. -/
  only : Array String := #[]
  /-- `--using`: extra equations for `kernel_rfl`'s checks. -/
  «using» : Array Name := #[]
  /-- `--import`: the extra modules the generated module imports; `Verify.Generic.UnrollSpec` among
  them selects the unrolled-loop stage (`eraseFnL`). -/
  imports : Array Name := #[]
  /-- `--any-caller`. -/
  anyCaller : Bool := false
  /-- `--ctor-args`; `none` decides by the core module (`ctorWidths` and `deployed_of`). -/
  ctorArgs : Option Bool := none
  /-- `--loops`. -/
  loops : Bool := false
  /-- `--while` (with `loops`). -/
  whiles : Array WhileInput := #[]
  /-- `--tree-only`. -/
  treeOnly : Bool := false
  /-- `--loops`: the provenance inputs (required). -/
  fresh : Option FreshInputs := none
  /-- Read the mapping slots the exported spec's terms name (`spec_mapping_slots`). spec_connect.py read
  them from the spec module's file at the checkout's root, so for a spec module under a library's
  source directory (Certified/) it read none unless `--loops`; `false` keeps that behaviour. -/
  specSlots : Bool := true
  /-- Run the counterexample search where spec_connect.py does (`--ghost-fixed`, without
  `--tree-only`, `--loops` and `--ctor-args`). -/
  search : Bool := true
  /-- The heartbeat budget of each proof obligation (`maxHeartbeats`): it lowers the limit the command
  runs under (a request's under `#certify`) and never raises it. -/
  heartbeats : Nat := 4000000
  /-- Where to write the JSON verdict (failures and proved theorems), when given. -/
  output : Option System.FilePath := none
  deriving ToJson, Repr, Inhabited

end Certify.SpecConnect
