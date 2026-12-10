import Certify.Modules

/-! # The module plan of the execution routes with contexts

A run whose request names an `asm_cert` of the route `runContexts`, `knownContexts` or `boundedMemory`
plans `Proofs.Execution` (`#certify execution`), importing the manifest, the bytecode, every stage
module and `Proofs.Stages`, after them; the route `boundedMemory` also plans its per-call premise
`MemPremise` before it, a module the contract's proof provides (`provided`, never written) and that
`Proofs.Execution` imports. Other routes plan no execution part, two execution routes are refused,
and the plan keeps refusing a manifest without `Stage0` and building every import before its importer.
The report's `provided` probe names the premise's module and file, `Certified/<name>/MemPremise.lean`,
on `boundedMemory` and nothing on every other route, and each entry decodes with exactly its fields. -/

open Certify.Schema Certify.Modules

namespace Certify.Tests.ModulesExecution

def req : CertifyRequest := {
  name := "probe"
  contract := "C"
  module := "Certified.probe"
  tier := .compiled
  source := { path := "x.sol", sha256 := "" }
  documents := #[]
  constructorArgs := #[]
  lean := { heartbeats := 1, maxRecDepth := none }
  report := "report.json"
}

def inputs (routes : Array String) : Inputs :=
  { genDir := ["gen", "C"], stages := #["Stage0", "Mir1", "Evm2"], asmRoutes := routes }

/-- Whether every import of a module of the run is a module planned before it. -/
def closed (ps : Array Planned) : Bool := Id.run do
  for i in [0:ps.size] do
    for m in ps[i]!.imports do
      if m.startsWith "probe." && !((ps.extract 0 i).any (·.module == m)) then return false
  return true

/-- The plan's execution modules, in order, each with its part, whether it is provided, and its
imports of the run; or the refusal. -/
def execOf (routes : Array String) : String :=
  match plan req (inputs routes) with
  | .error e => s!"REFUSED: {e}"
  | .ok ps =>
    let ex := ps.filter fun p => p.module == "probe.Proofs.Execution" || p.module == "probe.MemPremise"
    let one (p : Planned) := s!"{p.module} {p.part} {p.provided} {p.imports.filter (·.startsWith "probe.")}"
    s!"closed {closed ps}: " ++ "; ".intercalate (ex.toList.map one)

/-- info: "closed true: probe.Proofs.Execution execution false #[probe.gen.C.Manifest, probe.gen.C.Bytecode, probe.gen.C.Stage0, probe.gen.C.Mir1, probe.gen.C.Evm2, probe.Proofs.Stages]" -/
#guard_msgs in #eval execOf #["runContexts"]

/-- info: "closed true: probe.Proofs.Execution execution false #[probe.gen.C.Manifest, probe.gen.C.Bytecode, probe.gen.C.Stage0, probe.gen.C.Mir1, probe.gen.C.Evm2, probe.Proofs.Stages]" -/
#guard_msgs in #eval execOf #["knownContexts"]

/-- info: "closed true: probe.MemPremise premise true #[]; probe.Proofs.Execution execution false #[probe.gen.C.Manifest, probe.gen.C.Bytecode, probe.gen.C.Stage0, probe.gen.C.Mir1, probe.gen.C.Evm2, probe.Proofs.Stages, probe.MemPremise]" -/
#guard_msgs in #eval execOf #["boundedMemory"]

-- The execution part imports the part's module, and the premise is planned before it.
#guard match plan req (inputs #["boundedMemory"]) with
  | .ok ps =>
    let names := ps.map (·.module)
    names.contains "probe.MemPremise" && (names.findIdx? (· == "probe.MemPremise")).getD 0 <
      (names.findIdx? (· == "probe.Proofs.Execution")).getD 0 &&
    ps.any fun p => p.module == "probe.Proofs.Execution" && p.imports.contains "Certify.Stages.ExecPart"
  | .error _ => false

-- Other routes plan no execution part.
/-- info: "closed true: " -/
#guard_msgs in #eval execOf #["loop"]

/-- info: "closed true: " -/
#guard_msgs in #eval execOf #["contexts", "loop"]

/-- info: "REFUSED: the request names several asm_cert documents of the execution routes (runContexts, boundedMemory)" -/
#guard_msgs in #eval execOf #["runContexts", "boundedMemory"]

/-- The `provided` probe of the plan for `routes`, laid out in `Certified/probe`, as the report
writes it; or the refusal. -/
def providedOf (routes : Array String) : String :=
  match plan req (inputs routes) with
  | .error e => s!"REFUSED: {e}"
  | .ok ps => (Lean.toJson (planProbes ⟨"Certified/probe"⟩ ps).2).compress

/-- info: "[{\"module\":\"probe.MemPremise\",\"path\":\"Certified/probe/MemPremise.lean\"}]" -/
#guard_msgs in #eval providedOf #["boundedMemory"]

/-- info: "[]" -/
#guard_msgs in #eval providedOf #["runContexts"]

/-- info: "[]" -/
#guard_msgs in #eval providedOf #["knownContexts"]

/-- info: "[]" -/
#guard_msgs in #eval providedOf #["loop"]

/-- info: "[]" -/
#guard_msgs in #eval providedOf #["contexts", "loop"]

-- The premise stays in the plan probe, in its place, with exactly its three fields; the provided
-- entry decodes strictly, and one with a third field is refused.
#guard match plan req (inputs #["boundedMemory"]) with
  | .ok ps =>
    let (pl, pr) := planProbes ⟨"Certified/probe"⟩ ps
    pl.any (fun e => e == { module := "probe.MemPremise", path := "Certified/probe/MemPremise.lean", part := "premise" }) &&
    pr.all (fun e => match ProvidedEntry.decode (Lean.toJson e) with | .ok e' => e' == e | .error _ => false) &&
    (match ProvidedEntry.decode (Lean.Json.mkObj [("module", "probe.MemPremise"),
      ("path", "Certified/probe/MemPremise.lean"), ("part", "premise")]) with
      | .ok _ => false | .error _ => true)
  | .error _ => false

-- The Stage0 refusal holds on the execution routes too.
#guard match plan req { inputs #["boundedMemory"] with stages := #["Evm2"] } with
  | .error e => e.startsWith "the stage manifest names no Stage0"
  | .ok _ => false

end Certify.Tests.ModulesExecution
