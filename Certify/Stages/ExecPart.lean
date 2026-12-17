import Certify.Stages.Part
import Certify.Stages.Command

/-! # The execution part of `#certify`

`#certify execution "<request>"`: the bytecode against the first lowered MIR on the execution routes
with contexts, `certify_execution` on the request's main `asm_cert` (route `runContexts`,
`knownContexts` or `boundedMemory`), composed with the cut-point stages read backwards
(`<name>_certified_back`, which `#certify stages` declares on the cut-point route). The route
`boundedMemory` needs its per-call premise: the run's `MemPremise` module, which the contract's own proof
writes (the module plan never does), declares `Certified.<name>.MemPremise.mem_runs` of type
`∀ (o : Oracle) (call : Call), V call → Certify.Stages.MemRoute.MemRuns o call p mem`; the part refuses
without it. Every theorem the route declares is recorded with its statement and axioms, the
non-vacuity companions with them. Module plan: `Proofs/Execution` holds `#certify execution` and
imports this module, the manifest, the bytecode, the stage modules, `Proofs/Stages` and, for
`boundedMemory`, `MemPremise`. -/

namespace Certify.Stages

open Lean Elab Command Schema

/-- A refusal of the execution part, recorded with its class before it fails the module. -/
def refuseExecution {α} (cls msg : String) : PartM α := do
  PartM.record { name := s!"{(← getEnv).mainModule}", status := .refused, why := some msg, failureClass := some cls }
  throwError "{(Failure.json { kind := cls, message := msg }).compress}"

/-- The per-call premise the route `boundedMemory` of the run `module` names. -/
def memPremiseName (module : String) : Name := (module ++ ".MemPremise.mem_runs").toName

/-- The theorems the execution part records for the route `route` in `N`, the run's label `L`:
the assembly half's (`check_ok` and `assembly`, `top_ok` and `premise` on `boundedMemory`, with its
companion; on `knownContexts` also `gas_le` and the run within the gas bound at the fixed fuel,
`assembly_gas`, with its companion) and the composed run's (`<L>_bytecode_run`, and on
`knownContexts` `<L>_bytecode_run_gas`, each with its companion). -/
def executionNames (route : AsmRoute) (N L : Name) : List Name :=
  let half : List Name := match route with
    | .boundedMemory => [`check_ok, `top_ok, `premise, `assembly, `assembly_nonvacuous]
    | .knownContexts =>
      [`check_ok, `assembly, `assembly_nonvacuous, `gas_le, `assembly_gas, `assembly_gas_nonvacuous]
    | _ => [`check_ok, `assembly, `assembly_nonvacuous]
  let runs : List String := match route with
    | .knownContexts =>
      ["_bytecode_run", "_bytecode_run_nonvacuous", "_bytecode_run_gas", "_bytecode_run_gas_nonvacuous"]
    | _ => ["_bytecode_run", "_bytecode_run_nonvacuous"]
  half.map (N ++ ·) ++ runs.map fun sfx => N ++ L.appendAfter sfx

/-- **The execution part** on the part's request, decoded once by `runPart`: its `asm_cert` and
`interface` are read from that typed request (`ExecInputs.ofRequest`; the request file is not read
again), and the routes with contexts run on that snapshot (`contextsExecution`) in `N`, the export
`gen`, label `L`, composed with `stagesNs`'s stages read backwards; `boundedMemory` takes the per-call
premise `premise`. The certificate is bound to the program it is checked on, the export's final EVM IR,
and to the export's bytecode (`exportAsmTarget`): one for another stage, stage digest or bytecode is
refused with the class `asm_target`. The theorems are recorded (`executionNames`). -/
def executionPart (gen L N stagesNs premise : Name) : PartM Unit := do
  let some (some last) := (← programStages gen).back?
    | refuseExecution "input" "the final EVM IR is not in the environment"
  let target ← exportAsmTarget gen last.defn
  let inp ← match ← ExecInputs.ofRequest (← read).req (← read).dir (some target) with
    | .ok inp => pure inp
    | .error f => refuseExecution f.kind f.message
  let d := inp.doc
  unless [AsmRoute.runContexts, .knownContexts, .boundedMemory].contains d.route do
    refuseExecution "input" s!"asm_cert: the execution part takes the route runContexts, knownContexts or boundedMemory, not {d.route.name}"
  unless (← getEnv).contains (stagesNs ++ L.appendAfter "_certified_back") do
    refuseExecution "stage_check" s!"the execution part composes the cut-point stages read backwards, {stagesNs ++ L.appendAfter "_certified_back"}, which the run's Proofs.Stages does not declare"
  if d.route == .boundedMemory then
    unless (← getEnv).contains premise do
      refuseExecution "premise" s!"asm_cert: the route boundedMemory needs its per-call premise {premise}, from the run's MemPremise module"
  contextsExecution gen L N stagesNs inp (if d.route == .boundedMemory then some premise else none)
  for n in executionNames d.route N L do recordTheorem n

syntax "certify_execution_part " str : command
elab_rules : command
  | `(certify_execution_part $r) => runPart "execution" r.getString do
    let gen ← manifestNamespace
    let req := (← read).req
    let ns := proofNamespace req.name
    executionPart gen (Name.mkSimple req.name) ns ns (memPremiseName req.module)
macro_rules | `(#certify execution $r) => `(certify_execution_part $r)

end Certify.Stages
