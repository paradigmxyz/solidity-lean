import Certify.Loop.Part.Final
import Certify.Loop.Resources

/-!
# `#certify loop_resources "<request>"` and `#certify loop_fuel "<request>"`

* `loop_resources`, in `<name>.Loop.<fn>.Resources` / `<name>.LoopResources` (imports: this
  module, the export's `<name>.gen.<C>.Bytecode` and its final EVM IR stage module): the resource
  module of the function's loop, `Certify.Loop.Resources.runResourcesWith`: the block facts are
  searched in Lean on the final EVM IR stage's value (the `stage_manifest`'s last `evm` stage, or
  the stage its `loop_fuel` document names, exactly), the numbers are the function's `loop_fuel` document
  (schema 2.4), the certificate the request's `asm_cert` document's when it names one, else
  inferred. A refusal has class `gas_bound`.
* `loop_fuel` (no module of its own: a check a module may hold, such as the run's statement
  module): every loop function's `loop_fuel` document re-checked by `LoopFuel.verdict`
  (`Verify.Gas.FixedFuel.verdictOf`, the gate unchanged): a bounded loop is recorded `checked`
  with its bound as a probe; an out-of-gas loop is refused with fixed_fuel's reason
  (`resource: out of gas: …`) and class `gas_bound`.
-/

namespace Certify.Loop.Part

open Lean Elab Command Certify Schema

/-- The final EVM IR stage: the one `evm` stage of the `stage_manifest` whose file is
the one the `loop_fuel` document names, exactly. A file the manifest does not list, lists twice or
lists as another kind of stage is refused, never guessed from its name. -/
def finalEvmStageRef (fuel : Certify.Loop.LoopFuel) : PartM StageRef := do
  let f := fuel.finalEvmIr
  match (← stageRefs).filter (·.file == f) with
  | #[s] =>
    unless s.kind == "evm" do
      refusePart "input" s!"loop_fuel.final_evm_ir: {f} is a {s.kind} stage of the stage_manifest, not an EVM IR stage"
    return s
  | #[] => refusePart "input" s!"loop_fuel.final_evm_ir: the stage_manifest lists no stage {f}"
  | _ => refusePart "input" s!"loop_fuel.final_evm_ir: the stage_manifest lists {f} more than once"

/-- The final EVM IR stage's definition (`finalEvmStageRef`). -/
def finalEvmStage (fuel : Certify.Loop.LoopFuel) : PartM String :=
  return (← finalEvmStageRef fuel).defn

/-- Whether an `asm_cert` document is a loop function's main certificate: of the route `loop`,
`known` or `recursive`. Every other route's (an every-caller run's `contexts`, the execution
routes' `runContexts`, `knownContexts` and `boundedMemory`) is not. -/
def isMainCert (d : Certify.Stages.AsmCertDoc) : Bool :=
  match d.route with
  | .loop | .known | .recursive => true
  | _ => false

syntax (name := certifyLoopResourcesPart) "certify_loop_resources_part " str : command
elab_rules : command
  | `(certify_loop_resources_part $r) => loopPart "loop_resources" r.getString do
    let f ← loopFn
    let ns ← partNs f "Resources"
    let gen ← exportNs
    let doc ← fuelFor f.qualified
    let fuel ← match Certify.Loop.Resources.Fuel.ofLoopFuel doc with
      | .ok x => pure x
      | .error e => refusePart "resources" e
    let stage ← finalEvmStageRef doc
    let prog ← needConst (gen ++ Name.mkSimple stage.defn)
    let bytecode ← needConst (gen ++ `bytecode)
    let call : Certify.Loop.CallShape := { sel := f.selector, nargs := ← argWords f.selector }
    -- The main certificate (route loop, known or recursive), each document read once, typed at its
    -- version (`PartM.asmCerts`), and stated from that value for the stage the resources are
    -- searched on and the manifest's bytecode (`AsmCertJ.toDocFor`): a certificate for another
    -- stage, stage digest or bytecode is refused with the class `asm_target`, as the request
    -- reader's own binding is.
    let target : Certify.Stages.AsmTarget :=
      { stage := stage.file, stageSha256 := stage.sha256, bytecodeSha256 := (← manifest).bytecode.sha256 }
    let certs ← try PartM.asmCerts catch e => do
      let text ← e.toMessageData.toString
      if refusalKind? text == some Certify.Stages.asmTargetKind then throw e
      refusePart "input" text
    let docs ← certs.mapM fun (d, a) => match a.toDocFor target with
      | .ok x => pure x
      | .error f => refusePart f.kind s!"the request's asm_cert document {d.path}: {f.message}"
    let asmCert ← match docs.filter isMainCert with
      | #[] => pure none
      | #[d] => pure (some d)
      | _ => refusePart "input" "the request names several asm_cert documents of route loop, known or recursive"
    Certify.Loop.Resources.runResourcesWith { ns, prog, bytecode, call, fuel, asmCert }
    for n in [`check_ok, `loops, `premises, `resources_evmir] do
      if (← getEnv).contains (ns ++ n) then recordDecl (ns ++ n)
macro_rules | `(#certify loop_resources $r) => `(certify_loop_resources_part $r)

syntax (name := certifyLoopFuelPart) "certify_loop_fuel_part " str : command
elab_rules : command
  | `(certify_loop_fuel_part $r) => loopPart "loop_fuel" r.getString do
    let mut refused : Option String := none
    let routes ← loopRoutes
    if routes.isEmpty then refusePart "input" "the request routes no loop function"
    for rt in routes do
      let lf ← fuelFor rt.function
      match lf.verdict with
      | .ok G =>
        PartM.record { name := s!"{rt.function}.loop_fuel", status := .checked }
        PartM.probe s!"{rt.function}" (Json.mkObj [("bound", toString G)])
      | .error why =>
        PartM.record { name := s!"{rt.function}.loop_fuel", status := .refused, why := some why,
                       failureClass := some "gas_bound" }
        if refused.isNone then refused := some why
    if let some why := refused then
      throwError (Certify.Loop.refusalText "resource" why)
macro_rules | `(#certify loop_fuel $r) => `(certify_loop_fuel_part $r)

end Certify.Loop.Part
