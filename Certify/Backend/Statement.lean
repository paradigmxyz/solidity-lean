import Lean
import Certify.Command
import Certify.Backend.Output
import Certify.Backend.Match
import Certify.Audit.NonVacuity

/-!
# `#certify backend_statement "<request>"`: the backend's propositions, apart from their proofs

The composition of the driver's published statement with the backend's proof publishes two
propositions in the namespace `<Contract>Certificate` (`Certify.Backend.Certificate`): the
composition at the first lowered MIR, and the receipt the closure replay checks. Each has its own
hypotheses (the message whose code is the exact runtime bytes, the gas within the frame's limit, the
call the driver's statement covers), so each has its own non-vacuity companion
(`Certify.Audit.NonVacuity`), whose instance is computed in a module that does not see the
proof. This part declares the propositions, before any proof:

* `<main>.Statement`, where `<main>` is `spec_to_bytecode` (tier certified) or
  `source_to_bytecode` (tier compiled): for every message whose code is the exact runtime
  bytes, every transaction state, substate, storage, limit and gas within it, every runner of the
  child messages, and every call the driver's statement covers, the source's result and the
  observation `o` EthLib's frame ends with, which is out of gas below the path's gas threshold
  and from it on has the source's status and output with exactly the path's charge deducted. The
  claim is stated so that only the hypotheses reach the companion's instance: one `if` on the
  threshold (as two implications, the threshold and its negation would both read as hypotheses of
  the claim, and their instance could never hold), and at the certified tier the specification's
  allowed statuses and postcondition through the certified shape the driver's statement states them
  with (`CertifiedAt`, whose own fields carry them; opened, its cases are a disjunction the walk
  cannot read);
* `Statement`, the receipt's proposition: the driver's published statement, the byte binding,
  `stage_match` and `<main>.Statement`. `backend_receipt`'s `Receipt` states the same proposition
  (its own value, so that the replayed statement's digest is the proposition's).

The run's module `Backend.<Contract>Satisfiable` (planned by `Certify.Modules`, importing only
this part's module and `Certify.Audit.NonVacuity`) then defines both companions' instances,
`<main>.Satisfiable := certify_sat% <main>.Statement` and
`Satisfiable := certify_sat% Statement`.

Every name is the driver's (from the request: module, contract, tier) or the backend's (its adapter
namespace, read from the environment as `backend_match` reads it, and the fork the
`backend_output` document names).
-/

namespace Certify.Backend

open Lean Elab Command Meta Schema

/-- What the certificate's commands name: the driver's declarations and the backend's. -/
structure CertNames where
  /-- `<module>.Final` and `<module>.Lowering`. -/
  final : Name
  lowering : Name
  /-- The backend's adapter namespace. -/
  adapter : Name
  /-- The fork constant, `EthLib.Base.Fork.<fork>`. -/
  fork : Name

/-- The identifier of a name. -/
def mkId (n : Name) : Ident := mkIdent n

/-- The composition the tier publishes: `spec_to_bytecode` (certified) or
`source_to_bytecode` (compiled); none for another tier. -/
def mainOf : Tier → Option Name
  | .certified => some `spec_to_bytecode
  | .compiled => some `source_to_bytecode
  | _ => none

/-- The certificate's namespace: `<Contract>Certificate`. -/
def certNamespace (req : CertifyRequest) : Name := Name.mkSimple s!"{req.contract}Certificate"

/-- The scope the certificate's commands are elaborated in: its namespace, the adapter's namespace
and the backend's opens. -/
def certOpens (adapter : Name) (r : BackendRoots := {}) : List OpenDecl :=
  [.simple adapter [], .explicit `Journal (r.tv ++ `Execution.Journal),
   .explicit `Stop (r.tv ++ `EVM.State.Stop), .simple (r.tv ++ `EVM.State.BudgetedPath) [],
   .simple (r.tv ++ `EVM.State.SymbolicEntry) [], .simple `EthLib.Base [],
   .simple `EthLib.Execution.State [], .simple `EthLib.Execution.Evm []]

/-- A refusal of a backend part with its class, as the JSON message the report's classification
reads. -/
def refusal (cls why : String) : String :=
  Json.compress (Json.mkObj [("ok", false), ("kind", cls), ("message", s!"backend: {why}")])

/-- The names the request and the backend give the certificate. With `final`, the driver's
published theorem must be imported and its headline's companion must hold, linked and checked
(`Certify.Audit.NonVacuity.holds` on `<module>.Final`); without it, only its statement must be. -/
def certNames (final : Bool := true) : PartM (CertNames × Name) := do
  let c ← read
  let some (out, _) ← (readBackendOutput c.req c.dir : IO _)
    | throwError "backend: the request names no backend_output document"
  for d in c.req.documents.filter (·.kind == "backend_output") do PartM.noteDocument d
  let isLocal ← localModules out
  let adapter ← adapterNamespace isLocal
  let module := c.req.module.toName
  let fork := `EthLib.Base.Fork ++ Name.mkSimple out.fork
  unless (← getEnv).contains fork do throwError "backend: no fork {fork}"
  for s in [`stage_match, `full_composition, `runtime, `sourceResult, `meterSource] do
    unless (← getEnv).contains (adapter ++ s) do
      throwError "backend: {adapter ++ s} is not declared (is backend_match's module imported?)"
  unless (← getEnv).contains (module ++ `Final.Statement) do
    throwError "backend: the driver's {module ++ `Final.Statement} is not imported"
  if final then
    unless (← getEnv).contains (module ++ `Final.final) do
      throwError "backend: the driver's {module ++ `Final.final} is not imported"
    -- The published headline's companion: the backend's theorems rest on the headline.
    if let .error (cls, why) ← (liftTermElabM (Certify.Audit.NonVacuity.holds (module ++ `Final)) : CommandElabM _) then
      throwError (refusal cls why)
  return ({ final := module ++ `Final, lowering := module ++ `Lowering, adapter, fork }, adapter)

/-- Elaborates `cmds` in the certificate's scope. -/
def elabInCertScope (ns adapter : Name) (cmds : Array Command) : PartM Unit := do
  withScope (fun sc => { sc with currNamespace := ns, openDecls := certOpens adapter }) do
    for cmd in cmds do
      elabCommand cmd
  if (← MonadLog.hasErrors) then throwError "backend: a certificate declaration did not check"

set_option hygiene false in
/-- The certified tier's propositions: `spec`, `ctx` and `spec_to_bytecode.Statement`. -/
def certifiedStatements (n : CertNames) : CommandElabM (Array Command) := do
  let F (s : Name) := mkId (n.final ++ s)
  let fork := mkId n.fork
  return #[
    ← `(command| /-- The driver's published specification. -/ abbrev spec := $(F `spec)),
    ← `(command| /-- The context the driver's statement covers. -/
        abbrev ctx := SolidCore.Verify.Generic.Context.default),
    ← `(command| /-- **Specification to bytecode.** For every message whose code is the exact runtime
        bytes, every call the driver's statement covers and every gas within the frame's limit: the
        checked source `c` is certified in the covered context (`CertifiedAt`, as the driver's
        published statement states it: equivalence, termination, resources, and the exported
        specification's allowed statuses and postcondition of every valid call's result), has the
        result `obs` on the call, and EthLib's frame ends with an observation `o`: below the path's gas
        threshold out of gas; from it on with the source's status and output, and exactly the path's
        charge deducted. -/
        def spec_to_bytecode.Statement : Prop :=
          ∀ (msg : Message $fork), msg.code = runtime →
            ∀ (state : TransactionState) (substate : Substate) (storage : List (Nat × Nat))
              (limit gas : Nat) (children : MessageRunner $fork Nat limit) (fits : gas ≤ limit),
              spec.Valid ctx (callOf msg storage) →
              ∃ c, $(F `src).checked = .ok c ∧
                SolidCore.Verify.Generic.CertifiedAt ($(F `src).semAt ctx) c ctx
                  (SolidCore.Verify.Generic.runtimeCode $(F `runtimeBytes)) (spec.Valid ctx) (spec.Allowed ctx)
                  (spec.Post ctx) (spec.gas ctx) ∧
                ∃ obs : SolarTV.Observable, ($(F `src).semAt ctx).run c (callOf msg storage) = some obs ∧
                ∃ o : Observation,
                  ((run limit children (startFrame msg state substate gas) fits).map observe).toOption = some o ∧
                  (if gas < required (fees (environment msg)) then o = ⟨.outOfGas, [], 0⟩
                   else (o.stop = .success ↔ obs.success = true) ∧ o.output.map BitVec.toNat = obs.output ∧
                     o.gas = gas - charged (fees (environment msg))))]

set_option hygiene false in
/-- The compiled tier's proposition: `source_to_bytecode.Statement` (the source's result itself). -/
def compiledStatements (n : CertNames) : CommandElabM (Array Command) := do
  let L (s : Name) := mkId (n.lowering ++ s)
  let fork := mkId n.fork
  return #[
    ← `(command| /-- **Source to bytecode, through the backend proof.** For every message whose code is
        the exact runtime bytes and every call the driver's statement covers, the checked source has a
        result `obs`, and at every gas within the frame's limit EthLib's frame ends with an
        observation `o`: below the path's gas threshold out of gas; from it on with the source's
        status and output, and exactly the path's charge deducted. -/
        def source_to_bytecode.Statement : Prop :=
          ∀ (msg : Message $fork), msg.code = runtime →
            ∀ (state : TransactionState) (substate : Substate) (storage : List (Nat × Nat))
              (limit gas : Nat) (children : MessageRunner $fork Nat limit) (fits : gas ≤ limit),
              SolidCore.Refinement.Shapes.genericValid $(L `fns) $(L `storageLit) (callOf msg storage) →
              ∃ c obs, $(L `contract?) = .ok c ∧
                (SolidCore.Refinement.solidCore $(L `fuel)).run c (callOf msg storage) = some obs ∧
                ∃ o : Observation,
                  ((run limit children (startFrame msg state substate gas) fits).map observe).toOption = some o ∧
                  (if gas < required (fees (environment msg)) then o = ⟨.outOfGas, [], 0⟩
                   else (o.stop = .success ↔ obs.success = true) ∧ o.output.map BitVec.toNat = obs.output ∧
                     o.gas = gas - charged (fees (environment msg))))]

set_option hygiene false in
/-- The receipt's proposition, `Statement` (or `name`): the published statement, the byte
binding, `stage_match` and the composition `<main>.Statement`. -/
def receiptStatement (n : CertNames) (main : Name) (name : Name := `Statement) : CommandElabM Command := do
  let F (s : Name) := mkId (n.final ++ s)
  let runtime := mkId (n.adapter ++ `runtime)
  let stageMatch := mkId (n.adapter ++ `stage_match)
  let mainStmt := mkId (main ++ `Statement)
  let declName := mkId name
  `(command| /-- The receipt's statement. -/
      def $declName : Prop :=
        $(F `Statement) ∧
          ($runtime).data.toList.map (·.toNat) = $(F `runtimeBytes) ∧
          (type_of% @$stageMatch) ∧
          $mainStmt)

/-- The statements of the tier's composition and of the receipt, and the composition's name. -/
def statementCommands (n : CertNames) (tier : Tier) : CommandElabM (Array Command × Name) := do
  let some main := mainOf tier | throwError "backend_statement: no composition for tier {repr tier}"
  let cmds ← if tier == .certified then certifiedStatements n else compiledStatements n
  return (cmds.push (← receiptStatement n main), main)

/-- The `backend_statement` part. -/
def backendStatement : PartM Unit := do
  let c ← read
  let (names, adapter) ← certNames (final := false)
  let ns := certNamespace c.req
  let (cmds, main) ← statementCommands names c.req.tier
  elabInCertScope ns adapter cmds
  let stmts := [ns ++ main ++ `Statement, ns ++ `Statement]
  for s in stmts do
    unless (← getEnv).contains s do throwError "backend_statement: {s} was not declared"
  PartM.probe "namespace" (toJson ns.toString)
  PartM.probe "statements" (toJson (stmts.map (·.toString)))

syntax (name := certifyBackendStatement) "certify_backend_statement " str : command

elab_rules : command
  | `(certify_backend_statement $r) => runPart "backend_statement" r.getString (withSyncKernel backendStatement)

macro_rules | `(#certify backend_statement $r) => `(certify_backend_statement $r)

end Certify.Backend
