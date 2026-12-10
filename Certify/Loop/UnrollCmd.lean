import Lean
import Certify.Loop.Unroll

/-!
# The unroll route as a command

unroll_route SRC "Contract" evaluates the source unit SRC (an imported constant, such as a run's
Src.importedSourceUnit), classifies the contract's loops with Certify.Loop.Unroll.classify and adds

* def unrollRoute : List Certify.Loop.Unroll.LoopClass, the classification, and
* theorem unrollRoute_eq : Certify.Loop.Unroll.classify SRC "Contract" = unrollRoute, checked by
  the kernel's evaluation (decide +kernel),

and logs the route record as JSON. #unroll_route SRC "Contract" only logs the record.

lake exe certify unroll MODULE SRC CONTRACT imports MODULE, evaluates SRC and prints the same
record (exit 0), or {"ok":false,...} and exit 2 when SRC is not a source unit of MODULE or declares
no contract CONTRACT (a contract it does not declare is never read as one without loops).
-/

namespace Certify.Loop.Unroll

open Lean Elab Command Meta SolidCore.Solidity

/-- The refusal record of this step. -/
def refusal (reason : String) : String :=
  Json.compress (Json.mkObj [("ok", false), ("step", "loop_unroll"), ("reason", reason)])

/-- The source unit a constant names, evaluated in the interpreter. -/
unsafe def evalSourceUnitUnsafe (env : Environment) (opts : Options) (n : Lean.Name) :
    Except String SourceUnit :=
  env.evalConstCheck SourceUnit opts ``SourceUnit n

@[implemented_by evalSourceUnitUnsafe]
opaque evalSourceUnit (env : Environment) (opts : Options) (n : Lean.Name) :
    Except String SourceUnit

/-- Classifies the loops of a contract of an imported source unit and logs the route record. -/
syntax (name := unrollRouteInfo) "#unroll_route " ident str : command

/-- Classifies the loops of a contract of an imported source unit, adds the classification as
unrollRoute with the kernel-checked theorem unrollRoute_eq, and logs the route record. -/
syntax (name := unrollRoute) "unroll_route " ident str : command

/-- The refusal reason for a contract the source unit does not declare. -/
def absent (src : Lean.Name) (contract : String) : String :=
  s!"{src} declares no contract {contract}"

/-- The source unit's constant and the classification of the contract's loops; a contract the
source unit does not declare is refused. -/
def classifyCmd (src : Ident) (contract : StrLit) : CommandElabM (Lean.Name × List LoopClass) := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  match evalSourceUnit (← getEnv) (← getOptions) n with
  | .ok u =>
    unless hasContract u contract.getString do
      throwError (refusal (absent n contract.getString))
    let cs := classify u contract.getString
    logInfo m!"{(routeJson contract.getString cs).compress}"
    return (n, cs)
  | .error e => throwError (refusal s!"{n} is not a source unit: {e}")

@[command_elab unrollRouteInfo]
def elabUnrollRouteInfo : CommandElab
  | `(#unroll_route $src:ident $contract:str) => do
    let _ ← classifyCmd src contract
  | _ => throwUnsupportedSyntax

@[command_elab unrollRoute]
def elabUnrollRoute : CommandElab
  | `(unroll_route $src:ident $contract:str) => do
    let (n, cs) ← classifyCmd src contract
    let declName := (← getCurrNamespace) ++ `unrollRoute
    liftTermElabM do
      addAndCompile <| .defnDecl {
        name := declName, levelParams := [],
        type := mkApp (mkConst ``List [levelZero]) (mkConst ``LoopClass),
        value := toExpr cs, hints := .abbrev, safety := .safe }
    let routeId := mkIdent `unrollRoute
    let thmId := mkIdent `unrollRoute_eq
    let srcId := mkIdent n
    let stx ← `(command|
      theorem $thmId : Certify.Loop.Unroll.classify $srcId $contract = $routeId := by decide +kernel)
    elabCommand stx
  | _ => throwUnsupportedSyntax

/-- The usage of the unroll command (registered in Certify.Cli as unroll). -/
def cliUsage : String := "unroll MODULE SRC CONTRACT"

/-- The line lake exe certify unroll prints for the source unit SRC of an environment that imports
its module: the route record, or the refusal when SRC is not a source unit or declares no contract
CONTRACT. Certify.Loop.UnrollCli
evaluates it in the interpreter. -/
def cliLine (env : Environment) (src contract : String) : String :=
  let n := src.toName
  match evalSourceUnit env {} n with
  | .ok u =>
    if hasContract u contract then (routeJson contract (classify u contract)).compress
    else refusal (absent n contract)
  | .error e => refusal s!"{n} is not a source unit: {e}"

/-- lake exe certify unroll MODULE SRC CONTRACT, run with this module linked (the executable runs
Certify.Loop.UnrollCli instead, which links no proof library). -/
def cliRun : List String → IO UInt32
  | [modName, src, contract] => do
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := modName.toName }] {}
    let out := cliLine env src contract
    IO.println out
    return (if out.startsWith "{\"ok\":false" then 2 else 0)
  | _ => do
    IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"),
      ("message", "usage: certify " ++ cliUsage)]))
    return 2

end Certify.Loop.Unroll
