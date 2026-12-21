import Certify.Loop.Part.Common
import Certify.Loop.Final
import Certify.Loop.FinalCore
import Certify.Loop.Inventory
import Certify.Loop.NonVac
import Certify.Loop.Part.Obl

/-!
# The loop route's composition parts

`#certify <part> "<request>"` for the modules of solar's `loop_final.py`, each the command of
Certify/Loop/{Final,FinalCore,Inventory,NonVac}.lean with its input taken from the request, its
documents and the run's constants (evaluated in the interpreter), never from generated text:

| part | module (several loop functions / one) | input |
|---|---|---|
| `loop_valid` | `<name>.Loop.<fn>.Valid` / `<name>.LoopValid` | selector (route), argument words (`interface`), limit (`loop_fuel`) |
| `loop_nonvac` | `<name>.Loop.<fn>.NonVac` / `<name>.LoopNonVac` | the export's bundle (`<module>.gen.<C>.Spec.<C>`): the function's spec index and return count; `Kmax` (`loop_fuel`'s `max_iterations`); the witness storage `[(1, 0)]` and word `1` |
| `loop_join` | `<name>.Loop.<fn>.Join` / `<name>.LoopJoin` | route, `loop_fuel` (`Kmax`, per-iteration and exit gas), `sigOf` evaluated on the checked contract, the backend stage theorem, the spec bridge when `<module>.LoopSpec.<fn>_loop_spec` is in the environment |
| `loop_parts` | `<name>.LoopJoin` (several functions) | every loop route's `<module>.Loop.<fn>.Join.join`, with the statement `loop_join` gives it (`loop_fuel`'s `Kmax` and gas, the bundle when the spec bridge is in the environment) |
| `loop_core` | `<name>.LoopCore` | the source module `<module>.Src`, the checkout path `Certified/<name>/<source.path>`, the selector table (`interface`) |
| `loop_inventory` | `<name>.LoopSpecInventory` | the bundle's specs (evaluated), the request's source SHA-256, the loop functions the bundle does not specify |
-/

namespace Certify.Loop.Part

open Lean Elab Command Certify Schema

/-- The numbers of the function's `loop_fuel` document (its bounded or out-of-gas outcome). -/
def fuelNumbers (f : LoopFn) : PartM Certify.Loop.FuelNumbers := do
  match (← fuelFor f.qualified).outcome with
  | .bounded n | .outOfGas n _ => return n
  | .unsupported why => refusePart "resource" why

/-- The iteration bound `Kmax` of a `loop_fuel` document's numbers (its `max_iterations`). -/
def fuelKmax (n : Certify.Loop.FuelNumbers) : PartM Nat := do
  if n.maxIterations < 0 then refusePart "input" s!"loop_fuel.max_iterations: {n.maxIterations} is negative"
  return n.maxIterations.toNat

/-- The loop's limit as the commands' `Limit`: argument `i` for `{"arg": i}`, else its kind. -/
def limitJson (n : Certify.Loop.FuelNumbers) : Json :=
  match n.limit with
  | .arg i => Json.mkObj [("kind", "arg"), ("index", i)]
  | .literal _ => Json.mkObj [("kind", "literal"), ("index", 0)]
  | .slot _ => Json.mkObj [("kind", "slot"), ("index", 0)]

/-- The call shape of the function. -/
def callShape (f : LoopFn) : PartM Json := do
  let n ← fuelNumbers f
  return Json.mkObj [("sel", f.selector), ("nargs", ← argWords f.selector), ("limit", limitJson n)]

/-- A module's namespace: `<module>.Loop.<fn>.<part>`, or `<module>.Loop<part>` in the
one-function forms. -/
def partNs (f : LoopFn) (part : String) : PartM Name := do
  let ns ← runNs
  return match f.dir with
    | some _ => ns ++ `Loop ++ Name.mkSimple f.fn ++ Name.mkSimple part
    | none => ns ++ Name.mkSimple s!"Loop{part}"

/-- The export's spec bundle constant. -/
def bundleName : PartM Name := do
  let req := (← read).req
  let C := Name.mkSimple req.contract
  return (← runNs) ++ `gen ++ C ++ `Spec ++ C

/-- The bundle's specs: name and selector, in order, and each spec's return count. -/
def bundleSpecs (b : Name) : PartM (List ((String × Nat) × Nat)) := do
  evalTerm _ (← `(List ((String × Nat) × Nat))) (← `(($(mkIdent b)).spec.specs.map fun s => ((s.name, s.selector), s.rets.length)))

/-- The checked contract term of the run. -/
def contractTerm : PartM Term := do
  let src ← needConst ((← runNs) ++ `Src ++ `importedSourceUnit)
  `(SolidCore.Solidity.TypeCheck.CheckedInput.contract $(mkIdent src) $(Syntax.mkStrLit (← read).req.contract))

syntax (name := certifyLoopValidPart) "certify_loop_valid_part " str : command
elab_rules : command
  | `(certify_loop_valid_part $r) => loopPart "loop_valid" r.getString do
    let f ← loopFn
    let ns ← partNs f "Valid"
    Certify.Loop.Final.runValid (Json.mkObj [("ns", toString ns), ("call", ← callShape f)])
    recordDecl (ns ++ `valid)
macro_rules | `(#certify loop_valid $r) => `(certify_loop_valid_part $r)

syntax (name := certifyLoopNonVacPart) "certify_loop_nonvac_part " str : command
elab_rules : command
  | `(certify_loop_nonvac_part $r) => loopPart "loop_nonvac" r.getString do
    let f ← loopFn
    let ns ← partNs f "NonVac"
    let b ← needConst (← bundleName)
    let specs ← bundleSpecs b
    let some i := specs.findIdx? (·.1.2 == f.selector)
      | refusePart "nonvacuous" s!"the export {b} does not specify {f.qualified}"
    let n ← fuelNumbers f
    let valid ← needConst ((← partNs f "Valid") ++ `valid)
    Certify.Loop.NonVac.runNonVac (Json.mkObj [("ns", toString ns), ("bundle", toString b),
      ("valid", toString valid), ("sel", f.selector), ("nargs", ← argWords f.selector), ("index", i),
      ("nrets", specs[i]!.2), ("word", 1), ("Kmax", ← fuelKmax n),
      ("storage", toJson [(1, 0)])])
    recordDecl (ns ++ `decodes); recordDecl (ns ++ `post_rejects)
macro_rules | `(#certify loop_nonvac $r) => `(certify_loop_nonvac_part $r)

/-- The backend stage theorem of the run (`<name>_mir_to_evmir`), under the proofs' namespace. -/
def backendStage : PartM Name := do
  let name := (← read).req.name
  let camel := String.join ((name.splitOn "_").map fun s => s.capitalize)
  let leaf := Name.mkSimple s!"{name}_mir_to_evmir"
  for ns in [`SolarTV.Milestone.X, Name.str `SolarTV.Milestone camel] do
    if (← getEnv).contains (ns ++ leaf) then return ns ++ leaf
  refusePart "input" s!"no backend stage theorem {leaf} (import the run's Proofs.Stages)"

syntax (name := certifyLoopJoinPart) "certify_loop_join_part " str : command
elab_rules : command
  | `(certify_loop_join_part $r) => loopPart "loop_join" r.getString do
    let f ← loopFn
    let req := (← read).req
    let ns ← partNs f "Join"
    let n ← fuelNumbers f
    let sig : Option (List Nat × Bool) ← evalTerm _ (← `(Option (List Nat × Bool)))
      (← `(Verify.LoopSource.Equiv.EraseLoopFinal.sigOf ($(← contractTerm)) $(Syntax.mkNumLit (toString f.selector))))
    let some (widths, words) := sig | refusePart "join" s!"sigOf: {f.qualified} has no word signature"
    let run ← runNs
    let loopSpec := run ++ `LoopSpec ++ Name.mkSimple s!"{f.fn}_loop_spec"
    let spec : Json ← if (← getEnv).contains loopSpec then
        pure (Json.mkObj [("bundle", toString (← bundleName)), ("loopSpec", toString loopSpec),
          ("core", toString (run ++ `LoopCore ++ `contract?))])
      else pure Json.null
    let route := match f.route with | .while _ => "while" | _ => "erasure"
    Certify.Loop.Final.runJoin (Json.mkObj [("ns", toString ns), ("contract", req.contract),
      ("source", toString (run ++ `Src ++ `importedSourceUnit)), ("call", ← callShape f),
      ("loops", toString (run ++ `Loops ++ Name.mkSimple f.fn)), ("resources", toString (← partNs f "Resources")),
      ("valid", toString ((← partNs f "Valid") ++ `valid)), ("stage", toString (← backendStage)),
      ("route", route), ("Kmax", ← fuelKmax n),
      ("per_iteration_gas", n.perIterationGas), ("exit_gas", n.exitGas),
      ("widths", toJson widths), ("words", words), ("spec", spec)])
    recordDecl (ns ++ `join)
macro_rules | `(#certify loop_join $r) => `(certify_loop_join_part $r)

syntax (name := certifyLoopPartsPart) "certify_loop_parts_part " str : command
elab_rules : command
  | `(certify_loop_parts_part $r) => loopPart "loop_parts" r.getString do
    let run ← runNs
    let routes ← loopRoutes
    if routes.isEmpty then refusePart "input" "the request routes no loop function"
    let dirs := routes.map fun r =>
      run ++ `Loop ++ Name.mkSimple ((r.function.splitOn ".").getLastD r.function)
    -- Each join's expected statement, as loop_join states it: the function's loop_fuel bound and
    -- gas, and the export's bundle when the function's spec bridge is in the environment.
    let joins ← routes.toList.mapM fun r => do
      let fn := (r.function.splitOn ".").getLastD r.function
      let d := run ++ `Loop ++ Name.mkSimple fn
      let n ← match (← fuelFor r.function).outcome with
        | .bounded n | .outOfGas n _ => pure n
        | .unsupported why => refusePart "resource" why
      let loopSpec := run ++ `LoopSpec ++ Name.mkSimple s!"{fn}_loop_spec"
      let bundle ← if (← getEnv).contains loopSpec then pure (some (toString (← bundleName))) else pure none
      return ({ join := toString (d ++ `Join ++ `join), code := toString (d ++ `Resources ++ `code),
                valid := toString (d ++ `Valid ++ `valid), Kmax := ← fuelKmax n,
                per_iteration_gas := n.perIterationGas, exit_gas := n.exitGas, bundle } :
              Certify.Loop.Final.PartJoin)
    Certify.Loop.Final.runParts (Json.mkObj [("contract", (← read).req.contract),
      ("source", toString (run ++ `Src ++ `importedSourceUnit)), ("joins", toJson joins)])
    for d in dirs do recordDecl (d ++ `Join ++ `join)
macro_rules | `(#certify loop_parts $r) => `(certify_loop_parts_part $r)

/-- The selector table of the `interface` document: each function's signature and selector. -/
def selectorTable : PartM (List (String × Nat)) := do
  return (← document InterfaceJ "interface").functions.toList.map fun f => (f.signature, f.selector)

syntax (name := certifyLoopCorePart) "certify_loop_core_part " str : command
elab_rules : command
  | `(certify_loop_core_part $r) => loopPart "loop_core" r.getString do
    let req := (← read).req
    let run ← runNs
    Certify.Loop.FinalCore.runCore (Json.mkObj [("ns", toString (run ++ `LoopCore)),
      ("source", toString (run ++ `Src)), ("contract", req.contract),
      ("relSrc", s!"Certified/{req.name}/{req.source.path}"), ("entries", toJson (← selectorTable))])
    recordDecl (run ++ `LoopCore ++ `contract?)
macro_rules | `(#certify loop_core $r) => `(certify_loop_core_part $r)

syntax (name := certifyLoopInventoryPart) "certify_loop_inventory_part " str : command
elab_rules : command
  | `(certify_loop_inventory_part $r) => loopPart "loop_inventory" r.getString do
    let req := (← read).req
    let run ← runNs
    let b ← needConst (← bundleName)
    let specs ← bundleSpecs b
    let nospec := (← loopRoutes).toList.filter (fun r => !specs.any (·.1.2 == r.selector)) |>.map fun r =>
      Json.mkObj [("fn", (r.function.splitOn ".").getLastD r.function), ("qualified", r.function), ("sel", r.selector)]
    let ns := run ++ `LoopSpecInventory
    let C := Name.mkSimple req.contract
    Certify.Loop.Inventory.runInventory (Json.mkObj [("ns", toString ns),
      ("manifest", toString (run ++ `gen ++ C ++ `Spec ++ `manifest)), ("bundle", toString b),
      ("sourceSha256", req.source.sha256), ("inventory", toJson (specs.map (·.1))), ("nospec", toJson nospec)])
    for d in (← getEnv).constants.map₂.toList do
      if ns.isPrefixOf d.1 && d.2.isThm && !d.1.isInternal then recordDecl d.1
macro_rules | `(#certify loop_inventory $r) => `(certify_loop_inventory_part $r)

end Certify.Loop.Part
