import Certify.Tests.Footprint.Run.Docs
import Certify.Tests.Footprint.Tok
import Certify.Data.CallerRoute
import Certify.Modules
import Certify.Tests.Footprint.Run.Flat.Statement
import Certify.Tests.Footprint.Run.Nested.Statement

/-! # One caller route for the footprint runs: the decision, the plan, the Lowering and the statement

A spec whose functions read mappings is stated under each call's footprint premise, which names the
fixed caller (`CallFootprintSep 0x2000`), with the connected theorems proved for it. The caller
route's decision (`Certify.Data.CallerRoute.decide`, step 4) takes the fixed caller for such a spec,
so every consumer of the decision agrees:

* the decision from the request's documents (`routeOfDocuments` with `probeOfDocumentsWith`, the
  Lean-built Tok's source unit in place of a translated `solc_ast`): `tok_flat` and `tok_nested`
  are the fixed caller, for the spec over mappings; `tok_ping` (the same contract and program, the
  spec of `ping`, which reads no mapping) stays every caller, with the checker with contexts' bound;
* the module plan on that decision (`Certify.Modules.decideOfAnswer`, then `plan`): no `CtxGas` and
  no `AnyCaller` module for `tok_flat` and `tok_nested`; both for `tok_ping`;
* the decision the parts made from the run's built modules (`probeOfEnv`), as their reports record it
  (probe `caller_route`): the Lowering's and the Statement's of `tok_flat` and `tok_nested` are the
  fixed caller, the documents' decision.

At the parent of this change the decision gave `tok_flat` and `tok_nested` every caller, and the plan
planned `CtxGas` and `AnyCaller` for them while their statements took the fixed caller. -/

namespace Certify.Tests.Footprint.Run.Route

open Lean Certify.Schema

/-- The route's answer, as these tests read it. -/
structure RouteView where
  caller : String
  gas : Option Nat := none
  note : String
  deriving FromJson

/-- The probes of a part's report, as these tests read them. -/
structure ProbesView where
  caller_route : RouteView
  deriving FromJson

/-- A part's report, as these tests read it. -/
structure ReportView where
  probes : ProbesView
  deriving FromJson

/-- The decision of the run `r` from its documents. -/
def documentsRoute (r : RunSpec) : IO (CertifyRequest × System.FilePath × Json) := do
  let (req, dir) ← readRequest (r.dir / "request.json")
  let j ← Certify.Data.CallerRoute.routeOfDocuments req dir
    (Certify.Data.CallerRoute.probeOfDocumentsWith req dir (pure Certify.Tests.Footprint.Tok.importedSourceUnit))
  return (req, dir, j)

/-- The caller route a part's report records. -/
def reportRoute (r : RunSpec) (module : String) : IO RouteView := do
  let path := r.dir / s!"{module}.report.json"
  let body ← IO.ofExcept (Certify.Schema.parseDocument (← IO.FS.readFile path) >>=
    Certify.Schema.openEnvelope "lean_report")
  let v : ReportView ← IO.ofExcept (fromJson? body)
  return v.probes.caller_route

end Certify.Tests.Footprint.Run.Route

open Lean Certify.Tests.Footprint.Run Certify.Tests.Footprint.Run.Route in
/-- info: tok_flat: route 0x2000 (caller route: the fixed caller 0x2000 (a spec over mappings: each call's footprint premise names the fixed caller, and the spec connection proves its theorems for it)); plan: ctxgas false, any_caller false
tok_nested: route 0x2000 (caller route: the fixed caller 0x2000 (a spec over mappings: each call's footprint premise names the fixed caller, and the spec connection proves its theorems for it)); plan: ctxgas false, any_caller false
tok_ping: route any (gas 6851006); plan: ctxgas true, any_caller true -/
#guard_msgs in
#eval show IO Unit from do
  for r in [flat, nested, ping] do
    let (req, dir, j) ← documentsRoute r
    let v : RouteView ← IO.ofExcept (fromJson? j)
    let any ← IO.ofExcept (Certify.Modules.decideOfAnswer req j)
    let inp ← Certify.Modules.readInputs req dir
    let ps ← IO.ofExcept (Certify.Modules.plan req { inp with anyCaller := any })
    let route := if v.caller == "any" then s!"any (gas {v.gas.getD 0})" else s!"{v.caller} ({v.note})"
    IO.println s!"{r.name}: route {route}; plan: ctxgas {ps.any (·.part == "ctxgas")}, any_caller {ps.any (·.part == "any_caller")}"

open Lean Certify.Tests.Footprint.Run Certify.Tests.Footprint.Run.Route in
-- The parts' own decisions, from the built modules, are the documents' decision.
/-- info: tok_flat: Lowering 0x2000, Statement 0x2000, documents 0x2000
tok_nested: Lowering 0x2000, Statement 0x2000, documents 0x2000 -/
#guard_msgs in
#eval show IO Unit from do
  for (r, root) in [(flat, "Certify.Tests.Footprint.Run.Flat"), (nested, "Certify.Tests.Footprint.Run.Nested")] do
    let (_, _, j) ← documentsRoute r
    let v : RouteView ← IO.ofExcept (fromJson? j)
    let low ← reportRoute r s!"{root}.Lowering"
    let st ← reportRoute r s!"{root}.Statement"
    IO.println s!"{r.name}: Lowering {low.caller}, Statement {st.caller}, documents {v.caller}"
