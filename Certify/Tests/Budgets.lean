import Certify.SpecConnect.Part
import Certify.Stages.Run
import Certify.Loop.Budget
import Certify.Tests.Schema26

/-! # A part runs within its module's budget

A request's `lean.budgets` (2.6) gives a module its own budget (`partBudget`): the part elaborating
that module runs with the entry, which may be above the request's own `lean.heartbeats` and
`lean.max_rec_depth` or below them, and every other part with the request's. Within a part, a
proof's own budget only lowers the part's. The parts here run in this module,
`Certify.Tests.Budgets`, on 2.6 requests whose budgets name it or another module:

* `raise`: the entry (300000 thousand heartbeats, depth 700) is above the request's (200, 400), and
  the part runs with it;
* `lower`: the entry (150, 300) is below the request's (200000, Lean's depth), and the part runs with it;
* `fallback`: the budgets name another module only, so the part runs with the request's (200, 400);
* in each, a proof asking for 4000000 runs within the part's budget: the spec connection's helper
  (`proveThm`), `budgetUnder` and `heartbeatBudget` lower it, and the spec connection's configuration
  takes the part's heartbeats;
* `small`: an entry of 1 thousand heartbeats is too small for the theorem the part declares (its
  proof allocates past it), which fails as a timeout naming the limit (Lean names it in thousands: 1);
* `shallow`: an entry of depth 64 is too small for the theorem the part declares (its proof nests
  1000 levels), which fails at the recursion depth, naming it. -/

namespace Certify.Tests.Budgets

open Lean Elab Command Certify Certify.Schema Certify.SpecConnect

/-- Where the requests and the parts' reports are. -/
def bdir : System.FilePath := ".lake/build/certify-tests/budgets"

/-- The `lean` fields of a 2.6 request with one budget, `module`'s. -/
def leanWith (module : String) (hb depth : Nat) (rhb : Nat) (rdepth : String) : String :=
  s!"\"budgets\": \{\"{module}\": \{\"heartbeats\": {hb}, \"max_rec_depth\": {depth}}}, " ++
    s!"\"heartbeats\": {rhb}, \"max_rec_depth\": {rdepth}"

#eval show IO Unit from do
  IO.FS.createDirAll bdir
  let me := "Certify.Tests.Budgets"
  for (file, lean) in [("raise", leanWith me 300000 700 200 "400"), ("lower", leanWith me 150 300 200000 "null"),
      ("fallback", leanWith "Certify.Tests.Other" 300000 700 200 "400"), ("small", leanWith me 1 512 200000 "null"),
      ("shallow", leanWith me 200000 64 200000 "null")] do
    IO.FS.writeFile (bdir / s!"{file}.json") (← Certify.Tests.Schema26.requestText "2.6" lean)

set_option certify.reportDir ".lake/build/certify-tests/budgets"

/-- Proves `True` when the proof runs within `hb` (thousand) heartbeats and recursion depth `rd`. -/
elab "budget_within " hb:num rd:num : tactic => do
  let c ← readThe Core.Context
  unless c.maxHeartbeats ≤ hb.getNat * 1000 && c.maxRecDepth ≤ rd.getNat do
    throwError "the proof runs with maxHeartbeats {c.maxHeartbeats / 1000} and maxRecDepth {c.maxRecDepth}"
  Tactic.evalTactic (← `(tactic| trivial))

/-- `#certify budget_probe "<request>"`: logs the part's limits, and those of a proof asking for
4000000 thousand heartbeats within it. -/
syntax (name := certifyBudgetProbe) "certify_budget_probe " str : command

elab_rules : command
  | `(certify_budget_probe $r) => runPart "budget_probe" r.getString do
    let c ← read
    let b := c.budget
    let core ← (liftCoreM (readThe Core.Context) : CommandElabM _)
    let opt := maxHeartbeats.get (← getOptions)
    logInfo m!"{b.source}: maxHeartbeats {opt} (core {core.maxHeartbeats / 1000}), maxRecDepth {core.maxRecDepth}"
    let stem := (System.FilePath.mk r.getString).fileStem.getD "probe"
    let tac ← `(tactic| budget_within $(Syntax.mkNumLit (toString b.heartbeats)) $(Syntax.mkNumLit (toString core.maxRecDepth)))
    let (ok, s) ← liftM (m := CommandElabM) <|
      (proveThm "probe" "budget" (`Certify.Tests.Budgets.lowered ++ Name.mkSimple stem) (← `(True)) tac 4000000).run { log := false }
    unless ok do throwError "the proof asking for 4000000: {s.failures.map (·.reason)}"
    let under ← liftM (m := CommandElabM) (Certify.Stages.budgetUnder 4000000)
    let loop ← liftM (m := CommandElabM) (Certify.Loop.heartbeatBudget 4000000)
    let cfg := configOfRequest (← getEnv) c.req `Certify.Tests.budgetsBundle b.heartbeats
    logInfo m!"asking for 4000000: proved within {b.heartbeats}, budgetUnder {under}, heartbeatBudget {loop}, spec connection {cfg.heartbeats}"

macro_rules | `(#certify budget_probe $r) => `(certify_budget_probe $r)

/--
info: module: maxHeartbeats 300000 (core 300000), maxRecDepth 700
---
info: asking for 4000000: proved within 300000, budgetUnder 300000, heartbeatBudget 300000, spec connection 300000
-/
#guard_msgs in #certify budget_probe ".lake/build/certify-tests/budgets/raise.json"

/--
info: module: maxHeartbeats 150 (core 150), maxRecDepth 300
---
info: asking for 4000000: proved within 150, budgetUnder 150, heartbeatBudget 150, spec connection 150
-/
#guard_msgs in #certify budget_probe ".lake/build/certify-tests/budgets/lower.json"

/--
info: request: maxHeartbeats 200 (core 200), maxRecDepth 400
---
info: asking for 4000000: proved within 200, budgetUnder 200, heartbeatBudget 200, spec connection 200
-/
#guard_msgs in #certify budget_probe ".lake/build/certify-tests/budgets/fallback.json"

/-! ## A budget too small for the part -/

/-- Allocates a million terms, checking the heartbeat limit as it goes; an error naming the limit it
ran within if it ends. -/
elab "budget_heavy" : tactic => do
  let mut xs : Array Expr := #[]
  for i in [0:1000000] do
    xs := xs.push (mkNatLit i)
    if i % 64 == 0 then Core.checkMaxHeartbeats "budget_heavy"
  throwError "budget_heavy allocated {xs.size} terms within maxHeartbeats {(← readThe Core.Context).maxHeartbeats}"

/-- Nests `n` levels of recursion depth. -/
partial def nest : Nat → MetaM Unit
  | 0 => pure ()
  | n + 1 => withIncRecDepth (nest n)

/-- Nests 1000 levels; an error naming the depth it ran within if it ends. -/
elab "budget_deep" : tactic => do
  nest 1000
  throwError "budget_deep nested 1000 levels within maxRecDepth {(← readThe Core.Context).maxRecDepth}"

/-- `#certify budget_work "<request>" heavy` / `deep`: declares a theorem whose proof is `budget_heavy`
or `budget_deep`. -/
syntax (name := certifyBudgetWork) "certify_budget_work " str (&" heavy" <|> &" deep") : command

elab_rules : command
  | `(certify_budget_work $r $k) => runPart "budget_work" r.getString do
    let stem := (System.FilePath.mk r.getString).fileStem.getD "work"
    let id := mkIdent (Name.mkSimple s!"work_{stem}")
    let heavy := (k.raw.getAtomVal.splitOn "heavy").length > 1
    let cmd ← if heavy then `(theorem $id : True := by budget_heavy) else `(theorem $id : True := by budget_deep)
    liftM (m := CommandElabM) <| elabDeclCommand cmd

/-- A theorem of the part's report, as this test reads it. -/
structure Row where
  name : String
  status : String
  «class» : Option String
  why : Option String
  deriving FromJson

/-- The report's theorems. -/
structure Rows where
  theorems : Array Row
  deriving FromJson

/-- The failed rows of this module's report: each one's class, and whether its reason names `limit`. -/
def failedRows (limit : String) : IO (List (String × Bool)) := do
  let p := bdir / "Certify.Tests.Budgets.report.json"
  let r : Rows ← IO.ofExcept (Json.parse (← IO.FS.readFile p) >>= openEnvelope "lean_report" >>= fromJson?)
  IO.FS.removeFile p
  return (r.theorems.filter (·.status != "checked")).toList.map fun t =>
    (t.«class».getD "none", ((t.why.getD "").splitOn limit).length > 1)

#guard_msgs (drop error) in certify_budget_work ".lake/build/certify-tests/budgets/small.json" heavy

/-- info: [("timeout", true)] -/
#guard_msgs in #eval failedRows "maximum number of heartbeats (1) has been reached"

#guard_msgs (drop error) in certify_budget_work ".lake/build/certify-tests/budgets/shallow.json" deep

/-- info: [("recursion_depth", true)] -/
#guard_msgs in #eval failedRows "maximum recursion depth"

/-! ## The report names the budget

Each part's report has a `budget` probe: the heartbeats and recursion depth it ran within (the depth
in force when the budget leaves it, Lean's 512 here), and `source`, `module` for its module's entry,
`request` for the request's own values, as for a 2.6 request with no budgets and for a 2.5 request. -/

/-- The `budget` probe of a report, as this test reads it. -/
structure BudgetProbes where
  budget : BudgetProbe
  deriving FromJson

/-- A report's probes. -/
structure ProbeReport where
  probes : BudgetProbes
  deriving FromJson

/-- The `budget` probe of this module's report, as its JSON, and the report removed. -/
def budgetProbe : IO String := do
  let p := bdir / "Certify.Tests.Budgets.report.json"
  let r : ProbeReport ← IO.ofExcept (Json.parse (← IO.FS.readFile p) >>= openEnvelope "lean_report" >>= fromJson?)
  IO.FS.removeFile p
  return (toJson r.probes.budget).compress

/-- `#certify budget_quiet "<request>"`: a part that does nothing but run. -/
syntax (name := certifyBudgetQuiet) "certify_budget_quiet " str : command

elab_rules : command
  | `(certify_budget_quiet $r) => runPart "budget_quiet" r.getString (pure ())

#eval show IO Unit from do
  IO.FS.writeFile (bdir / "plain.json")
    (← Certify.Tests.Schema26.requestText "2.6" "\"budgets\": {}, \"heartbeats\": 200, \"max_rec_depth\": null")
  IO.FS.writeFile (bdir / "v25.json")
    (← Certify.Tests.Schema26.requestText "2.5" "\"heartbeats\": 200, \"max_rec_depth\": null")

/--
info: raise: {"heartbeats":300000,"max_rec_depth":700,"source":"module"}
lower: {"heartbeats":150,"max_rec_depth":300,"source":"module"}
fallback: {"heartbeats":200,"max_rec_depth":400,"source":"request"}
small: {"heartbeats":1,"max_rec_depth":512,"source":"module"}
plain: {"heartbeats":200,"max_rec_depth":512,"source":"request"}
v25: {"heartbeats":200,"max_rec_depth":512,"source":"request"}
-/
#guard_msgs in #eval show CommandElabM Unit from do
  let mut lines := #[]
  for f in ["raise", "lower", "fallback", "small", "plain", "v25"] do
    let path := Syntax.mkStrLit (bdir / s!"{f}.json").toString
    elabCommand (← `(certify_budget_quiet $path))
    lines := lines.push s!"{f}: {← (budgetProbe : IO String)}"
  logInfo ("
".intercalate lines.toList)

end Certify.Tests.Budgets
