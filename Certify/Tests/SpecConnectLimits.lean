import Certify.SpecConnect.Part

/-!
# Proofs run within the request's resource limits

A test part, `#certify limits_probe`, runs on a request whose `lean` limits are 200 (thousand)
heartbeats and recursion depth 400, and proves `True` through the spec connection's proof helper
(`proveThm`) with a tactic that fails unless it runs within given limits: a budget of 4000000 must
not raise the request's heartbeats, a budget of 100 lowers them, and the recursion depth is the
request's in both. The connection's configuration takes the request's heartbeats as its budget.
-/

open Lean Elab Command Certify Certify.Schema Certify.SpecConnect

/-- Proves `True` when the proof runs within `hb` (thousand) heartbeats and recursion depth `rd`. -/
elab "within_limits " hb:num rd:num : tactic => do
  let c ← readThe Core.Context
  unless c.maxHeartbeats ≤ hb.getNat * 1000 && c.maxRecDepth ≤ rd.getNat do
    throwError "the proof runs with maxHeartbeats {c.maxHeartbeats / 1000} and maxRecDepth {c.maxRecDepth}"
  Tactic.evalTactic (← `(tactic| trivial))

/-- `#certify limits_probe "<request>"`. -/
syntax (name := certifyLimitsProbe) "certify_limits_probe " str : command

elab_rules : command
  | `(certify_limits_probe $r) => runPart "limits_probe" r.getString do
    let req := (← read).req
    let probe (n : Name) (budget hb : Nat) : PartM Unit := do
      let tac ← `(tactic| within_limits $(Syntax.mkNumLit (toString hb)) 400)
      let (ok, s) ← liftM (m := CommandElabM) <|
        (proveThm "probe" "limits" n (← `(True)) tac budget).run { log := false }
      unless ok do throwError "budget {budget}: {s.failures.map (·.reason)}"
    probe `Certify.Tests.limitsHigh 4000000 200
    probe `Certify.Tests.limitsLow 100 100
    let cfg := configOfRequest (← getEnv) req `Certify.Tests.limitsBundle (← read).budget.heartbeats
    unless cfg.heartbeats == req.lean.heartbeats do
      throwError "the proof budget {cfg.heartbeats} is not the request's {req.lean.heartbeats}"

macro_rules | `(#certify limits_probe $r) => `(certify_limits_probe $r)

#eval show IO Unit from do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "Certify/Tests/fixtures/certify_request.json"))
  let body := j.getObjValD "body"
  let body := (((body.setObjVal! "lean" (Json.mkObj [("heartbeats", 200), ("max_rec_depth", 400)])).setObjVal!
    "documents" (Json.arr #[])).setObjVal! "routes" (Json.arr #[]))
  IO.FS.createDirAll ".lake/certify-limits"
  IO.FS.writeFile ".lake/certify-limits/request.json" (j.setObjVal! "body" body).compress

#certify limits_probe ".lake/certify-limits/request.json"
