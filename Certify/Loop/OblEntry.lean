import Certify.Loop.While

/-!
# The loop obligation commands' evaluated entry points

`lake exe certify loop-obligations` and `loop-while-probe` (`Certify/Loop/OblCli.lean`) import
this module with the run's stage, cut and source modules at run time and evaluate
`obligationsJson`, `whileJson` or `whileProbeJson` there, in the interpreter, so the executable links
no proof library. Each returns the line the command prints: the plan's record
`{"ok":true,…}`, the refusal `{"ok":false,"step":…,"reason":…}`, or a usage error
`{"ok":false,"error":"usage","message":…}`. The computation is the commands' own plans
(`Certify.Loop.Obl.plan`, `Certify.Loop.While.plan`, `GenWhile.whileData`).
-/

namespace Certify.Loop.OblEntry

open Lean

/-- A usage error record. -/
def usageJson (msg : String) : Json :=
  Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]

/-- The refusal of a plan in no proof modules: its sequents would be proved nowhere. -/
def filesZero : String := "--files takes a positive number of proof modules, not 0"

/-- The module stems the commands declare for `k` chunks of `n` unique sequents. -/
def stems (k n : Nat) : List String :=
  ["Data"] ++ ((Verify.LoopSource.Equiv.Inv.chunks k (List.range n)).zipIdx.map fun (_, j) => s!"V{j}") ++ ["Obl"]

/-- The plan's record. -/
def okJson (route : String) (p : Certify.Loop.Obl.Plan) (files : Nat) (extra : List (String × Json)) : Json :=
  Json.mkObj ([("ok", toJson true), ("format", toJson "loop obligations 1"), ("route", toJson route),
    ("modules", toJson (stems files p.uniq.length)), ("measure", toJson ((reprStr p.μ).replace "\n" " ")),
    ("sequents", toJson p.idx.length)] ++ extra)

/-- The erasure route's record, or the refusal at step `obligations`. -/
def obligationsJson (stage0 : SolarTV.MIR.Lowered.Module) (cut : Verify.LoopSource.Equiv.Cut)
    (c? : Verify.LoopSource.Equiv.GenObl.Checked) (sel nargs fuel files : Nat) : String :=
  if files == 0 then (usageJson filesZero).compress else
  match Certify.Loop.Obl.plan stage0 cut c? sel nargs fuel with
  | .ok p => (okJson "erasure" p files []).compress
  | .error why => (Certify.Loop.refusalJson "obligations" why).compress

/-- The while-inferred route's record over a `loop_candidate` document's text, or the refusal
at step `while`. -/
def whileJson (stage0 : SolarTV.MIR.Lowered.Module) (cut : Verify.LoopSource.Equiv.Cut)
    (c? : Verify.LoopSource.Equiv.GenObl.Checked) (sel nargs fuel files : Nat) (candidate : String) :
    String :=
  if files == 0 then (usageJson filesZero).compress else
  match Certify.Loop.InferJson.candidateOfText candidate with
  | .ok (some (Is, μs), (I, μ)) =>
    match Certify.Loop.While.plan stage0 cut c? sel nargs fuel Is μs I μ with
    | .ok p => (okJson "while-inferred" p.data files [("source_sequents", toJson p.ss0.length)]).compress
    | .error why => (Certify.Loop.refusalJson "while" why).compress
  | .ok (none, _) => (usageJson "the loop_candidate document has no source loop invariant").compress
  | .error e => (usageJson s!"the candidate is not a loop_candidate document: {e}").compress

/-- The probe's data, or why there is none (`GenWhile.whileData`'s reasons). -/
def whileCheck (stage0 : SolarTV.MIR.Lowered.Module) (cut : Verify.LoopSource.Equiv.Cut)
    (c? : Verify.LoopSource.Equiv.GenObl.Checked) (sel nargs fuel : Nat) : Except String Nat := do
  let cfg := Certify.Loop.Obl.cfgOf stage0 cut c? sel nargs fuel
  let (E, _, wd, _, _) ← Verify.LoopSource.Invariant.GenWhile.whileData cfg
  let some _ := cut.check .off stage0 sel nargs
    | throw "cut.check is none: the certificate does not match the MIR"
  return wd.base E

/-- The while probe's record, or the refusal at step `while`. -/
def whileProbeJson (stage0 : SolarTV.MIR.Lowered.Module) (cut : Verify.LoopSource.Equiv.Cut)
    (c? : Verify.LoopSource.Equiv.GenObl.Checked) (sel nargs fuel : Nat) : String :=
  match whileCheck stage0 cut c? sel nargs fuel with
  | .error why => (Certify.Loop.refusalJson "while" why).compress
  | .ok n => (Json.mkObj [("ok", toJson true), ("format", toJson "while probe 1"), ("base", toJson n)]).compress

end Certify.Loop.OblEntry
