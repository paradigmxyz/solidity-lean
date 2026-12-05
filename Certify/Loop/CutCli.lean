import Lean
import Certify.Loop.Record
import Certify.Loop.Budget

/-!
# `lake exe certify loop-cut`

`loop-cut STAGE_MODULE STAGE0 HEADS_JSON FUNCTION SELECTOR NARGS [NAMES_JSON] [--heartbeats N]`
imports the export's stage module (and `Certify.Loop.Cut`), evaluates `Certify.Loop.cutJson` on the
named `stage0` constant in the interpreter and prints its JSON: the certificate, or the refusal
with its step and reason. The evaluation runs within `N` thousand heartbeats
(`Certify.Loop.cliHeartbeatsDefault` without `--heartbeats`); running out is the refusal at step
`evaluate`. Exit 0 for a certificate, 1 for a refusal, 2 for a usage or input error. The executable
links no proof library: the computation is the imported module's, run by the interpreter.
-/

namespace Certify.Loop.Cli
open Lean Meta

/-- A decimal or `0x` hexadecimal numeral. -/
def parseNat (s : String) : Option Nat :=
  if s.startsWith "0x" then
    (s.drop 2).foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (n * 16 + (c.toNat - 48))
      else if 'a' ≤ c.toLower ∧ c.toLower ≤ 'f' then some (n * 16 + (c.toLower.toNat - 87))
      else none) (some 0)
  else s.toNat?

/-- The arguments, as `certify help` lists them. -/
def usageArgs : String :=
  "STAGE_MODULE STAGE0 HEADS_JSON FUNCTION SELECTOR NARGS [NAMES_JSON] [--heartbeats N]"

def usage : String := "loop-cut " ++ usageArgs

def usageError (msg : String) : IO UInt32 := do
  IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]))
  return 2

def run (args : List String) : IO UInt32 := do
  let (hb, args) ← match Certify.Loop.cliHeartbeats args with
    | .ok r => pure r
    | .error e => return ← usageError e
  match args with
  | stageMod :: stage0 :: headsPath :: fname :: sel :: nargs :: rest =>
    let some sel := parseNat sel | usageError "bad selector"
    let some nargs := parseNat nargs | usageError "bad argument count"
    let headsText ← IO.FS.readFile headsPath
    let namesText ← match rest with
      | [p] => IO.FS.readFile p
      | _ => pure ""
    initSearchPath (← findSysroot)
    unsafe enableInitializersExecution
    let env ← importModules #[{ module := stageMod.toName }, { module := `Certify.Loop.Cut }] {} (loadExts := true)
    let e := mkAppN (mkConst `Certify.Loop.cutJson)
      #[mkConst stage0.toName, toExpr headsText, toExpr fname, toExpr sel, toExpr nargs, toExpr namesText]
    let ctx ← Certify.Loop.cliContext "<certify loop-cut>" hb
    let eval := Meta.MetaM.run' (unsafe Meta.evalExpr String (mkConst `String) e)
    let out ← match ← (eval.toIO ctx { env }).toBaseIO with
      | .ok (out, _) => pure out
      | .error err =>
        pure (Certify.Loop.StepRefusal.json "evaluate" s!"within --heartbeats {hb}: {err}").compress
    IO.println out
    match Json.parse out with
    | .ok j => return (if Certify.Loop.recordOk j then 0 else 1)
    | .error _ => return 1
  | _ => usageError usage

end Certify.Loop.Cli
