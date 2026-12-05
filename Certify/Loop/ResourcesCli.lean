import Lean
import Certify.Loop.Record
import Certify.Schema.Document

/-!
# `certify fixed-fuel-verdict <input>`

The CLI form of `certify_fixed_fuel_verdict`: the input (JSON text, or the path of a file holding it)
is a `loop_fuel` document (keys checked for duplicates, envelope checked) or fixed_fuel's legacy obligation
record. It evaluates `Verify.Gas.FixedFuel.verdictOf` on the numbers and prints
`{"ok":true,"verdict":"bounded","G":G}` (exit 0), or the refusal record
`{"ok":false,"step":"resource","reason":...}` with fixed_fuel.py's reason (exit 2). Input that is not
JSON is an error (exit 1).

The executable imports only Lean: at run time it imports `Certify.Loop.FuelVerdict` and evaluates
`Certify.Loop.Resources.verdictLine` in the interpreter.
-/

namespace Certify.Loop.ResourcesCli

open Lean

/-- The arguments, as `certify help` lists them. -/
def usageArgs : String := "<obligation.json>"

/-- Reads a JSON input: the text itself when it starts with `{`, else the file at that path. -/
def readInput (s : String) : IO String := do
  let t ← if (s.toList.dropWhile Char.isWhitespace).head? == some '{' then pure s else IO.FS.readFile s
  match Certify.Schema.parseDocument t with
  | .ok _ => pure t
  | .error e => throw (IO.userError s!"input is not JSON: {e}")

unsafe def runUnsafe : List String → IO UInt32
  | [path] => do
    let t ← readInput path
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := `Certify.Loop.FuelVerdict }] {} (loadExts := true)
    let f ← IO.ofExcept <| env.evalConst (String → String) {} `Certify.Loop.Resources.verdictLine
    let out := f t
    IO.println out
    match Json.parse out with
    | .ok j => return (if Certify.Loop.recordOk j then 0 else 2)
    | .error _ => return 2
  | _ => do
    IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"),
      ("message", "fixed-fuel-verdict takes one obligation (JSON text or path)")]))
    return 2

/-- `lake exe certify fixed-fuel-verdict INPUT`. -/
@[implemented_by runUnsafe]
opaque run (args : List String) : IO UInt32

end Certify.Loop.ResourcesCli
