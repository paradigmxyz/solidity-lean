import Lean
import Certify.Loop.Record

/-!
# `lake exe certify unroll`

`unroll MODULE SRC CONTRACT` imports MODULE with `Certify.Loop.UnrollCmd`, evaluates
`Certify.Loop.Unroll.cliLine` in the interpreter on the source unit constant SRC and prints the route
record (exit 0), or `{"ok":false,"step":"loop_unroll",…}` (exit 2) when SRC is not a source unit of
MODULE. The executable imports only Lean.
-/

namespace Certify.Loop.UnrollCli

open Lean

/-- The arguments, as `certify help` lists them. -/
def usageArgs : String := "MODULE SRC CONTRACT"

unsafe def runUnsafe : List String → IO UInt32
  | [modName, src, contract] => do
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := modName.toName }, { module := `Certify.Loop.UnrollCmd }] {}
      (loadExts := true)
    let f ← IO.ofExcept <| env.evalConst (Environment → String → String → String) {}
      `Certify.Loop.Unroll.cliLine
    let out := f env src contract
    IO.println out
    match Json.parse out with
    | .ok j => return (if Certify.Loop.recordOk j then 0 else 2)
    | .error _ => return 2
  | _ => do
    IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"),
      ("message", "usage: certify unroll MODULE SRC CONTRACT")]))
    return 2

/-- `lake exe certify unroll MODULE SRC CONTRACT`. -/
@[implemented_by runUnsafe]
opaque run (args : List String) : IO UInt32

end Certify.Loop.UnrollCli
