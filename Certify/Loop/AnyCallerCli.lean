import Lean
import Certify.Loop.Record

/-!
# `lake exe certify any-caller-plan`

`any-caller-plan MODULE BUNDLE CONTRACT SOURCE_SHA256 RUNTIME_HEX` imports the run's spec export
(MODULE) with `Certify.Loop.AnyCaller` and evaluates `Certify.Loop.AnyCaller.planReport` there: the
checks `any_caller_route` runs before any declaration, without elaborating one. It prints one JSON
record and exits 0 with the plan, or 2 with a refusal `{"ok":false,"step":…,"reason":…}`. The
executable itself imports only Lean; the export's types are evaluated in the interpreter.
-/

namespace Certify.Loop.AnyCaller.Cli

open Lean

def usage : String := "any-caller-plan MODULE BUNDLE CONTRACT SOURCE_SHA256 RUNTIME_HEX"

/-- The arguments, as `certify help` lists them. -/
def usageArgs : String := "MODULE BUNDLE CONTRACT SOURCE_SHA256 RUNTIME_HEX"

unsafe def runUnsafe (args : List String) : IO UInt32 := do
  match args with
  | [mod, bundle, contract, srcSha, hex] =>
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := mod.toName }, { module := `Certify.Loop.AnyCaller }] {}
      (loadExts := true)
    let f ← IO.ofExcept <| env.evalConst (Environment → String → String → String → String → Json) {}
      `Certify.Loop.AnyCaller.planReport
    let j := f env bundle contract srcSha hex
    IO.println j.compress
    return if Certify.Loop.recordOk j then 0 else 2
  | _ =>
    IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"), ("message", usage)]))
    return 2

@[implemented_by runUnsafe]
opaque run (args : List String) : IO UInt32

end Certify.Loop.AnyCaller.Cli
