import Lean
import Certify.Loop.Record

/-!
# `lake exe certify rec-cuts`

`certify rec-cuts MODULE... -- STAGE0 A B INPUT.json` imports the stage modules with
`Certify.Rec.Cuts.Report`, evaluates `Certify.Rec.Cuts.cliReport` in the interpreter on the first
lowered MIR stage `STAGE0` and the stages `A` and `B` (full constant names) and prints its record:
the recursive function, its call sites, each EVM IR side's entry, return blocks and frames, and the
measure, as one JSON line (exit 0), or the refusal record `{"ok":false,"step":"rec_cuts","reason":...}`
or a usage error (exit 2). The executable imports only Lean.
-/

namespace Certify.Rec.Cuts.Cli

open Lean

/-- The arguments, as `certify help` lists them. -/
def usage : String := "MODULE... -- STAGE0 A B INPUT.json: the recursive cut-point inference, or its refusal"

def usageError (msg : String) : IO UInt32 := do
  IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]))
  return 2

unsafe def runImpl (args : List String) : IO UInt32 := do
  let (mods, rest) := args.span (· != "--")
  let [s0, a, b, inputPath] := rest.drop 1
    | usageError "rec-cuts MODULE... -- STAGE0 A B INPUT.json"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules ((mods.toArray.map fun m => ({ module := m.toName } : Import)).push
    { module := `Certify.Rec.Cuts.Report }) {} (loadExts := true)
  let inputText ← IO.FS.readFile inputPath
  let f ← IO.ofExcept <| env.evalConst (Environment → String → String → String → String → String → Json) {}
    `Certify.Rec.Cuts.cliReportUnsafe
  let j := f env s0 a b inputPath inputText
  IO.println j.compress
  return if Certify.Loop.recordOk j then 0 else 2

/-- `lake exe certify rec-cuts …`: it evaluates the stage constants in the interpreter. -/
@[implemented_by runImpl] opaque run (args : List String) : IO UInt32

end Certify.Rec.Cuts.Cli
