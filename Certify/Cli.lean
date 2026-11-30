import Lean.Data.Json

/-! # Command registry of `lake exe certify`

Each command module registers itself here by name. A command takes its arguments and returns the
exit code; it prints its own JSON result. -/

namespace Certify.Cli

open Lean

/-- A command of `lake exe certify`. -/
structure Command where
  name : String
  usage : String
  run : List String → IO UInt32

/-- The commands, in the order `certify help` lists them. -/
def commands : List Command := []

/-- Prints a usage error as JSON and returns 2. -/
def usageError (msg : String) : IO UInt32 := do
  IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]))
  return 2

def run (args : List String) : IO UInt32 := do
  match args with
  | [] | ["help"] =>
    IO.println "usage: certify <command> [args]"
    for c in commands do IO.println s!"  {c.name} {c.usage}"
    return 0
  | name :: rest =>
    match commands.find? (·.name == name) with
    | some c => c.run rest
    | none => usageError s!"unknown command {name}"

end Certify.Cli
