import Lean.Data.Json
import Certify.Audit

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

/-- The commands, in the order `certify help` lists them. SELF is what precedes a command when this
executable runs itself (`replay` runs each shard as `SELF replay-shard ..`): nothing for `certify`. -/
def commands (self : List String := []) : List Command := [
  { name := "replay", usage := Certify.Audit.Replay.replayUsage,
    run := (Certify.Audit.catching "replay" <| Certify.Audit.Replay.runReplay self ·) },
  { name := "replay-shard", usage := Certify.Audit.Replay.shardUsage,
    run := (Certify.Audit.catching "replay-shard" <| Certify.Audit.Replay.runWorker ·) },
  { name := "replay-account", usage := Certify.Audit.Replay.accountUsage,
    run := (Certify.Audit.catching "replay-account" <| Certify.Audit.Replay.runAccount ·) },
  { name := "check-final", usage := Certify.Audit.CheckFinal.usageText,
    run := (Certify.Audit.catching "check-final" <| Certify.Audit.CheckFinal.run ·) },
  { name := "axioms", usage := "ROOT MODULE... [--report FILE]",
    run := (Certify.Audit.catching "axioms" <| Certify.Audit.Axioms.run ·) }]

/-- Prints a usage error as JSON and returns 2. -/
def usageError (msg : String) : IO UInt32 := do
  IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]))
  return 2

def run (args : List String) (self : List String := []) : IO UInt32 := do
  match args with
  | [] | ["help"] =>
    IO.println "usage: certify <command> [args]"
    for c in commands do IO.println s!"  {c.name} {c.usage}"
    return 0
  | name :: rest =>
    match (commands self).find? (·.name == name) with
    | some c => c.run rest
    | none => usageError s!"unknown command {name}"

end Certify.Cli
