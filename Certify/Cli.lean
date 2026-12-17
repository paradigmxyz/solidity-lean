import Lean.Data.Json
import Certify.Audit
import Certify.Frontend.Check
import Certify.Statement.Tools
import Certify.Negative.Run
import Certify.Modules
import Certify.Loop.CutCli
import Certify.Loop.OblCli
import Certify.Loop.ResourcesCli
import Certify.Loop.AnyCallerCli
import Certify.Loop.UnrollCli
import Certify.Rec.Cuts.Cli
import Certify.Rec.FinalCli
import Certify.Rec.SourceCli
import Certify.Translation.Cli

/-! # Command registry of `lake exe certify`

Each command module registers itself here by name. A command takes its arguments and returns the
exit code; it prints its own JSON result. `certify` runs them with `Runtime.production`; only the
test executable passes another runtime (Certify/Audit/Runtime.lean).

The loop and recursion commands import only Lean (and `Certify.Rec.Final`, `Certify.Rec.Source`,
which import no proof library): each imports the modules it computes with at run time
(`Certify.Loop.Cut`, `Certify.Loop.OblEntry`, `Certify.Loop.FuelVerdict`, `Certify.Loop.AnyCaller`,
`Certify.Loop.UnrollCmd`, `Certify.Rec.Cuts.Report`, with the run's own modules) and evaluates
their entry in the interpreter, so they link no proof library into the executable. Those modules
must be built (`lake build Certify`) before the commands run. -/

namespace Certify.Cli

open Lean

/-- A command of `lake exe certify`. -/
structure Command where
  name : String
  usage : String
  run : List String → IO UInt32

/-- The commands, in the order `certify help` lists them (`replay-account`, which writes a receipt from
shard records without running the kernel, is only the test executable's: tests/certify). SELF is what precedes a command when this
executable runs itself (`replay` runs each shard as `SELF replay-shard ..`): nothing for `certify`. RT is
the runtime they run with. -/
def commands (self : List String := []) (rt : Certify.Audit.Runtime := .production) : List Command := [
  { name := "modules", usage := "REQUEST", run := Certify.Modules.main },
  { name := "replay", usage := Certify.Audit.Replay.replayUsage,
    run := (Certify.Audit.catching "replay" <| Certify.Audit.Replay.runReplay rt self ·) },
  { name := "replay-shard", usage := Certify.Audit.Replay.shardUsage,
    run := (Certify.Audit.catching "replay-shard" <| Certify.Audit.Replay.runWorker rt ·) },
  { name := "check-final", usage := Certify.Audit.CheckFinal.usageText,
    run := (Certify.Audit.catching "check-final" <| Certify.Audit.CheckFinal.run rt ·) },
  { name := "pin-library", usage := "MODULE... [--out FILE]",
    run := (Certify.Audit.catching "pin-library" <| Certify.Audit.LibraryTrust.runPin ·) },
  { name := "axioms", usage := "ROOT MODULE... [--report FILE]",
    run := (Certify.Audit.catching "axioms" <| Certify.Audit.Axioms.run ·) },
  { name := "source",
    usage := "(--ast FILE | --closure DOC) --contract C --namespace NS [--module M] [--omit C.f]... [--ignore-source-name]",
    run := Certify.Frontend.sourceMain },
  { name := "statement-record", usage := "NAME", run := Certify.Statement.recordMain },
  { name := "statement-dump", usage := "MODULE OUT", run := Certify.Statement.dumpMain },
  { name := "statement-binds", usage := "MODULE... -- GEN THEOREM...", run := Certify.Statement.Bind.main },
  { name := "statement-final-neg", usage := "CONFIG STATEMENT_IMPORTS FINAL_IMPORTS CHECKER WORK [OTHER_HEX]",
    run := Certify.Statement.FinalNeg.main },
  { name := "negatives", usage := Certify.Negative.usageText, run := Certify.Negative.main },
  { name := "negative-worker", usage := "JOB OUT (internal: one elaboration of certify negatives)",
    run := Certify.Negative.Worker.main },
  { name := "loop-cut", usage := Certify.Loop.Cli.usageArgs, run := Certify.Loop.Cli.run },
  { name := "loop-obligations", usage := Certify.Loop.OblCli.obligationsUsage,
    run := Certify.Loop.OblCli.obligations },
  { name := "loop-while-probe", usage := Certify.Loop.OblCli.whileProbeUsage,
    run := Certify.Loop.OblCli.whileProbe },
  { name := "fixed-fuel-verdict", usage := Certify.Loop.ResourcesCli.usageArgs,
    run := Certify.Loop.ResourcesCli.run },
  { name := "any-caller-plan", usage := Certify.Loop.AnyCaller.Cli.usageArgs,
    run := Certify.Loop.AnyCaller.Cli.run },
  { name := "unroll", usage := Certify.Loop.UnrollCli.usageArgs, run := Certify.Loop.UnrollCli.run },
  { name := "rec-cuts", usage := Certify.Rec.Cuts.Cli.usage, run := Certify.Rec.Cuts.Cli.run },
  { name := "rec-final", usage := Certify.Rec.Final.usage, run := Certify.Rec.Final.runCli },
  { name := "rec-source", usage := Certify.Rec.Source.usage, run := Certify.Rec.Source.runCli },
  { name := "translation", usage := Certify.Translation.Cli.usage, run := Certify.Translation.Cli.run }]

/-- Prints a usage error as JSON and returns 2. -/
def usageError (msg : String) : IO UInt32 := do
  IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]))
  return 2

/-- Runs a command line. In production (RT is not the test executable's) every command refuses
(exit 1) while a fixture variable (CERTIFY_TEST_CGROUP_ROOT, CERTIFY_TEST_PROC_ROOT) is set, before it
reads or removes anything. -/
def run (args : List String) (self : List String := []) (rt : Certify.Audit.Runtime := .production) :
    IO UInt32 := do
  match args with
  | [] | ["help"] =>
    IO.println "usage: certify <command> [args]"
    for c in commands do IO.println s!"  {c.name} {c.usage}"
    return 0
  | name :: rest =>
    unless rt.test do
      let set ← Certify.Audit.fixtureVarsSet
      unless set.isEmpty do
        return ← Certify.Audit.refuse name
          s!"{", ".intercalate set} is set: fixture cgroup roots are read only by the test executable (certifyTest), and certify refuses every command while one is set"
    match (commands self rt).find? (·.name == name) with
    | some c => c.run rest
    | none => usageError s!"unknown command {name}"

end Certify.Cli
