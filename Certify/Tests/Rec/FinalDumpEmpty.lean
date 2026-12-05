import Certify.Loop.Budget
import Certify.Tests.Rec.FinalDump
import Certify.Tests.LeanRun

/-! `Certify/Tests/Rec/FinalDump.lean` fails when it selects nothing: no module, a module the import lacks, a prefix
that selects no declaration. A selection of one declaration is dumped. Each selection
runs the dump as its header documents it, `lean --run Certify/Tests/Rec/FinalDump.lean`, in a process of its own
(`Certify.Tests.LeanRun`): the dump imports the selected modules into an environment of its own, and
three such imports in this module's process would need several times one import's memory. The dump
reads the built module of `Certify.Loop.Budget`, so the test imports it and Lake builds that module
before it runs the test. -/

namespace Certify.Tests.Rec.FinalDumpEmpty

/-- The dump's exit code on the selection `args`, and what it printed on stderr. -/
def dump (args : List String) : IO (UInt32 × String) := do
  let o ← Certify.Tests.LeanRun.leanRun "Certify/Tests/Rec/FinalDump.lean" args
  return (o.exitCode, o.stderr)

/-- The dump's exit codes on the selections that select nothing, and on one that selects one
declaration, with what each printed on stderr. -/
def exits : IO (List (UInt32 × String) × (UInt32 × String)) := do
  let empties ← [["--", "Certify"], ["No.Such.Module", "--"],
    ["Certify.Loop.Budget", "--", "No.Such.Prefix"],
    ["Certify.Loop.Budget", "--", "Certify.Loop.cliHeartbeatsDefault", "No.Such.Prefix"]].mapM dump
  let one ← dump ["Certify.Loop.Budget", "--", "Certify.Loop.cliHeartbeatsDefault"]
  return (empties, one)

#eval show IO Unit from do
  let (empties, one) ← exits
  unless empties.all (·.1 == 2) && one.1 == 0 do
    throw (IO.userError s!"dump exits: {empties.map (·.1)} on empty selections, {one.1} on one declaration; stderr: {empties.map (·.2) ++ [one.2]}")

end Certify.Tests.Rec.FinalDumpEmpty
