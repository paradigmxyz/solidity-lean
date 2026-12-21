/-!
# A test's command in a lean process of its own

Some tests run a command that imports modules into a fresh `Environment` (`lake exe certify
rec-source bind`, the declaration dumps). Run in the test module's own process, each
such import maps the imported modules' oleans again beside the ones the test module imported, and
the mappings stay until the process exits, so a test of a few calls needs several times one
import's memory. `leanRun` runs the command's `main` with `lean --run` instead, as its file's
header documents it: in a process of its own, with the search path Lake gives the test module and
the same memory cap as a test module's process (`memoryMB`, the cap the Certify library builds
under: `-KleanMemory=6000` in .github/workflows/refinement.yml), so a command that needs more fails
its test rather than escaping the cap.
-/

namespace Certify.Tests.LeanRun

/-- The cap, in MB, of each process `leanRun` starts. -/
def memoryMB : Nat := 6000

/-- `lean -M memoryMB --run FILE ARGS`, with the lean that runs this module, from the package root
(the directory Lake runs the test module in); its exit code and output. -/
def leanRun (file : System.FilePath) (args : List String) : IO IO.Process.Output := do
  IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-M", toString memoryMB, "--run", file.toString] ++ args.toArray }

end Certify.Tests.LeanRun
