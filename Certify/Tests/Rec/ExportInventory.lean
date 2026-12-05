import Certify.Rec.FinalCli

/-! `rec-final export-problem` on directories made under the build directory, for RecSum's pinned
export (`Verify/Phase3/RecSum/gen/RecSum`): it exits 0 only when both directories hold exactly the
program's stage files with the pinned texts (a copy of the pinned export), and 2 for two empty
directories, two directories holding only a `Manifest.lean` (the reviewer's reproduction), two
copies missing one stage module, and a copy named as another export. -/

namespace Certify.Tests.Rec.ExportInventory

open Certify.Rec.Final

def pinnedDir : System.FilePath := "Verify/Phase3/RecSum/gen/RecSum"

/-- The exit codes of `export-problem` on: two empty directories, two Manifest-only directories,
two copies without `Evm6.lean`, two whole copies, and two whole copies under an unknown export. -/
def exits : IO (List UInt32) := do
  let d : System.FilePath := ".lake/build/certify-tests/rec-export-inventory"
  if ← d.pathExists then IO.FS.removeDirAll d
  let files ← leanFiles pinnedDir
  let mk (s : String) (keep : String → Bool) : IO System.FilePath := do
    IO.FS.createDirAll (d / s)
    for (n, t) in files do
      if keep n then IO.FS.writeFile (d / s / n) t
    return d / s
  let ea ← mk "ea" fun _ => false
  let eb ← mk "eb" fun _ => false
  let ma ← mk "ma" (· == "Manifest.lean")
  let mb ← mk "mb" (· == "Manifest.lean")
  let pa ← mk "pa" (· != "Evm6.lean")
  let pb ← mk "pb" (· != "Evm6.lean")
  let wa ← mk "wa" fun _ => true
  let wb ← mk "wb" fun _ => true
  let dir := pinnedDir.toString
  let run (a b : System.FilePath) (e : String) := runCli ["export-problem", a.toString, b.toString, e]
  return [← run ea eb dir, ← run ma mb dir, ← run pa pb dir, ← run wa wb dir, ← run wa wb "Other/gen/X"]

#eval show IO Unit from do
  let got ← exits
  unless got == [2, 2, 2, 0, 2] do
    throw (IO.userError s!"export-problem exits {got}: expected [2, 2, 2, 0, 2] (empty, manifest only, a stage missing, whole, unknown export)")

end Certify.Tests.Rec.ExportInventory
