import Certify.Rec.FinalCli

/-! The export comparison binds a run's stage files only to a pinned export that is exactly the
program's inventory: two empty directories, a pinned directory without its `Manifest.lean`, a
`Manifest.lean` alone (the reviewer's `Review` case), an inventory without a stage module or with
a file twice, and directories missing one of the inventory's stage modules are refused rather
than equal. Equal exports of the whole inventory pass and different contents refuse, as before. -/

namespace Certify.Tests.Rec.ExportEmpty

open Certify.Rec.Final

def m : String := "def arguments : List String :=\n  [\"-O\", \"a.sol\"]\n"
def inv : List String := ["Manifest.lean", "Evm1.lean"]

#guard exportProblem "E" inv [] [] == some "the pinned export E has no stage files"
#guard exportProblem "E" inv [("Evm1.lean", "x")] [("Evm1.lean", "x")] ==
  some "the pinned export E has no Manifest.lean"
-- The reviewer's reproduction: a Manifest.lean alone, against the inventory with a stage module.
#guard exportProblem "Review" inv [("Manifest.lean", "-- no stage")] [("Manifest.lean", "-- no stage")] ==
  some "the pinned export Review is not the program's stage modules: pinned ['Manifest.lean'], expected ['Evm1.lean', 'Manifest.lean']"
-- An inventory of a Manifest.lean alone, or naming a file twice, binds nothing.
#guard exportProblem "Review" ["Manifest.lean"] [("Manifest.lean", "-- no stage")] [("Manifest.lean", "-- no stage")] ==
  some "the program's inventory of Review is not a Manifest.lean and distinct stage modules: ['Manifest.lean']"
#guard (exportProblem "E" ["Manifest.lean", "Evm1.lean", "Evm1.lean"] [("Manifest.lean", m), ("Evm1.lean", "x")]
  [("Manifest.lean", m), ("Evm1.lean", "x")]).isSome
-- Equal exports of only part of the inventory, and a run missing a stage module.
#guard (exportProblem "E" (inv ++ ["Evm2.lean"]) [("Manifest.lean", m), ("Evm1.lean", "x")]
  [("Manifest.lean", m), ("Evm1.lean", "x")]).isSome
#guard exportProblem "E" inv [("Manifest.lean", m)] [("Manifest.lean", m), ("Evm1.lean", "x")] ==
  some "stage files differ: run ['Manifest.lean'], pinned ['Evm1.lean', 'Manifest.lean']"
#guard exportProblem "E" inv [("Manifest.lean", m), ("Evm1.lean", "x")] [("Evm1.lean", "x"), ("Manifest.lean", m)] == none
#guard (exportProblem "E" inv [("Manifest.lean", m), ("Evm1.lean", "x")] [("Manifest.lean", m), ("Evm1.lean", "y")]).isSome

end Certify.Tests.Rec.ExportEmpty
