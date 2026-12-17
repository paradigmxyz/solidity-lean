import Certify.Tests.Loop.ResourcesSearch

/-! The block-fact search stops at its path bounds. Horn's final EVM IR with its loop body (bb8)
replaced by a block that jumps to itself: the iteration paths from the header never reach a halt
or the header again, so each shape refuses at B, before another descent, rather than running until
the stack or the heartbeats run out. -/

namespace Certify.Tests.LoopSearchBound

open SolarTV Certify.Loop.Search Certify.Tests.LoopSearch

/-- Horn's program, bb8 a self-cycle away from the header. -/
def hornSelfCycle : EVM.Program.Program :=
  { blocks := hornEvm5.blocks.set 1 [.jump 1] }

/-- Whether the search refused, every shape at the iteration bound. -/
def refusedAtB : Except String Result → Bool
  | .ok _ => false
  | .error e =>
    e.startsWith "no loop shape closes: " &&
      ((e.drop 22).toString.splitOn "; ").all (·.endsWith ": an iteration takes more than B blocks")

#guard refusedAtB (run hornSelfCycle 2 2 2 1 0xfd0011a5)
#guard refusedAtB (run hornSelfCycle 2 5 2 1 0xfd0011a5)

-- The unchanged program still closes.
#guard summary (run hornEvm5 2 2 2 1 0xfd0011a5) == "dec(k=1, j=None) arg 0 [b2_0, b1_1, b2_2, b0_3]"

end Certify.Tests.LoopSearchBound
