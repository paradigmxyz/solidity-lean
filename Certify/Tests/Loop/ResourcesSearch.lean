import Certify.Loop.ResourcesSearch

/-!
# The block-fact search on two exported programs

The final EVM IR of solar's Horn and Bump test contracts (verify/horn, testdata/loop_equiv/Bump), as
the stage exporter wrote them, and what the search finds on each: the loop's shape, its limit and
the block facts in the order the resource module states them; and, on wrong loop numbers, the
reasons the generator it replaces gives, word for word (recorded from it on the same inputs).
-/

namespace Certify.Tests.LoopSearch

open SolarTV Certify.Loop.Search

def hornEvm5 : EVM.Program.Program :=
  { blocks := [
    -- bb0
    [.op (.stack (.push 36)),
     .op (.stack .calldatasize),
     .op (.stack .lt),
     .effect .callvalue 0,
     .op (.stack .or),
     .jumpi 3,
     .op (.stack (.push 0)),
     .effect .calldataload 1,
     .op (.stack (.push 224)),
     .op (.stack .shr),
     .op (.stack (.dup 0)),
     .op (.stack (.push 0x18a4b471)),
     .op (.stack .eq),
     .jumpi 4,
     .op (.stack (.dup 0)),
     .op (.stack (.push 0xfd0011a5)),
     .op (.stack .sub),
     .jumpi 3,
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack (.push 0)),
     .jump 2],
    -- bb8
    [.op (.stack (.push 1)),
     .op (.stack (.swap 0)),
     .op (.stack (.swap 1)),
     .op (.stack .sub),
     .op (.stack (.swap 0)),
     .op (.stack (.push 1)),
     .op (.stack .add),
     .jump 2],
    -- bb6
    [.op (.stack (.dup 1)),
     .jumpi 1,
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op (.stack (.push 0)),
     .ret],
    -- bb4
    [.op (.stack (.push 0)),
     .op (.stack (.push 0)),
     .revert],
    -- bb9
    [.op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack (.push 0)),
     .jump 6],
    -- bb12
    [.op (.stack (.push 1)),
     .op (.stack (.swap 0)),
     .op (.stack (.swap 1)),
     .op (.stack .sub),
     .op (.stack (.swap 0)),
     .op (.stack (.push 1)),
     .op (.stack .add),
     .jump 6],
    -- bb10
    [.op (.stack (.dup 1)),
     .jumpi 5,
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op (.stack (.push 0)),
     .ret]] }

def bumpEvm7 : EVM.Program.Program :=
  { blocks := [
    -- bb0
    [.effect .callvalue 0,
     .jumpi 1,
     .op (.stack (.push 0)),
     .effect .calldataload 1,
     .op (.stack (.push 224)),
     .op (.stack .shr),
     .op (.stack (.dup 0)),
     .op (.stack (.push 0xb20eb4c4)),
     .op (.stack .sub),
     .jumpi 1,
     .op (.stack (.push 36)),
     .op (.stack .calldatasize),
     .op (.stack .lt),
     .jumpi 1,
     .op (.stack (.push 0)),
     .effect .sload 1,
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack (.push 0)),
     .op (.stack .sub),
     .op (.stack (.push 0)),
     .jump 4],
    -- bb3
    [.op (.stack (.push 0)),
     .op (.stack (.push 0)),
     .revert],
    -- bb12
    [.op (.stack (.push 17)),
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 0x4e487b71)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 36)),
     .op (.stack (.push 28)),
     .revert],
    -- bb10
    [.op (.stack .pop),
     .op (.stack (.swap 0)),
     .op (.stack (.push 1)),
     .op (.stack .add),
     .op (.stack (.dup 0)),
     .op (.stack .iszero),
     .jumpi 2,
     .op (.stack (.swap 0)),
     .op (.stack (.push 1)),
     .op (.stack .add),
     .op (.stack (.push 1)),
     .jump 4],
    -- bb6
    [.op (.stack (.dup 1)),
     .jumpi 3,
     .op (.stack .iszero),
     .jumpi 5,
     .op (.stack .pop),
     .op (.stack (.push 0)),
     .effect .sstore 2,
     .jump 5],
    -- bb9
    [.stop]] }

def run (p : EVM.Program.Program) (h b x e sel : Nat) : Except String Result :=
  search (Certify.Stages.tags p) { header := h, B := b, X := x, E := e } sel 1 (fun _ => pure ())

def summary : Except String Result → String
  | .ok r => s!"{r.shape.text} {r.limit.kind} {r.limit.val} {r.facts.toList.map (·.name)}"
  | .error e => e

#guard summary (run hornEvm5 2 2 2 1 0xfd0011a5) == "dec(k=1, j=None) arg 0 [b2_0, b1_1, b2_2, b0_3]"
#guard summary (run hornEvm5 6 2 2 2 0x18a4b471) == "dec(k=1, j=None) arg 0 [b6_0, b5_1, b6_2, b0_3, b4_4]"
#guard summary (run bumpEvm7 4 2 3 1 0xb20eb4c4) == "down(k=1, j=None) arg 0 [b4_0, b3_1, b2_2, b3_3, b4_4, b5_5, b4_6, b5_7, b0_8]"
#guard summary (run hornEvm5 2 1 2 1 0xfd0011a5) == "no loop shape closes: down(k=1, j=None): an iteration takes more than B blocks; dec(k=1, j=None): an iteration takes more than B blocks; rotated(k=0, j=None): an iteration takes more than B blocks; rotated(k=1, j=None): an iteration takes more than B blocks; rotated(k=2, j=None): an iteration takes more than B blocks"
#guard summary (run hornEvm5 2 2 2 0 0xfd0011a5) == "no loop shape closes: down(k=1, j=None): an iteration returns to the header without stepping the counter by one; dec(k=1, j=None): an entry path takes more than E blocks; rotated(k=0, j=None): a rotated loop reaches its header without testing its counter word nonzero; rotated(k=1, j=None): an iteration returns to the header without stepping the counter by one; rotated(k=2, j=None): an iteration returns to the header without stepping the counter by one"
#guard summary (run hornEvm5 1 2 2 1 0xfd0011a5) == "no loop shape closes: rotated(k=0, j=None): a rotated loop reaches its header without testing its counter word nonzero; rotated(k=1, j=None): an iteration returns to the header without stepping the counter by one; rotated(k=2, j=None): an iteration returns to the header without stepping the counter by one"
#guard summary (run bumpEvm7 4 2 1 1 0xb20eb4c4) == "no loop shape closes: down(k=1, j=None): the exit takes more than X = 1 blocks; dec(k=1, j=None): an iteration returns to the header without stepping the counter down by one; rotated(k=0, j=None): an iteration returns to the header without stepping the counter by one; rotated(k=1, j=None): a rotated loop reaches its header without testing its counter word nonzero; rotated(k=2, j=None): the loop's counter word enters the header as (State.initial call).storage 0, not 0 - a call argument, an initial storage word or a literal; rotated(k=3, j=None): an iteration returns to the header without stepping the counter by one"
#guard summary (run bumpEvm7 4 2 3 0 0xb20eb4c4) == "no loop shape closes: down(k=1, j=None): an entry path takes more than E blocks; dec(k=1, j=None): an iteration returns to the header without stepping the counter down by one; rotated(k=0, j=None): an iteration returns to the header without stepping the counter by one; rotated(k=1, j=None): a rotated loop reaches its header without testing its counter word nonzero; rotated(k=2, j=None): an entry path takes more than E blocks; rotated(k=3, j=None): an iteration returns to the header without stepping the counter by one"
#guard summary (run bumpEvm7 4 2 0 1 0xb20eb4c4) == "the exit takes no block"

end Certify.Tests.LoopSearch
