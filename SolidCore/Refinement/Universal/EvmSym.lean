import SolarTV.EVMIR.Program
import SolidCore.Refinement.Generic.Mir

/-!
# Scheduled EVM IR, run symbolically

`evmSymTree q sel n fuel env` runs the EVM IR program `q` (`SolarTV.EVM.Program.Program`, the
scheduled program after solar's EVM IR passes) on a symbolic call of selector `sel` with `n`
argument words, no value and any storage, and gives the call's outcome as a `Tree`, the object
`Generic.symTree` computes from lowered MIR. `evmSymTreeValue q sel n fuel env` runs it the same
way on a call with a value other than 0 (`SV.paid`).

The run mirrors `EVM.Program.exec` and `block` instruction by instruction, with the same
symbolic values, states and facts as `Generic.symRun` (`SV`, `SState`, `Facts`), and reuses its
operations wherever their semantics are the same: `symPure` for word operations (EVM IR's operand
order is the stack's, top first, as `symPure`'s), `symEffect` for effects and for the memory
instructions `load` and `store` (`mload`, `mstore`). The symbolic stack is a list of symbolic
values, top first, so its length is the machine stack's and every stack-limit check of the
semantics (a stack longer than 1024 words) is decided as the semantics decides it: an exceptional
halt, the tree `invalidT`.

* stack operations: `push`, `pop`, `dup`, `swap`, `calldatasize` (the word `4 + 32 * n`) and the
  word operations of `pureArity` that `symPure` folds, with a low-bits mask in the MIR's
  spelling (`wNorm`);
* memory: `load` and `store` at constant offsets, as `mload` and `mstore`;
* effects: every effect `symEffect` takes (`callvalue`, `calldatasize`, `calldataload`, `sload`,
  `sstore`, `mload`, `mstore`, `caller` and `keccak256` under the environment flags, `log0`..`log4`
  at constant ranges), an effect with fewer operands than its arity halting exceptionally;
* control: `jump`, `jumpi` (a constant condition takes its side, `SV.paid` its nonzero side, any
  word the path's facts decide (`condLit`) its side, any
  other word becomes a `Tree.ite` on the word (`condNorm` spells a range check `shr(k, a)` as
  `gt(a, 2 ^ k - 1)`, which is zero exactly when it is) whose sides run with it as one more fact,
  `Facts.add`),
  `pushLabel` (its block number as a constant), `jumpDyn` and `jumpiDyn` to a constant label,
  `jumpTable` on a constant index, running off a block into the next one, and the program's end;
* halts: `stop`, `ret` and `revert` at constant offsets and sizes, `invalid`.

Anything else (another operation or effect, a symbolic label, index or memory offset, a stack
underflow, running out of fuel, which a loop does) makes the run `none`: the check that uses it
fails closed. `EvmSymRun.evmSymTree_sound` and `evmSymTreeValue_sound` prove that the program's
run shows the tree's result. Each block costs one unit of fuel, as in `EVM.Program.run`.
-/

namespace SolidCore.Refinement.Universal
open SolarTV SolarTV.Machine SolarTV.EVM.Program SolidCore.Refinement.Generic EvmRules

/-- An exceptional halt: no success, no output, no writes and no logs. -/
def invalidT : Tree := .halt false [] [] []

/-- The number of operands of a word operation the run folds with `symPure`; 0 for the rest. -/
def pureArity : EVM.Op → Nat
  | .iszero | .not | .clz => 1
  | .eq | .sub | .add | .mul | .and | .or | .xor | .div | .sdiv | .mod | .smod | .exp
  | .signextend | .lt | .gt | .slt | .sgt | .byte | .shl | .shr | .sar => 2
  | .addmod | .mulmod => 3
  | _ => 0

/-- A word in the spelling solar's MIR uses: EVM IR's mask of the low `256 - k` bits
`shr(k, shl(k, x))`, for `0 < k < 256`, is `and(x, 2 ^ (256 - k) - 1)`. -/
def wNorm : WExpr → WExpr
  | .bin .shr (.lit k) (.bin .shl (.lit k') x) =>
    if k % wordSize = k' % wordSize ∧ 0 < k % wordSize ∧ k % wordSize < 256 then
      .bin .and x (.lit (2 ^ (256 - k % wordSize) - 1))
    else .bin .shr (.lit k) (.bin .shl (.lit k') x)
  | e => e

/-- A symbolic value with its word in `wNorm`'s spelling. -/
def svNorm : SV → SV
  | .w e => .w (wNorm e)
  | v => v

/-- Stack scheduling can avoid a swap by exchanging signed comparisons.
Put the operands back in the order used by the word-level checker. -/
def stackPure (sel : Nat) : EVM.Op → List SV → Option SV
  | .sgt, [a, b] => symPure sel .slt [b, a]
  | op, xs => symPure sel op xs

/-- A word operation on the top `pureArity op` values of the stack. -/
def evmSymPure (sel : Nat) (op : EVM.Op) (ss : List SV) : Option (List SV) :=
  if 0 < pureArity op ∧ pureArity op ≤ ss.length then
    (stackPure sel op (ss.take (pureArity op))).map (svNorm · :: ss.drop (pureArity op))
  else none

/-- A stack operation on the symbolic stack, before the stack-limit check of its result. -/
def evmSymStack (sel n : Nat) (op : EVM.Op) (ss : List SV) : Option (List SV) :=
  if 0 < pureArity op then evmSymPure sel op ss
  else match op, ss with
    | .push v, ss => some (.w (.lit v.toNat) :: ss)
    | .pop, _ :: rest => some rest
    | .dup i, ss => ss[i.val]?.map (· :: ss)
    | .swap i, a :: rest => rest[i.val]?.map fun v => v :: rest.set i.val a
    | .calldatasize, ss => some (.w (.lit (4 + 32 * n)) :: ss)
    | _, _ => none

/-- An instruction of `EVM.Memory.Op` on the symbolic stack and state. -/
def evmSymOp (ev : EnvFlags) (cv : SV) (sel n : Nat) :
    EVM.Memory.Op → List SV → SState → Option (List SV × SState)
  | .stack op, ss, st => (evmSymStack sel n op ss).map (·, st)
  | .load, a :: rest, st =>
    match symEffect ev cv n .mload [a] st with
    | some (some v, st') => some (v :: rest, st')
    | _ => none
  | .store, a :: b :: rest, st =>
    match symEffect ev cv n .mstore [a, b] st with
    | some (none, st') => some (rest, st')
    | _ => none
  | _, _, _ => none

/-- The stack after an effect: its result, if any, on the operands' rest. -/
def pushRes : Option SV → List SV → List SV
  | some v, ss => v :: ss
  | none, ss => ss

/-- The value of a branch word on a path, when the path's facts decide it: the word simplified on
the facts (`WExpr.simp`) is a constant, or the difference or `xor` of a word with itself. -/
def condLit (K : Facts) (e : WExpr) : Option Nat :=
  match e.simp K with
  | .lit v => some v
  | .bin .sub a b => if a = b then some 0 else none
  | .bin .xor a b => if a = b then some 0 else none
  | _ => none

/-- Whether a word is the constant 0. -/
def isZeroLit : WExpr → Bool
  | .lit z => z % wordSize == 0
  | _ => false

/-- A branch word with the same zero-ness, in the spelling the MIR side uses: the operands of an
`or` (the dispatcher and checked arithmetic join several checks in one branch) each respelled, an
operand 0 dropped (the call value 0), and other tests in their common spelling. -/
def condNorm : WExpr → WExpr
  | .bin .or a b =>
    if isZeroLit (condNorm a) then condNorm b
    else if isZeroLit (condNorm b) then condNorm a
    else .bin .or (condNorm a) (condNorm b)
  | e => condMask e

/-- The rest of a block from its instructions, as `EVM.Program.exec`: `k` runs the block a
transfer reaches, with one unit of fuel less. -/
def evmSymExec (ev : EnvFlags) (cv : SV) (sel n : Nat)
    (k : Nat → List SV → SState → Facts → Option Tree) (b : Nat) :
    List Instr → List SV → SState → Facts → Option Tree
  | [], ss, st, K => k (b + 1) ss st K
  | .op op :: rest, ss, st, K =>
    if ss.length > 1024 then some invalidT
    else match evmSymOp ev cv sel n op ss st with
      | some (ss', st') =>
        if ss'.length > 1024 then some invalidT else evmSymExec ev cv sel n k b rest ss' st' K
      | none => none
  | .effect eff arity :: rest, ss, st, K =>
    if ss.length < arity then some invalidT
    else match symEffect ev cv n eff (ss.take arity) st with
      | some (res, st') =>
        if (pushRes res (ss.drop arity)).length > 1024 then some invalidT
        else evmSymExec ev cv sel n k b rest (pushRes res (ss.drop arity)) st' K
      | none => none
  | .jump t :: _, ss, st, K =>
    if ss.length + 1 > 1024 then some invalidT else k t ss st K
  | .jumpi t :: rest, ss, st, K =>
    if ss.length + 1 > 1024 then some invalidT
    else match ss with
      | .w e :: ss =>
        match condLit K e with
        | some v =>
          if v % wordSize = 0 then evmSymExec ev cv sel n k b rest ss st K else k t ss st K
        | none =>
          match k t ss st (K.add (condNorm (e.simp K)) true),
            evmSymExec ev cv sel n k b rest ss st (K.add (condNorm (e.simp K)) false) with
          | some yes, some no => some (.ite (condNorm (e.simp K)) yes no)
          | _, _ => none
      | .paid :: ss => k t ss st K
      | _ => none
  | .pushLabel t :: rest, ss, st, K =>
    if ss.length + 1 > 1024 then some invalidT
    else evmSymExec ev cv sel n k b rest (.w (.lit t) :: ss) st K
  | .jumpDyn :: _, ss, st, K =>
    match ss with
    | .w (.lit t) :: ss => k (t % wordSize) ss st K
    | _ => none
  | .jumpiDyn :: rest, ss, st, K =>
    match ss with
    | .w (.lit t) :: .w e :: ss =>
      match condLit K e with
      | some v =>
        if v % wordSize = 0 then evmSymExec ev cv sel n k b rest ss st K
        else k (t % wordSize) ss st K
      | none =>
        match k (t % wordSize) ss st (K.add (condNorm (e.simp K)) true),
          evmSymExec ev cv sel n k b rest ss st (K.add (condNorm (e.simp K)) false) with
        | some yes, some no => some (.ite (condNorm (e.simp K)) yes no)
        | _, _ => none
    | .w (.lit t) :: .paid :: ss => k (t % wordSize) ss st K
    | _ => none
  | .jumpTable targets :: _, ss, st, K =>
    match ss with
    | .w (.lit i) :: ss =>
      match targets[i % wordSize]? with
      | some t => k t ss st K
      | none => some invalidT
    | _ => none
  | .stop :: _, _, st, _ => some (.halt true [] st.writes st.logs)
  | .ret :: _, ss, st, _ =>
    match ss with
    | .w (.lit o) :: .w (.lit s) :: _ =>
      some (.halt true (outBytes st.mem (o % wordSize) (s % wordSize)) st.writes st.logs)
    | _ => none
  | .revert :: _, ss, st, _ =>
    match ss with
    | .w (.lit o) :: .w (.lit s) :: _ =>
      some (.halt false (outBytes st.mem (o % wordSize) (s % wordSize)) [] [])
    | _ => none
  | .invalid :: _, _, _, _ => some invalidT

/-- The symbolic run, one block per unit of fuel, as `EVM.Program.run`: past the last block the
program stops, and a block number past that halts exceptionally. -/
def evmSymRun (ev : EnvFlags) (cv : SV) (q : Program) (sel n : Nat) :
    Nat → Nat → List SV → SState → Facts → Option Tree
  | 0, _, _, _, _ => none
  | fuel + 1, b, ss, st, K =>
    match q.blocks[b]? with
    | none =>
      some (if b = q.blocks.length then .halt true [] st.writes st.logs else invalidT)
    | some instrs => evmSymExec ev cv sel n (evmSymRun ev cv q sel n fuel) b instrs ss st K

/-- The tree of a call of selector `sel` on `n` argument words, from block 0 with an empty
stack. -/
def evmSymTree (q : Program) (sel n fuel : Nat) (env : EnvFlags := .off) : Option Tree :=
  evmSymRun env (.w (.lit 0)) q sel n fuel 0 [] SState.initial []

/-- The tree of a call of selector `sel` on `n` argument words with a value other than 0. -/
def evmSymTreeValue (q : Program) (sel n fuel : Nat) (env : EnvFlags := .off) : Option Tree :=
  evmSymRun env .paid q sel n fuel 0 [] SState.initial []

end SolidCore.Refinement.Universal
