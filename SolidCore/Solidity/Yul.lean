/-!
# The Yul fragment of inline assembly: syntax

The syntax of the inline assembly blocks SolidCore runs (`Solidity.Stmt.yul` in the surface
AST, `Source.Stmt.yul` in the core; the core's semantics is `Source.Yul.execList` in
`Interpreter.lean`). Both sides share it: a block is a list of statements over

* Yul variables (`let x := e`, `x := e`), held as words;
* the Solidity names the block reads and writes, by their index in the block's reference list
  (`ext i`, solc's `externalReferences`): a local, a constant, or a state variable's or storage
  pointer's slot (`x.slot`), which the lowering turns into a core expression each;
* the builtins of `Op`: the word operations (signed ones included, and `addmod`/`mulmod`), `sload`/`sstore` on the contract's storage,
  `mload`/`mstore`/`keccak256` on the 64 bytes of scratch memory (`0x00` to `0x3f`) the block
  wrote itself, `calldataload` and `caller`;
* `if`, `switch`, `for` with `break` and `continue`, and nested blocks.

Anything else (Yul functions, `leave`, other builtins, memory outside the scratch space or not
written by the block, Solidity references of other types) is refused before it reaches this
syntax, by the frontend and `TypeCheck.checkYul`, with a message naming it.
-/

namespace SolidCore
namespace Solidity
namespace Yul

/-- The Yul builtins of the fragment. -/
inductive Op where
  | add | sub | mul | div | mod | lt | gt | eq | iszero | and | or | xor | not | shl | shr | byte
  | sload | sstore | mload | mstore | keccak256 | calldataload | caller
  | sdiv | smod | slt | sgt | sar | signextend
  | addmod | mulmod
  deriving DecidableEq, Repr, Inhabited

/-- The builtin's Yul name. -/
def Op.name : Op → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod"
  | .lt => "lt" | .gt => "gt" | .eq => "eq" | .iszero => "iszero" | .and => "and"
  | .or => "or" | .xor => "xor" | .not => "not" | .shl => "shl" | .shr => "shr"
  | .byte => "byte" | .sload => "sload" | .sstore => "sstore" | .mload => "mload"
  | .mstore => "mstore" | .keccak256 => "keccak256" | .calldataload => "calldataload"
  | .caller => "caller" | .sdiv => "sdiv" | .smod => "smod" | .slt => "slt" | .sgt => "sgt"
  | .sar => "sar" | .signextend => "signextend" | .addmod => "addmod" | .mulmod => "mulmod"

/-- The number of arguments the builtin takes. -/
def Op.arity : Op → Nat
  | .iszero | .not | .sload | .mload | .calldataload => 1
  | .caller => 0
  | .addmod | .mulmod => 3
  | _ => 2

/-- Whether the builtin returns a word: every one but `sstore` and `mstore`, which return
nothing and are statements. -/
def Op.returnsWord : Op → Bool
  | .sstore | .mstore => false
  | _ => true

/-- A Yul expression of the fragment. -/
inductive Expr where
  /-- A number literal below `2 ^ 256`. -/
  | lit (n : Nat)
  /-- A Yul variable. -/
  | var (x : String)
  /-- The block's `i`-th Solidity reference, as a word. -/
  | ext (i : Nat)
  /-- A call of a builtin. -/
  | call (op : Op) (args : List Expr)
  deriving Repr, Inhabited

/-- What a Yul assignment writes: a Yul variable, or a Solidity local the block references. -/
inductive Target where
  | var (x : String)
  | ext (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A Yul statement of the fragment. -/
inductive Stmt where
  /-- `let x` (zero) or `let x := e`. -/
  | letVar (x : String) (init : Option Expr)
  /-- `t := e`. -/
  | assign (t : Target) (e : Expr)
  /-- A builtin call that returns nothing, as a statement (`sstore`, `mstore`). -/
  | expr (e : Expr)
  /-- A nested block `{ ... }`. -/
  | block (body : List Stmt)
  /-- `if c { body }`: the body runs when `c` is not zero. -/
  | ifStmt (c : Expr) (body : List Stmt)
  /-- `switch c case k { ... } ... default { ... }`. -/
  | switch (c : Expr) (cases : List (Nat × List Stmt)) (dflt : Option (List Stmt))
  /-- `for { init } cond { post } { body }`. -/
  | forLoop (init : List Stmt) (cond : Expr) (post : List Stmt) (body : List Stmt)
  | brk
  | cont
  deriving Repr, Inhabited

/-- The name SolidCore's runtime holds the Yul variable `x` under, in the scope the block
pushes: `yul:x`, which no Solidity or Yul identifier spells (`:` is in neither language's
identifiers), so Yul variables never meet Solidity locals. -/
def varKey (x : String) : String := "yul:" ++ x

end Yul
end Solidity
end SolidCore
