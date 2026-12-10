import SolidCore.Refinement.Generic.SourceStmt

/-!
# `bool` and `address` fields and `bool` returns in the source erasure: kernel checks

The erasure takes a one-byte `bool` field's read, its write of a word at most 1, an `address`
field's write, and an internal call whose `bool` return is a word at most 1 (OpenZeppelin's
Pausable and Ownable). Each accepted case states the erasure's exact result, not only that there is
one: a write is the packed write of its slot (`writeField` at the field's slot, byte offset and
width: slot 0, byte 1, width 1 for the `bool`; slot 1, byte 0, width 20 for the `address`) of
the written word and no other write, and a read is the field's byte at that slot and offset,
normalized to a `bool`, with no write. So a wrong slot, offset or width, a missing write or an
extra one fails it. Refusing controls: a `bool` field written with a word nothing bounds by 1, a
one-byte enum field read or written as a `bool` field is, and an internal call whose `bool`
return is a word nothing bounds by 1.
-/

namespace SolidCore.Refinement.Generic
open SolidCore.Solidity.Source

/-- A `bool` at byte 1 of slot 0. -/
def tBool : StorageField :=
  { name := "b", slot := 0, ty? := some .bool, layout? := some (.scalar .bool),
    packedOffset := 1, packedBytes := 1 }

/-- An `address` at byte 0 of slot 1. -/
def tAddr : StorageField :=
  { name := "a", slot := 1, ty? := some .address, layout? := some (.scalar .address),
    packedOffset := 0, packedBytes := 20 }

/-- A one-byte enum at byte 0 of slot 2. -/
def tEnum : StorageField :=
  { name := "e", slot := 2, ty? := some .uint256, layout? := some (.scalar (.enumStorage 1)),
    packedOffset := 0, packedBytes := 1 }

/-- One word local `x` holding the call's first argument word. -/
def tState : SymState := { scopes := [[("x", .arg 0)]], writes := [], logs := [] }

/-- The facts that bound the first argument word by 1, as a `bool` parameter's check does. -/
def tBoolArg : Facts := [(.bin .gt (.arg 0) (.lit 1), false)]

def tEnv (tbl : FunctionTable) (facts : Facts) : EraseEnv :=
  { fields := [tBool, tAddr, tEnum], events := [], tbl := tbl, facts := facts }

/-- A callee returning the `bool` field's read. -/
def tRead : InternalFunction :=
  { name := "r", params := [], returns := [{ name := "o", ty := .bool }],
    body := .returnValues [.storageRead .header "b" []] }

/-- A callee returning its `uint256` parameter's word as its `bool`. -/
def tPass : InternalFunction :=
  { name := "q", params := [{ name := "p", ty := .uint256 }], returns := [{ name := "o", ty := .bool }],
    body := .returnValues [.var "p"] }

/-- The locals and slot writes of a statement's erasure that ends in one normal leaf. -/
def tNormal : Option Br → Option (Scopes × Writes)
  | some (.leaf (.normal S)) => some (S.scopes, S.writes)
  | _ => none

/-- The returned words and slot writes of a statement's erasure that ends in one return leaf. -/
def tReturned : Option Br → Option (List WExpr × Writes)
  | some (.leaf (.returned S ws _)) => some (ws, S.writes)
  | _ => none

/-- The `bool` field's word: byte 1 of slot 0's initial word, one byte wide, normalized to 0 or 1. -/
def tBoolWord : WExpr := .un .iszero (.bin .eq (readField (.init 0) 1 1) (.lit 0))

/-- Reading the `bool` field returns its byte of slot 0 at offset 1, normalized, and writes nothing. -/
theorem bool_read_erases :
    tReturned (eraseStmt (tEnv [] []) 4 (.returnValues [.storageRead .header "b" []]) tState) =
      some ([tBoolWord], []) := by
  decide +kernel

/-- `b = true` is the one packed write of the word 1 into slot 0 at byte 1, one byte wide. -/
theorem bool_true_erases :
    tNormal (eraseStmt (tEnv [] []) 4 (.assign (.storage "b") (.word 1)) tState) =
      some (tState.scopes, [(.lit 0, writeField (.init 0) (.lit 1) 1 1)]) := by
  decide +kernel

/-- `b = x` for an `x` the facts bound by 1 is the one packed write of argument 0 into slot 0
at byte 1, one byte wide. -/
theorem bool_bounded_erases :
    tNormal (eraseStmt (tEnv [] tBoolArg) 4 (.assign (.storage "b") (.var "x")) tState) =
      some (tState.scopes, [(.lit 0, writeField (.init 0) (.arg 0) 1 1)]) := by
  decide +kernel

/-- `a = x` is the one packed write of argument 0 into slot 1 at byte 0, 20 bytes wide. -/
theorem addr_write_erases :
    tNormal (eraseStmt (tEnv [] []) 4 (.assign (.storage "a") (.var "x")) tState) =
      some (tState.scopes, [(.lit 1, writeField (.init 1) (.arg 0) 0 20)]) := by
  decide +kernel

/-- `x = r()` for `r` returning the `bool` field sets `x` to the field's normalized byte and
writes nothing. -/
theorem bool_call_erases :
    tNormal (eraseStmt (tEnv [tRead] []) 8 (.internalCall ["x"] "r" []) tState) =
      some ([[("x", tBoolWord)]], []) := by
  decide +kernel

/-- `x = q(x)` for an `x` the facts bound by 1 sets `x` to argument 0 and writes nothing. -/
theorem bool_return_bounded_erases :
    tNormal (eraseStmt (tEnv [tPass] tBoolArg) 8 (.internalCall ["x"] "q" [.var "x"]) tState) =
      some ([[("x", .arg 0)]], []) := by
  decide +kernel

/-- Refused: a `bool` field written with a word nothing bounds by 1. -/
theorem bool_unbounded_refused :
    (eraseStmt (tEnv [] []) 4 (.assign (.storage "b") (.var "x")) tState).isNone = true := by
  decide +kernel

/-- Refused: a one-byte enum field written as a `bool` field is. -/
theorem enum_write_refused :
    (eraseStmt (tEnv [] []) 4 (.assign (.storage "e") (.word 1)) tState).isNone = true := by
  decide +kernel

/-- Refused: a one-byte enum field read as a `bool` field is. -/
theorem enum_read_refused :
    (eraseStmt (tEnv [] []) 4 (.returnValues [.storageRead .header "e" []]) tState).isNone = true := by
  decide +kernel

/-- Refused: an internal call whose `bool` return is a word nothing bounds by 1. -/
theorem bool_return_unbounded_refused :
    (eraseStmt (tEnv [tPass] []) 8 (.internalCall ["x"] "q" [.var "x"]) tState).isNone = true := by
  decide +kernel

end SolidCore.Refinement.Generic
