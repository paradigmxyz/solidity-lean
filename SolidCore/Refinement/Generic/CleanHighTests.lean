import SolidCore.Refinement.Generic.CleanHighErase

/-!
# Clean lone slots in the source erasure: kernel checks

An `address` field alone in slot 0 (OpenZeppelin's `Ownable._owner`). With the fact that the
slot's initial word is below `2 ^ 160` (`loneFacts [(0, 160)]`), the erasure writes the field's
masked word alone, and its tree agrees with a module that writes the checked argument word to the
whole slot, as solar does. Refusing controls: without the fact, or with a fact on another slot,
the erasure keeps the slot's high bits and the trees differ; with the fact, a module that writes
an unbounded word to the slot still differs; and `Tree.keepsLone` refuses an unbounded word
written to the lone slot and a write to a slot word that is neither literal nor a mapping slot.
-/

namespace SolidCore.Refinement.Generic
open SolidCore.Solidity.Source

/-- An `address` alone in slot 0. -/
def cOwner : StorageField :=
  { name := "o", slot := 0, ty? := some .address, layout? := some (.scalar .address),
    packedOffset := 0, packedBytes := 20 }

/-- Locals `x` and `y`: the call's first and second argument words. -/
def cState : SymState := { scopes := [[("x", .arg 0), ("y", .arg 1)]], writes := [], logs := [] }

/-- The first argument checked as an `address`. -/
def cArgFact : Facts := [(.bin .gt (.arg 0) (.lit (2 ^ 160 - 1)), false)]

def cEnv (facts : Facts) : EraseEnv := { fields := [cOwner], events := [], tbl := [], facts := facts }

/-- The slot writes of a statement's erasure that ends in one normal leaf. -/
def cWrites : Option Br → Option Writes
  | some (.leaf (.normal S)) => some S.writes
  | _ => none

/-- The tree of a call that checks its first argument as an `address`, then writes `ws`. -/
def cTree (ws : Writes) : Tree :=
  .ite (.bin .gt (.arg 0) (.lit (2 ^ 160 - 1))) (.halt false [] [] []) (.halt true [] ws [])

/-- The slot writes of the erasure of `o = x` (or `o = y`) with the lone facts `lone`. -/
def cErase (lone : List (Nat × Nat)) (x : String) : Option Writes :=
  cWrites (eraseStmt (cEnv (loneFacts lone ++ cArgFact)) 4 (.assign (.storage "o") (.var x)) cState)

/-- The source tree of `o = x` (or `o = y`) with the lone facts `lone`. An erasure without one
normal leaf falls back to a revert, so each case below also states `cErase`'s exact writes: a
missing write or a revert fails it. -/
def cSource (lone : List (Nat × Nat)) (x : String) : Tree :=
  match cErase lone x with
  | some ws => cTree ws
  | none => .halt false [] [] []

/-- The masked word of argument `i` written to slot 0 at offset 0, 20 bytes wide. -/
def cMasked (i : Nat) : Writes := [(.lit 0, .bin .and (.arg i) (.lit (fieldMask 20)))]

/-- Argument `i` written into slot 0's initial word at offset 0, 20 bytes wide. -/
def cKept (i : Nat) : Writes := [(.lit 0, writeField (.init 0) (.arg i) 0 20)]

/-- With the fact, the write is the masked word alone. -/
theorem lone_write_masked :
    cWrites (eraseStmt (cEnv (loneFacts [(0, 160)] ++ cArgFact)) 4 (.assign (.storage "o") (.var "x"))
      cState) = some [(.lit 0, .bin .and (.arg 0) (.lit (fieldMask 20)))] := by
  decide +kernel

/-- Without the fact, the write keeps the slot's high bits, as before. -/
theorem lone_write_kept_without_fact :
    cWrites (eraseStmt (cEnv cArgFact) 4 (.assign (.storage "o") (.var "x")) cState) =
      some [(.lit 0, writeField (.init 0) (.arg 0) 0 20)] := by
  decide +kernel

/-- Refused: a fact on another slot leaves slot 0's write as before. -/
theorem lone_write_kept_other_slot :
    cWrites (eraseStmt (cEnv (loneFacts [(1, 160)] ++ cArgFact)) 4 (.assign (.storage "o") (.var "x"))
      cState) = some [(.lit 0, writeField (.init 0) (.arg 0) 0 20)] := by
  decide +kernel

/-- With the fact, the masked source write and the module's write of the checked word to the
whole slot agree. -/
theorem lone_agree_with_fact :
    cErase [(0, 160)] "x" = some (cMasked 0) ∧
      Tree.agree (cSource [(0, 160)] "x") (cTree [(.lit 0, .arg 0)]) = true := by
  decide +kernel

/-- Refused: without the fact the trees differ (the check over any storage refuses). -/
theorem lone_differ_without_fact :
    cErase [] "x" = some (cKept 0) ∧
      Tree.agree (cSource [] "x") (cTree [(.lit 0, .arg 0)]) = false := by
  decide +kernel

/-- Refused: with the fact, a module that writes an unbounded word to the lone slot differs from
the source's masked write. -/
theorem lone_differ_unbounded :
    cErase [(0, 160)] "y" = some (cMasked 1) ∧
      Tree.agree (cSource [(0, 160)] "y") (cTree [(.lit 0, .arg 1)]) = false := by
  decide +kernel

/-- The source tree with the fact keeps the lone slot clean. -/
theorem lone_source_keeps :
    cErase [(0, 160)] "x" = some (cMasked 0) ∧
      (cSource [(0, 160)] "x").keepsLone [(0, 160)] (loneFacts [(0, 160)]) = true := by
  decide +kernel

/-- The source tree without the fact (`writeField` keeping the high bits) keeps it clean too. -/
theorem lone_kept_write_keeps :
    cErase [] "y" = some (cKept 1) ∧
      (cSource [] "y").keepsLone [(0, 160)] (loneFacts [(0, 160)]) = true := by
  decide +kernel

/-- Refused: an unbounded word written to the lone slot. -/
theorem lone_unbounded_not_kept :
    (cTree [(.lit 0, .arg 1)]).keepsLone [(0, 160)] (loneFacts [(0, 160)]) = false := by
  decide +kernel

/-- Refused: a write to a slot word that is neither literal nor a mapping slot. -/
theorem lone_unknown_slot_not_kept :
    (cTree [(.arg 1, .lit 0)]).keepsLone [(0, 160)] (loneFacts [(0, 160)]) = false := by
  decide +kernel

/-- A mapping slot write passes the check; `HashAvoid` is what excludes the lone slot. -/
theorem lone_hash_slot_kept :
    (cTree [(.hash (.arg 1) (.lit 3), .arg 1)]).keepsLone [(0, 160)] (loneFacts [(0, 160)]) = true ∧
      (cTree [(.hash (.arg 1) (.lit 3), .arg 1)]).noHashWrites = false := by
  decide +kernel

/-- With no lone slots the erasures are the old ones. -/
example : eraseFnLone [] = eraseFn := eraseFnLone_nil
example : eraseFnSymLone [] = eraseFnSym := eraseFnSymLone_nil

end SolidCore.Refinement.Generic
