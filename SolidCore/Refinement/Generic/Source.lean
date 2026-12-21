import SolidCore.Solidity.Checked
import SolidCore.Refinement.Generic.Tree
import SolidCore.Refinement.Generic.Packed

/-!
# Expressions of the fragment: erasure and simulation

`eraseExpr` erases a SolidCore expression of the fragment (word literals, locals, unsigned
cleanups `uintCleanup b` and truncating casts `uintCast b` for `0 < b ≤ 256`, the latter to
`and v (2 ^ b - 1)`, checked `+`, `-`, `*`, the bitwise `&`, `|`, `^`, conditional expressions with short-circuit checks,
the comparisons `<`,
`>`, `==`, division `/` by a literal other than zero (which never reverts), reads of unsigned storage fields, alone in their slot or packed with others, and reads of
mapping entries, by index or, as a public getter reads them, by `.load` through the storage
path of their one or two keys) to
its overflow conditions and its word, over a symbolic state of locals and storage writes
(`SymState`). Each overflow condition is a word whose being nonzero makes
SolidCore revert with `Panic(0x11)`: solar's check of a checked `uint256` operation
(`overflow`), or a narrow cleanup's range check `gt v (2 ^ b - 1)`. A field of `bytes` bytes
at byte offset `off` of its slot reads as `readField` (a shift and a mask) and is written by
`writeField` (the slot's other bits kept by `clearMask`, the value masked and shifted in).
`eval_erase` proves that SolidCore's interpreter evaluates the expression to `exprResult`:
the panic when a condition holds, else the word, whenever the runtime holds the symbolic state
(`ExprRel`).
-/

namespace SolidCore.Refinement.Generic
open SolidCore.Solidity.Source

/-- A storage field the fragment reads and writes: an unsigned scalar (`uint256` in SolidCore's
core) of `packedBytes` bytes at byte offset `packedOffset` of its slot, not transient. -/
def fieldOk (f : StorageField) : Bool :=
  (match f.layout? with | some (.scalar .uint256) => true | _ => false) && !f.transient &&
    decide (0 < f.packedBytes) && decide (f.packedOffset + f.packedBytes ≤ 32) &&
    decide (f.slot < wordSize)

/-- A mapping the fragment reads and writes: from `address` or `uint256` keys to `uint256`
words, not transient. -/
def mapOk (f : StorageField) : Bool :=
  (match f.layout? with
    | some (.mapping .address (.scalar .uint256)) => true
    | some (.mapping .uint256 (.scalar .uint256)) => true
    | _ => false) && !f.transient && decide (f.slot < wordSize)

/-- The slot of the mapping `x`, when the fragment reads and writes it. -/
def mapOf? (fields : List StorageField) (x : String) : Option Nat :=
  match fields.find? (fun f => f.name == x) with
  | some f => if mapOk f then some f.slot else none
  | none => none

/-- A mapping from `address` or `uint256` keys to `bool` values, not transient. -/
def boolMapOk (f : StorageField) : Bool :=
  (match f.layout? with
    | some (.mapping .address (.scalar .bool)) => true
    | some (.mapping .uint256 (.scalar .bool)) => true
    | _ => false) && !f.transient && decide (f.slot < wordSize)

/-- The slot of the mapping to `bool` `x`, when the fragment reads and writes it. -/
def boolMapOf? (fields : List StorageField) (x : String) : Option Nat :=
  match fields.find? (fun f => f.name == x) with
  | some f => if boolMapOk f then some f.slot else none
  | none => none

/-- A mapping from `address` keys to mappings from `address` keys to `uint256` words, as
an ERC-20 allowance table, not transient. -/
def map2Ok (f : StorageField) : Bool :=
  (match f.layout? with
    | some (.mapping .address (.mapping .address (.scalar .uint256))) => true
    | _ => false) && !f.transient && decide (f.slot < wordSize)

/-- The slot of the nested mapping `x`, when the fragment reads and writes it. -/
def map2Of? (fields : List StorageField) (x : String) : Option Nat :=
  match fields.find? (fun f => f.name == x) with
  | some f => if map2Ok f then some f.slot else none
  | none => none

/-- Whether a layout is a whole-word `uint256` struct field. -/
private def isWordFieldB : StorageLayout → Bool
  | .packedScalar 0 32 false .uint256 => true
  | _ => false

/-- A fixed-size array or struct of whole-word `uint256` fields the fragment reads and writes at
constant indices: its elements one word a slot from its own slot, not transient, every element's
slot below `2 ^ 256`. -/
def arrOk (f : StorageField) : Bool :=
  (match f.layout? with
    | some (.fixedArray n (.scalar .uint256)) => decide (f.slot + n ≤ wordSize)
    | some (.struct fs) => fs.all isWordFieldB && decide (f.slot + fs.length ≤ wordSize)
    | _ => false) && !f.transient

/-- The length of a fixed-size array or struct layout. -/
def arrLen : Option StorageLayout → Nat
  | some (.fixedArray n _) => n
  | some (.struct fs) => fs.length
  | _ => 0

/-- The slot and length of the fixed-size array of words `x`, when the fragment reads and writes
it. -/
def arrOf? (fields : List StorageField) (x : String) : Option (Nat × Nat) :=
  match fields.find? (fun f => f.name == x) with
  | some f => if arrOk f then some (f.slot, arrLen f.layout?) else none
  | none => none

/-- A dynamic array of `uint256` words the fragment reads the length of and pops, not transient. -/
def dynOk (f : StorageField) : Bool :=
  (match f.layout? with | some (.dynamicArray (.scalar .uint256)) => true | _ => false) &&
    !f.transient && decide (f.slot < wordSize)

/-- The slot of the dynamic array of words `x`, when the fragment reads and pops it. -/
def dynOf? (fields : List StorageField) (x : String) : Option Nat :=
  match fields.find? (fun f => f.name == x) with
  | some f => if dynOk f then some f.slot else none
  | none => none

/-- The number a word expression names when it is a literal. -/
def litOf? : WExpr → Option Nat
  | .lit j => some j
  | _ => none

/-- An `address` field the fragment reads: 20 bytes at byte offset `packedOffset` of its
slot, not transient. -/
def addrFieldOk (f : StorageField) : Bool :=
  (match f.layout? with | some (.scalar .address) => true | _ => false) && !f.transient &&
    decide (f.packedBytes = 20) && decide (f.packedOffset + 20 ≤ 32) && decide (f.slot < wordSize)

/-- The slot and byte offset of the `address` field `x`, when the fragment reads it. -/
def addrFieldOf? (fields : List StorageField) (x : String) : Option (Nat × Nat) :=
  match fields.find? (fun f => f.name == x) with
  | some f => if addrFieldOk f then some (f.slot, f.packedOffset) else none
  | none => none

/-- A `bool` field the fragment reads and writes: one byte at byte offset `packedOffset` of its
slot, not transient. -/
def boolFieldOk (f : StorageField) : Bool :=
  (match f.layout? with | some (.scalar .bool) => true | _ => false) && !f.transient &&
    decide (f.packedBytes = 1) && decide (f.packedOffset + 1 ≤ 32) && decide (f.slot < wordSize)

/-- The slot and byte offset of the `bool` field `x`, when the fragment reads and writes it. -/
def boolFieldOf? (fields : List StorageField) (x : String) : Option (Nat × Nat) :=
  match fields.find? (fun f => f.name == x) with
  | some f => if boolFieldOk f then some (f.slot, f.packedOffset) else none
  | none => none

/-- The `bool` SolidCore reads from a field's byte `b`: whether it is not zero, spelled as
solar's `ne b 0`. -/
def boolOfByte (b : WExpr) : WExpr := .un .iszero (.bin .eq b (.lit 0))

/-- The `bool` SolidCore reads from a storage word: whether its low byte is not zero, spelled
as solar's `ne (and w 255) 0`. -/
def boolOfWord (w : WExpr) : WExpr := .un .iszero (.bin .eq (.bin .and w (.lit 255)) (.lit 0))

/-- The slot, byte offset and size of the storage field `x`, when the fragment reads and
writes it. -/
def fieldOf? (fields : List StorageField) (x : String) : Option (Nat × Nat × Nat) :=
  match fields.find? (fun f => f.name == x) with
  | some f => if fieldOk f then some (f.slot, f.packedOffset, f.packedBytes) else none
  | none => none

/-- The slot, byte offset and size of the storage field `x` the fragment writes a word to: an
unsigned field it reads and writes (`fieldOf?`), or an `address` field (`addrFieldOf?`), whose
20 bytes SolidCore stores the word's low 160 bits in, as `writeField` does. -/
def storeFieldOf? (fields : List StorageField) (x : String) : Option (Nat × Nat × Nat) :=
  match fieldOf? fields x with
  | some r => some r
  | none => (addrFieldOf? fields x).map fun (k, off) => (k, off, 20)

/-- The mask of a field of `bytes` bytes. -/
def fieldMask (bytes : Nat) : Nat := 2 ^ (bytes * 8) - 1

/-- The field at byte offset `off` of `bytes` bytes of the slot word `w`: the word itself
when the field fills its slot, else `and (shr (off * 8) w) mask` (no shift at offset 0). -/
def readField (w : WExpr) (off bytes : Nat) : WExpr :=
  if off = 0 ∧ bytes = 32 then w
  else if off = 0 then .bin .and w (.lit (fieldMask bytes))
  else .bin .and (.bin .shr (.lit (off * 8)) w) (.lit (fieldMask bytes))

/-- The slot word `old` with the field at byte offset `off` of `bytes` bytes set to `v`:
`v` itself when the field fills its slot, else
`or (and old (clearMask (off * 8) (bytes * 8))) (shl (off * 8) (and v mask))`. -/
def writeField (old v : WExpr) (off bytes : Nat) : WExpr :=
  if off = 0 ∧ bytes = 32 then v
  else
    let val := WExpr.bin .and v (.lit (fieldMask bytes))
    .bin .or (.bin .and old (.lit (clearMask (off * 8) (bytes * 8))))
      (if off = 0 then val else .bin .shl (.lit (off * 8)) val)

/-- What SolidCore reads from the field in the slot word `w`. -/
def fieldValue (w off bytes : Nat) : Nat :=
  if off = 0 ∧ bytes = 32 then w else w / 2 ^ (off * 8) % 2 ^ (bytes * 8)

/-- What SolidCore leaves in the slot word `cur` when it writes `v` to the field. -/
def fieldWrite (cur v off bytes : Nat) : Nat :=
  if off = 0 ∧ bytes = 32 then v
  else (cur &&& clearMask (off * 8) (bytes * 8)) ||| ((v % 2 ^ (bytes * 8)) <<< (off * 8))

/-- A local the fragment knows: its name and its word. -/
abbrev Locals := List (String × WExpr)

def Locals.get? : Locals → String → Option WExpr
  | [], _ => none
  | (y, e) :: rest, x => if y = x then some e else Locals.get? rest x

/-- The locals of a function body by scope, the innermost first and the function's frame last,
as SolidCore's `LocalEnv` holds them. -/
abbrev Scopes := List Locals

/-- The word of the local `x`, from the innermost scope that has it. -/
def Scopes.get? : Scopes → String → Option WExpr
  | [], _ => none
  | L :: rest, x =>
    match L.get? x with
    | some e => some e
    | none => Scopes.get? rest x

/-- A whole-word `uint256` field of a struct in storage, as SolidCore lays it out. -/
def wordField : StorageLayout := .packedScalar 0 32 false .uint256

/-- The layout of a struct of `n` whole-word `uint256` fields in storage. -/
def ptrLayout (n : Nat) : StorageLayout := .struct (List.replicate n wordField)

/-- How SolidCore holds a local's word: as a word (`uint256`, `address`, `bool`, an enum), as a
signed word (`int256`), as a `bytes32`, as a storage pointer to the whole state variable
`target` (`T storage p = a`), whose word the fragment keeps at 0 and never reads, or as a storage
pointer to a struct of `n` whole-word fields at the slot its word names (`S storage p = m[k]`), or
as a `bytesN` below 32 bytes (`bytesN n`), whose word is the raw left-aligned argument word and
whose value is its top `n` bytes. -/
inductive Tag where
  | word
  | int
  | bytes32
  | sref (target : String)
  | sptr (n : Nat)
  | mref
  | tup1
  | bytesN (n : Nat)
  deriving DecidableEq, Repr

/-- SolidCore's value of a local of tag `t` whose word is `v`. A struct pointer whose word is 0
still points to the uninitialized storage return target: the erasure binds struct pointers only to
literal slots other than 0, so a pointer declared again in an inner scope before the call that
returns it keeps the tag of the outer pointer of its name. -/
def Tag.val : Tag → Nat → Value
  | .word, v => .word v
  | .int, v => .int v
  | .bytes32, v => .fixedBytes 32 v
  | .sref t, _ => .storageRef t
  | .sptr n, v =>
    if v = 0 then .storageRef uninitializedStorageReturnTarget else .storageSlotRef v (ptrLayout n)
  | .mref, v => .memoryRef v
  | .tup1, v => .tuple [.abiLazy (.uint 256) (.word v)]
  | .bytesN n, v => .fixedBytes n (v / 2 ^ (8 * (32 - n)))

/-- Whether a word expression is a literal other than 0 below `2 ^ 256`, at every valuation. -/
def nzLit : WExpr → Bool
  | .lit m => decide (m % wordSize ≠ 0)
  | _ => false

theorem nzLit_eval {e : WExpr} (h : nzLit e = true) (ρ : Val) : e.eval ρ ≠ 0 := by
  cases e <;> simp_all [nzLit, WExpr.eval]

theorem Tag.val_sptr {ρ : Val} {n : Nat} {e : WExpr} (h : nzLit e = true) :
    (Tag.sptr n).val (e.eval ρ) = .storageSlotRef (e.eval ρ) (ptrLayout n) := by
  simp [Tag.val, nzLit_eval h ρ]

theorem Tag.val_uninit (n : Nat) :
    (Tag.sptr n).val 0 = .storageRef uninitializedStorageReturnTarget := by
  simp [Tag.val]

/-- The tags of a call's locals that SolidCore holds as other than words, by name. -/
abbrev Tags := List (String × Tag)

/-- The tag of the local `x`: `word` unless the tags name it. -/
def Tags.get (T : Tags) (x : String) : Tag := (T.lookup x).getD .word

@[simp] theorem Tags.get_nil (x : String) : Tags.get [] x = .word := rfl

@[simp] theorem Tag.val_word (v : Nat) : Tag.word.val v = .word v := rfl

/-- The symbolic state of a function body: its locals by scope, its storage writes so far and
the logs it emitted, the oldest first. -/
structure SymState where
  scopes : Scopes
  writes : Writes
  logs : List Log
  /-- The word `msg.sender` erases to: `callerWord`, or the symbolic `WExpr.caller`. -/
  caller : WExpr := .lit callerWord
  /-- The call's locals that SolidCore holds as typed values other than words (`int256` and
  `bytes32` parameters), by name: the erasure reads, assigns and declares none of them as a word. -/
  tags : Tags := []
  /-- The memory objects the fragment knows, by id: fixed-size arrays of words. -/
  mem : List (Nat × List WExpr) := []
  /-- The id SolidCore's next memory allocation takes, when the fragment knows it. -/
  next : Option Nat := none
  deriving DecidableEq, Repr

/-- The word of the local `x` when the state holds it as a word: none for a typed local. -/
def SymState.word? (S : SymState) (x : String) : Option WExpr :=
  if S.tags.get x = .word then Scopes.get? S.scopes x else none

/-- The word of the local `x` when the state holds it as a `bytes32`. -/
def SymState.b32? (S : SymState) (x : String) : Option WExpr :=
  if S.tags.get x = .bytes32 then Scopes.get? S.scopes x else none

/-- The word of the local `x` when the state holds it as a signed integer. -/
def SymState.int? (S : SymState) (x : String) : Option WExpr :=
  if S.tags.get x = .int then Scopes.get? S.scopes x else none

/-- The width and the raw left-aligned word of the local `x` when the state holds it as a
`bytesN` below 32 bytes. -/
def SymState.bn? (S : SymState) (x : String) : Option (Nat × WExpr) :=
  match S.tags.get x with
  | .bytesN n => (Scopes.get? S.scopes x).map fun e => (n, e)
  | _ => none

/-- The state variable the local `x` points to, when the state holds it as a storage pointer to a
whole state variable. -/
def SymState.ref? (S : SymState) (x : String) : Option String :=
  match S.tags.get x with
  | .sref t => (Scopes.get? S.scopes x).map fun _ => t
  | _ => none

/-- The memory id the local `x` holds, when the state holds it as a reference to a memory object at
a literal id. -/
def SymState.mref? (S : SymState) (x : String) : Option Nat :=
  if S.tags.get x = .mref then
    match Scopes.get? S.scopes x with
    | some (.lit id) => if id < wordSize then some id else none
    | _ => none
  else none

/-- The number a word literal expression names. -/
def wordLit? : Expr → Option Nat
  | .word j => some j
  | _ => none

theorem listGet?_map {α β : Type} (f : α → β) : ∀ (l : List α) (j : Nat),
    listGet? (l.map f) j = (l[j]?).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => by simp [listGet?, listGet?_map f l j]

/-- SolidCore's memory object of a fixed-size array of the words `ws`. -/
def memArr (ρ : Val) (ws : List WExpr) : Value := .fixedArray (ws.map fun w => .word (w.eval ρ))

/-- The struct size and slot word of the local `x`, when the state holds it as a storage pointer to
a struct at a literal slot other than 0 (not the uninitialized storage return target). -/
def SymState.ptr? (S : SymState) (x : String) : Option (Nat × Nat) :=
  match S.tags.get x with
  | .sptr n =>
    match Scopes.get? S.scopes x with
    | some (.lit m) => if m % wordSize ≠ 0 then some (n, m % wordSize) else none
    | _ => none
  | _ => none

/-- Whether a layout is a whole-word `uint256` field. -/
def isWordField : StorageLayout → Bool
  | .packedScalar 0 32 false .uint256 => true
  | _ => false

theorem isWordField_eq {l : StorageLayout} (h : isWordField l = true) : l = wordField := by
  unfold isWordField at h
  split at h
  · rfl
  · simp at h

/-- The slot offset of field `j` of a struct of `n` whole-word fields, as SolidCore computes it,
when that field is a whole word. -/
def ptrField? (n j : Nat) : Option Nat := if j < n then some j else none

/-- SolidCore's field `j` of a struct of whole-word fields from slot `s` is the whole word at slot
`s + j`: each field fills one slot. -/
theorem fieldFrom_wordFields : ∀ (n j s : Nat), j < n →
    StorageLayouts.fieldOffsetAndLayoutFrom? j { slot := s, offset := 0 } (List.replicate n wordField) =
      some (s + j, wordField)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, s, h => by
    rw [List.replicate_succ, StorageLayouts.fieldOffsetAndLayoutFrom?]
    simp only [StorageLayout.cursorStep, wordField, wordBytes]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
        Nat.add_sub_cancel, Nat.lt_irrefl]
      have := fieldFrom_wordFields n j (s + 1) (by omega)
      simp only [wordField] at this
      rw [this]
      congr 2
      omega

/-- A mapping key type the fragment hashes as the key's word. -/
def keyOk : Ty → Bool
  | .uint256 => true
  | .address => true
  | _ => false

/-- The slot of the mapping `x` from `address` or `uint256` keys to structs of whole-word fields,
and the struct's number of fields, when the fragment binds pointers to its entries. -/
def mapSOf? (fields : List StorageField) (x : String) : Option (Nat × Nat) :=
  match fields.find? (fun f => f.name == x) with
  | some f =>
    match f.layout? with
    | some (.mapping kt (.struct ls)) =>
      if keyOk kt && ls.all isWordField && !f.transient && decide (f.slot < wordSize) then
        some (f.slot, ls.length)
      else none
    | _ => none
  | none => none



/-- SolidCore's slot of a mapping's entry: Keccak-256 of the key's word and the mapping's slot,
as `mappingStorageSlot slot key` computes it. -/
def solHash (key slot : Nat) : Nat := keccakWord (storageWordBytes key ++ storageWordBytes slot)

theorem mappingStorageSlot_eq (slot key : Nat) : mappingStorageSlot slot key = solHash key slot := rfl

/-- The slot hash of two words: the literal `solHash` of two literal words (solar's first MIR
already holds a mapping's slot at a constant key as a constant), else `WExpr.hash`. A first word
that is `callerWord` stays a hash: it is `msg.sender`, which the MIR's symbolic run hashes from
memory as `WExpr.hash` of the same literal. -/
def mkHash : WExpr → WExpr → WExpr
  | .lit x, .lit y =>
    if x = callerWord then .hash (.lit x) (.lit y) else .lit (solHash (x % wordSize) (y % wordSize))
  | a, b => .hash a b

theorem mkHash_eval {ρ : Val} (h : ρ.hash = solHash) (a b : WExpr) :
    (mkHash a b).eval ρ = (WExpr.hash a b).eval ρ := by
  unfold mkHash
  split
  · split <;> simp [WExpr.eval, h]
  · rfl

/-- The overflow condition of a checked unsigned operation, as solar lowers it. -/
def overflow : BinOp → WExpr → WExpr → Option WExpr
  | .add, l, r => some (.bin .lt (.bin .add l r) l)
  | .sub, l, r => some (.bin .lt l r)
  | .mul, l, r => some (.un .iszero (.bin .or (.un .iszero r) (.bin .eq (.bin .div (.bin .mul l r) r) l)))
  | _, _, _ => none

/-- The check of a checked division `l / r`: the divisor is zero. -/
def divGuard (r : WExpr) : WExpr := .bin .eq r (.lit 0)

/-- A check's panic code, read from its shape: `0x12` for a division check `eq r 0`
(`divGuard`), `0x11` for every other check (an operation's overflow, a cleanup's range). -/
def codeOf : WExpr → Nat
  | .bin .eq _ (.lit 0) => 0x12
  | _ => 0x11

/-- The panic code of the first check of the list that holds, in the list's order (`0x11` when
none does). -/
def failCode (ρ : Val) : List WExpr → Nat
  | [] => 0x11
  | g :: gs => if g.eval ρ != 0 then codeOf g else failCode ρ gs

@[simp] theorem failCode_nil (ρ : Val) : failCode ρ [] = 0x11 := rfl

@[simp] theorem failCode_single (ρ : Val) (g : WExpr) :
    failCode ρ [g] = if g.eval ρ != 0 then codeOf g else 0x11 := rfl

@[simp] theorem failCode_append (ρ : Val) (a b : List WExpr) :
    failCode ρ (a ++ b) =
      if a.any (fun g => g.eval ρ != 0) then failCode ρ a else failCode ρ b := by
  induction a with
  | nil => simp
  | cons g a ih =>
    simp only [List.cons_append, failCode, List.any_cons, ih]
    by_cases h : (g.eval ρ != 0) = true <;> simp [h]

@[simp] theorem codeOf_lt (a b : WExpr) : codeOf (.bin .lt a b) = 0x11 := rfl
@[simp] theorem codeOf_gt (a b : WExpr) : codeOf (.bin .gt a b) = 0x11 := rfl
@[simp] theorem codeOf_iszero (a : WExpr) : codeOf (.un .iszero a) = 0x11 := rfl
@[simp] theorem codeOf_divGuard (r : WExpr) : codeOf (divGuard r) = 0x12 := rfl
@[simp] theorem codeOf_eq0 (a : WExpr) : codeOf (.bin .eq a (.lit 0)) = 0x12 := rfl

theorem codeOf_overflow {o : BinOp} {l r g : WExpr} (h : overflow o l r = some g) :
    codeOf g = 0x11 := by
  cases o <;> simp [overflow] at h <;> subst h <;> rfl

@[simp] theorem failCode_overflow (ρ : Val) (o : BinOp) (l r : WExpr) :
    failCode ρ (overflow o l r).toList = 0x11 := by
  cases o <;> simp [overflow]

/-- Every check of the list panics with `0x11`. -/
def plain (gs : List WExpr) : Bool := gs.all fun g => codeOf g == 0x11

theorem failCode_plain (ρ : Val) {gs : List WExpr} (h : plain gs = true) :
    failCode ρ gs = 0x11 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [plain, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [failCode]
    split
    · exact h.1
    · exact ih h.2

theorem failCode_of_codes (ρ : Val) {gs : List WExpr} (h : ∀ g ∈ gs, codeOf g = 0x11) :
    failCode ρ gs = 0x11 :=
  failCode_plain ρ (by simpa [plain] using h)

theorem failCode_map_lt {α : Type} (ρ : Val) (xs : List α) (f h : α → WExpr) :
    failCode ρ (xs.map fun j => .bin .lt (f j) (h j)) = 0x11 :=
  failCode_of_codes ρ (fun g hg => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg; rfl)

/-- Two operands' checks in an order that keeps the code of the first check that holds: the
right operand's first, as SolidCore evaluates a binary operation, unless every check panics with
`0x11`, when the order cannot change the code and the left operand's come first. -/
def ordered (gl gr : List WExpr) : List WExpr :=
  if plain gl && plain gr then gl ++ gr else gr ++ gl

@[simp] theorem ordered_nil : ordered [] [] = [] := rfl

@[simp] theorem ordered_any (p : WExpr → Bool) (gl gr : List WExpr) :
    (ordered gl gr).any p = (gr.any p || gl.any p) := by
  unfold ordered; split <;> simp [List.any_append, Bool.or_comm]

@[simp] theorem failCode_ordered (ρ : Val) (gl gr : List WExpr) :
    failCode ρ (ordered gl gr) =
      if gr.any (fun g => g.eval ρ != 0) then failCode ρ gr else failCode ρ gl := by
  unfold ordered
  split
  · rename_i hp
    simp only [Bool.and_eq_true] at hp
    simp only [failCode_append, failCode_plain ρ hp.1, failCode_plain ρ hp.2, ite_self]
  · simp only [failCode_append]

/-- A word that is 0 or 1: a comparison, a negation, an `and` with one such operand, an `or` of two. -/
def boolish : WExpr → Bool
  | .un .iszero _ => true
  | .bin .lt _ _ => true
  | .bin .gt _ _ => true
  | .bin .eq _ _ => true
  | .bin .and a b => boolish a || boolish b
  | .bin .or a b => boolish a && boolish b
  | _ => false

theorem boolish_le (ρ : Val) : ∀ v : WExpr, boolish v = true → v.eval ρ ≤ 1
  | .un .iszero a, _ => by simp only [WExpr.eval, UnOp.eval]; split <;> simp
  | .bin .lt a b, _ => by simp only [WExpr.eval, BinOp.eval]; split <;> simp
  | .bin .gt a b, _ => by simp only [WExpr.eval, BinOp.eval]; split <;> simp
  | .bin .eq a b, _ => by simp only [WExpr.eval, BinOp.eval]; split <;> simp
  | .bin .and a b, h => by
    simp only [boolish, Bool.or_eq_true] at h
    simp only [WExpr.eval, BinOp.eval]
    rcases h with h | h
    · have := boolish_le ρ a h
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans Nat.and_le_left this)
    · have := boolish_le ρ b h
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans Nat.and_le_right this)
  | .bin .or a b, h => by
    simp only [boolish, Bool.and_eq_true] at h
    have ha := boolish_le ρ a h.1
    have hb := boolish_le ρ b h.2
    simp only [WExpr.eval, BinOp.eval]
    generalize a.eval ρ = x at *
    generalize b.eval ρ = y at *
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
      rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> decide
  | .lit _, h | .arg _, h | .init _, h | .sinit _, h | .sel _ _ _, h | .hash _ _, h | .caller, h
  | .un .not _, h | .bin .add _ _, h | .bin .sub _ _, h | .bin .mul _ _, h | .bin .div _ _, h
  | .bin .xor _ _, h | .bin .shl _ _, h | .bin .shr _ _, h | .bin .byte _ _, h => by
    simp [boolish] at h

/-- The fragment's binary operators: SolidCore's operator and the word operation. -/
def binOf : BinaryOp → Option BinOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .lt => some .lt
  | .gt => some .gt
  | .eq => some .eq
  | .bitAnd => some .and
  | .bitOr => some .or
  | .bitXor => some .xor
  | _ => none

/-- The fragment's negated comparisons: `a >= b` is `iszero (lt a b)`, `a <= b` is
`iszero (gt a b)`, `a != b` is `iszero (eq a b)`. -/
def negOf : BinaryOp → Option BinOp
  | .ge => some .lt
  | .le => some .gt
  | .ne => some .eq
  | _ => none

/-- An atom of the fragment: a word literal, a local or `msg.sender`, erased to its word. -/
def eraseAtom (S : SymState) : Expr → Option WExpr
  | .word n => some (.lit n)
  | .var x => S.word? x
  | .caller => some S.caller
  | _ => none

/-- `uint256(keccak256(abi.encode(x, y)))` of two `uint256` atoms: the hash of their two words,
`WExpr.hash`, which SolidCore computes as its slot hash `solHash` (Keccak-256 of the 64 bytes of
the two words) and the module as the oracle's Keccak-256 of the same 64 bytes of memory. -/
def hashPair? (S : SymState) (b : Nat) (e : Expr) : Option WExpr :=
  if b = 256 then
    match e with
    | .keccak256 (.encode .plain none [] [.uint256, .uint256] [x, y]) =>
      match eraseAtom S x, eraseAtom S y with
      | some vx, some vy => some (.hash vx vy)
      | _, _ => none
    | _ => none
  else none

/-- The bytes of the string literals a packed encoding of `bytes` literals concatenates. -/
def packedLits? : List Nat → List Ty → List Expr → Option (List Byte)
  | [], [], [] => some []
  | 0 :: ws, .bytesCalldata :: tys, .byteArray bs :: es =>
    (packedLits? ws tys es).map fun rest => bs.map normByte ++ rest
  | _, _, _ => none

/-- `keccak256` of a string literal, of the packed encoding of string literals, or of a selector
alone (`abi.encodeWithSelector` with no arguments): the constant hash of its bytes, which solar's MIR
folds. -/
def keccakLit? : Expr → Option Nat
  | .keccak256 (.byteArray bs) => some (keccakWord (bs.map normByte))
  | .keccak256 (.encode .packed none ws tys es) => (packedLits? ws tys es).map keccakWord
  | .keccak256 (.encode .withSelector (some (.word sel)) [] [] []) =>
    some (keccakWord ((wordToBytesBE selectorBytes (sel % wordSize)).map normByte))
  | _ => none

/-- The value word of a `bytesN` local: its raw word shifted right by its `32 - n` low bytes. -/
def bnWord (n : Nat) (e : WExpr) : WExpr := .bin .shr (.lit (8 * (32 - n))) e

/-- A fixed-bytes operand of a comparison: a constant hash (`keccakLit?`), a `bytes32` local, or
a `bytesN` local below 32 bytes as its value word (`bnWord`). -/
def b32Atom (S : SymState) (e : Expr) : Option WExpr :=
  match keccakLit? e with
  | some h => some (.lit h)
  | none =>
    match e with
    | .var x =>
      match S.b32? x with
      | some v => some v
      | none => (S.bn? x).map fun p => bnWord p.1 p.2
    | _ => none

/-- A signed-integer operand of the fragment: an `int` local or signed literal, as its word. -/
def intAtom (S : SymState) (e : Expr) : Option WExpr :=
  match e with
  | .intWord w => some (.lit w)
  | .var x => S.int? x
  | _ => none

/-- An operand of a fixed-bytes comparison: a fixed-bytes atom (`true`), or a word literal
(`false`), which SolidCore compares with a fixed-bytes value as its word. -/
def cmpAtom (S : SymState) (e : Expr) : Option (Bool × WExpr) :=
  match b32Atom S e with
  | some v => some (true, v)
  | none =>
    match e with
    | .word c => some (false, .lit c)
    | _ => none

/-- A comparison of two fixed-bytes operands, or of one and a word literal, which SolidCore
compares as their words. Two word literals are left to `eraseExpr`'s word comparisons. -/
def b32Cmp (S : SymState) (op : BinaryOp) (l r : Expr) : Option WExpr := do
  let (tl, vl) ← cmpAtom S l
  let (tr, vr) ← cmpAtom S r
  if !(tl || tr) then none else
  match op with
  | .eq => some (.bin .eq vl vr)
  | .ne => some (.un .iszero (.bin .eq vl vr))
  | .lt => some (.bin .lt vl vr)
  | .gt => some (.bin .gt vl vr)
  | _ => none

namespace Conditional

/-- Enable a check only when this arm is taken. Keep the division
check in its original shape so that it still signals Panic(0x12).
A disabled denominator is one, never zero. -/
def gate (c : WExpr) : WExpr → WExpr
  | .bin .eq x (.lit 0) => divGuard (.sel c x (.lit 1))
  | g => .sel c g (.lit 0)

def checksIf (c : WExpr) (gs : List WExpr) := gs.map (gate c)

def choose (c : WExpr) (left right : List WExpr) :=
  checksIf c left ++ checksIf (.un .iszero c) right

end Conditional

/-- The erasure of an expression of the fragment: the checks that can revert the
expression (with the panic code of the first failed check), and its result word. -/
def eraseExpr (fields : List StorageField) (S : SymState) : Expr → Option (List WExpr × WExpr)
  | .word n => some ([], .lit n)
  | .var x => (S.word? x).map fun e => ([], e)
  | .caller => some ([], S.caller)
  | .castOp .uintCleanup b e => do
    let (gs, v) ← eraseExpr fields S e
    if b = 256 then some (gs, v)
    else if 0 < b ∧ b < 256 then some (gs ++ [.bin .gt v (.lit (2 ^ b - 1))], v)
    else none
  | .castOp .uintCast b e =>
    match hashPair? S b e with
    | some v => some ([], v)
    | none =>
      match eraseExpr fields S e with
      | some (gs, v) =>
        if b = 256 then some (gs, v)
        else if 0 < b ∧ b < 256 then some (gs, .bin .and v (.lit (2 ^ b - 1)))
        else none
      | none =>
        match b32Atom S e with
        | some v =>
          if b = 256 then some ([], v)
          else if 0 < b ∧ b < 256 then some ([], .bin .and v (.lit (2 ^ b - 1)))
          else none
        | none =>
          match intAtom S e with
          | some v =>
            if b = 256 then some ([], v)
            else if 0 < b ∧ b < 256 then some ([], .bin .and v (.lit (2 ^ b - 1)))
            else none
          | none => none
  | .ternary c t e => do
    let (gc, vc) ← eraseExpr fields S c
    let (gt, vt) ← eraseExpr fields S t
    let (ge, ve) ← eraseExpr fields S e
    some (gc ++ Conditional.choose vc gt ge, .sel vc vt ve)
  | .addMod l r m => do
    let (gm, vm) ← eraseExpr fields S m
    let (gr, vr) ← eraseExpr fields S r
    let (gl, vl) ← eraseExpr fields S l
    match vl, vr, vm with
    | .lit a, .lit b, .lit k =>
      if k % wordSize = 0 then some (gm ++ [divGuard (.lit 0)], .lit 0)
      else some (gm ++ gr ++ gl, .lit (((a % wordSize) + (b % wordSize)) % (k % wordSize)))
    | _, _, _ => none
  | .mulMod l r m => do
    let (gm, vm) ← eraseExpr fields S m
    let (gr, vr) ← eraseExpr fields S r
    let (gl, vl) ← eraseExpr fields S l
    match vl, vr, vm with
    | .lit a, .lit b, .lit k =>
      if k % wordSize = 0 then some (gm ++ [divGuard (.lit 0)], .lit 0)
      else some (gm ++ gr ++ gl, .lit (((a % wordSize) * (b % wordSize)) % (k % wordSize)))
    | _, _, _ => none
  | .binary .div l r => do
    let (gl, vl) ← eraseExpr fields S l
    let (gr, vr) ← eraseExpr fields S r
    match gr, vr with
    | [], .lit k => if k % wordSize = 0 then none else some (gl, .bin .div vl (.lit k))
    | _, _ => some (gr ++ gl ++ [divGuard vr], .bin .div vl vr)
  | .binary .mod l r => do
    let (gl, vl) ← eraseExpr fields S l
    let (gr, vr) ← eraseExpr fields S r
    match gr, vr with
    | [], .lit k => if k % wordSize = 0 then none else some (gl, .bin .mod vl (.lit k))
    | _, _ => some (gr ++ gl ++ [divGuard vr], .bin .mod vl vr)
  -- `l && r` and `l || r` as values: SolidCore evaluates `r` only on one side of `l`, where each of
  -- `r`'s checks is zero (it is `g` with `l` the word `iszero g`, or `g` is `l` itself); both words
  -- 0 or 1, so the result is their `and` or `or`
  | .binary .boolAnd l r => do
    let (gl, vl) ← eraseExpr fields S l
    let (gr, vr) ← eraseExpr fields S r
    if boolish vl && boolish vr && gr.all (fun g => vl == .un .iszero g) then some (gl, .bin .and vl vr)
    else some (gl ++ Conditional.choose vl gr [],
      .sel vl (if boolish vr then vr else .un .iszero (.un .iszero vr)) (.lit 0))
  | .binary .boolOr l r => do
    let (gl, vl) ← eraseExpr fields S l
    let (gr, vr) ← eraseExpr fields S r
    if boolish vl && boolish vr && gr.all (fun g => g == vl) then some (gl, .bin .or vl vr)
    else some (gl ++ Conditional.choose vl [] gr,
      .sel vl (.lit 1) (if boolish vr then vr else .un .iszero (.un .iszero vr)))
  -- `x << k` and `x >> k`: SolidCore's `shlWord k x` and `shrWord k x`, the tree's shift first, no
  -- check
  | .binary .shl l r => do
    let (gl, vl) ← eraseExpr fields S l
    let (gr, vr) ← eraseExpr fields S r
    some (ordered gl gr, .bin .shl vr vl)
  | .binary .shr l r => do
    let (gl, vl) ← eraseExpr fields S l
    let (gr, vr) ← eraseExpr fields S r
    some (ordered gl gr, .bin .shr vr vl)
  | .binary op l r =>
    match b32Cmp S op l r with
    | some v => some ([], v)
    | none =>
    match binOf op with
    | some o => do
      let (gl, vl) ← eraseExpr fields S l
      let (gr, vr) ← eraseExpr fields S r
      match overflow o vl vr with
      | some g => some (ordered gl gr ++ [g], .bin o vl vr)
      | none => some (ordered gl gr, .bin o vl vr)
    | none => do
      let o ← negOf op
      let (gl, vl) ← eraseExpr fields S l
      let (gr, vr) ← eraseExpr fields S r
      some (ordered gl gr, .un .iszero (.bin o vl vr))
  | .unary .logicalNot e => do
    let (gs, v) ← eraseExpr fields S e
    some (gs, .un .iszero v)
  | .unary .bitNot e => do
    let (gs, v) ← eraseExpr fields S e
    some (gs, .un .not v)
  | .storageRead .header x [] =>
    match fieldOf? fields x with
    | some (k, off, bytes) => some ([], readField (S.writes.read (.lit k)) off bytes)
    | none =>
      match addrFieldOf? fields x with
      | some (k, off) => some ([], readField (S.writes.read (.lit k)) off 20)
      | none =>
        match boolFieldOf? fields x with
        -- a `bool` field: whether its byte is not zero
        | some (k, off) => some ([], boolOfByte (readField (S.writes.read (.lit k)) off 1))
        -- the length of a dynamic array of words: the word of its slot
        | none => (dynOf? fields x).map fun k => ([], S.writes.read (.lit k))
  | .storageRead .ref x [] =>
    match fieldOf? fields x with
    | some (k, off, bytes) => some ([], readField (S.writes.read (.lit k)) off bytes)
    | none =>
      match addrFieldOf? fields x with
      | some (k, off) => some ([], readField (S.writes.read (.lit k)) off 20)
      | none =>
        match boolFieldOf? fields x with
        | some (k, off) => some ([], boolOfByte (readField (S.writes.read (.lit k)) off 1))
        | none => (dynOf? fields x).map fun k => ([], S.writes.read (.lit k))
  | .storageRead .element x [idx] =>
    match mapOf? fields x with
    | some k => do
      let (gs, v) ← eraseExpr fields S idx
      some (gs, S.writes.read (mkHash v (.lit k)))
    | none =>
      match boolMapOf? fields x with
      | some k => do
        let (gs, v) ← eraseExpr fields S idx
        some (gs, boolOfWord (S.writes.read (mkHash v (.lit k))))
      -- `a[j]` of a fixed-size array of words at a constant index below its length: the word of
      -- the slot `slot + j`, no check
      | none => do
        let (k, n) ← arrOf? fields x
        let (gs, v) ← eraseExpr fields S idx
        let j ← litOf? v
        if gs = [] ∧ j < n then some ([], S.writes.read (.lit (k + j))) else none
  -- `p[j]` of a storage pointer to a fixed-size array of words, at a constant index below its
  -- length: the word of the slot `slot + j`, as `a[j]` reads it
  | .index (.var p) idx =>
    match S.ref? p with
    | some t => do
      let (k, n) ← arrOf? fields t
      let (gs, v) ← eraseExpr fields S idx
      let j ← litOf? v
      if gs = [] ∧ j < n then some ([], S.writes.read (.lit (k + j))) else none
    -- `p.f` of a pointer to a struct of whole-word fields: the word of the field's slot
    | none =>
      match S.ptr? p with
      | some (n, m) => do
        let (gs, v) ← eraseExpr fields S idx
        let j ← litOf? v
        let off ← ptrField? n j
        if gs = [] ∧ j < wordSize then some ([], S.writes.read (.lit ((m + off) % wordSize))) else none
      -- `a[j]` of a memory array of words at a constant index below its length: its word
      | none => do
        let id ← S.mref? p
        let ws ← S.mem.lookup id
        let j ← wordLit? idx
        if j < ws.length ∧ j < wordSize then some ([], ws.getD j (.lit 0)) else none
  -- `a.length` of a memory array of words: its length
  | .length (.var p) => do
    let id ← S.mref? p
    let ws ← S.mem.lookup id
    if ws.length < wordSize then some ([], .lit ws.length) else none
  | .index (.storageRead .element x [i1]) i2 => do
    let k ← map2Of? fields x
    let (g1, v1) ← eraseExpr fields S i1
    let (g2, v2) ← eraseExpr fields S i2
    some (g1 ++ g2, S.writes.read (mkHash v2 (mkHash v1 (.lit k))))
  | .storageRead .load x [idx] =>
    match mapOf? fields x with
    | some k => do
      let (gs, v) ← eraseExpr fields S idx
      some (gs, S.writes.read (mkHash v (.lit k)))
    | none => do
      let k ← boolMapOf? fields x
      let (gs, v) ← eraseExpr fields S idx
      some (gs, boolOfWord (S.writes.read (mkHash v (.lit k))))
  | .storageRead .load x [i1, i2] => do
    let k ← map2Of? fields x
    let (g1, v1) ← eraseExpr fields S i1
    let (g2, v2) ← eraseExpr fields S i2
    some (g1 ++ g2, S.writes.read (mkHash v2 (mkHash v1 (.lit k))))
  | _ => none


/-! ## Words: SolidCore's word operations on words below `2 ^ 256` -/

theorem norm_lt {a : Nat} (h : a < wordSize) : SolidCore.Solidity.Shared.norm a = a := by
  simp only [SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus]
  exact Nat.mod_eq_of_lt h

theorem size_eq : EvmYul.UInt256.size = wordSize := rfl
theorem modulus_eq : SolidCore.Solidity.Shared.wordModulus = wordSize := rfl

theorem toNat_ofNat_u256 (n : Nat) : (EvmYul.UInt256.ofNat n).toNat = n % wordSize :=
  Fin.val_ofNat _ _
theorem toNat_add_u256 (x y : EvmYul.UInt256) : (x.add y).toNat = (x.toNat + y.toNat) % wordSize :=
  Fin.val_add _ _
theorem toNat_sub_u256 (x y : EvmYul.UInt256) :
    (x.sub y).toNat = (wordSize - y.toNat + x.toNat) % wordSize :=
  Fin.val_sub _ _
theorem toNat_mul_u256 (x y : EvmYul.UInt256) : (x.mul y).toNat = (x.toNat * y.toNat) % wordSize :=
  Fin.val_mul _ _

open SolidCore.Solidity.Shared in
theorem addWord_eq (a b : Nat) : addWord a b = (a + b) % wordSize := by
  simp only [addWord, liftEvmBinary, ofEvmWord, toEvmWord, norm, modulus_eq, toNat_add_u256,
    toNat_ofNat_u256, Nat.mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]

open SolidCore.Solidity.Shared in
theorem subWord_eq (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    subWord a b = (a + (wordSize - b)) % wordSize := by
  simp only [subWord, liftEvmBinary, ofEvmWord, toEvmWord, norm, modulus_eq, toNat_sub_u256,
    toNat_ofNat_u256, Nat.mod_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]
  rw [Nat.add_comm]

theorem toNat_div_u256 (x y : EvmYul.UInt256) : (x.div y).toNat = x.toNat / y.toNat := rfl

open SolidCore.Solidity.Shared in
theorem divWord_eq (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) : divWord a b = a / b := by
  simp only [divWord, liftEvmBinary, ofEvmWord, toEvmWord, norm, modulus_eq, toNat_div_u256,
    toNat_ofNat_u256, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)

open SolidCore.Solidity.Shared in
theorem mulWord_eq (a b : Nat) : mulWord a b = (a * b) % wordSize := by
  simp only [mulWord, liftEvmBinary, ofEvmWord, toEvmWord, norm, modulus_eq, toNat_mul_u256,
    toNat_ofNat_u256, Nat.mod_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]

open SolidCore.Solidity.Shared in
theorem ltWord_eq (a b : Nat) : ltWord a b = if a % wordSize < b % wordSize then 1 else 0 := by
  have key : (EvmYul.UInt256.ofNat (norm a) < EvmYul.UInt256.ofNat (norm b)) ↔
      a % wordSize < b % wordSize := by
    show (EvmYul.UInt256.ofNat (norm a)).toNat < (EvmYul.UInt256.ofNat (norm b)).toNat ↔ _
    rw [toNat_ofNat_u256, toNat_ofNat_u256]
    simp [norm, modulus_eq]
  unfold ltWord liftEvmBinary ofEvmWord toEvmWord EvmYul.UInt256.lt EvmYul.UInt256.fromBool
    Bool.toUInt256
  by_cases h : a % wordSize < b % wordSize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true (key.mpr h))), ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using fun h' => h (key.mp h'))), ite_eq_right_of_eq_false _ _ (eq_false h)]; rfl

open SolidCore.Solidity.Shared in
theorem gtWord_eq (a b : Nat) : gtWord a b = if b % wordSize < a % wordSize then 1 else 0 := by
  rw [← ltWord_eq]; rfl

theorem apply_add (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .add (.word a) (.word b) =
      if wordSize ≤ a + b then .error (.panic 0x11) else .ok (.word ((a + b) % wordSize)) := by
  by_cases h : wordSize ≤ a + b <;>
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedAdd, norm_lt ha, norm_lt hb,
    bind, Except.bind, Functor.map, Except.map, wordModulus, RevertData.overflow, addWord_eq, h,
    size_eq, modulus_eq]

theorem apply_sub (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .sub (.word a) (.word b) =
      if a < b then .error (.panic 0x11) else .ok (.word ((a + (wordSize - b)) % wordSize)) := by
  by_cases h : a < b <;>
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedSub, norm_lt ha, norm_lt hb,
    bind, Except.bind, Functor.map, Except.map, RevertData.overflow, subWord_eq a b ha hb, h]

theorem apply_mul (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .mul (.word a) (.word b) =
      if wordSize ≤ a * b then .error (.panic 0x11) else .ok (.word ((a * b) % wordSize)) := by
  by_cases h : wordSize ≤ a * b <;>
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedMul, norm_lt ha, norm_lt hb,
    bind, Except.bind, Functor.map, Except.map, wordModulus, RevertData.overflow, mulWord_eq, h,
    modulus_eq]

/-- Checked division by a word other than zero is the quotient, and never reverts. -/
theorem apply_div (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) (hb0 : b ≠ 0) :
    BinaryOp.apply true .div (.word a) (.word b) = .ok (.word (a / b)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedDiv, norm_lt ha, norm_lt hb,
    hb0, bind, Except.bind, Functor.map, Except.map, divWord_eq a b ha hb]

theorem fin_shl_val {n : Nat} (a b : Fin n) : (a <<< b).val = (a.val <<< b.val) % n := by
  cases a; cases b; rfl

theorem fin_shr_val {n : Nat} (a b : Fin n) : (a >>> b).val = (a.val >>> b.val) % n := by
  cases a; cases b; rfl

open SolidCore.Solidity.Shared in
theorem shlWord_eq (s v : Nat) (hs : s < wordSize) (hv : v < wordSize) :
    shlWord s v = BinOp.shl.eval s v := by
  have hs' : (EvmYul.UInt256.ofNat s).val.val = s := by
    have h := toNat_ofNat_u256 s; rwa [Nat.mod_eq_of_lt hs] at h
  have hv' : (EvmYul.UInt256.ofNat v).val.val = v := by
    have h := toNat_ofNat_u256 v; rwa [Nat.mod_eq_of_lt hv] at h
  simp only [shlWord, ofEvmWord, toEvmWord, norm, modulus_eq, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hv,
    EvmYul.UInt256.shiftLeft, BinOp.eval]
  have hle : ((EvmYul.UInt256.ofNat s).val ≥ 256) ↔ 256 ≤ s := by
    rw [ge_iff_le, Fin.le_def, hs']; simp [EvmYul.UInt256.size]
  by_cases h : s < 256
  · rw [if_neg (by rw [hle]; omega), if_pos h]
    show ((EvmYul.UInt256.ofNat v).val.val <<< (EvmYul.UInt256.ofNat s).val.val) % EvmYul.UInt256.size
      % wordSize = _
    rw [hs', hv', Nat.shiftLeft_eq, size_eq, Nat.mod_mod]
  · rw [if_pos (by rw [hle]; omega), if_neg h]
    rfl

open SolidCore.Solidity.Shared in
theorem shrWord_eq (s v : Nat) (hs : s < wordSize) (hv : v < wordSize) :
    shrWord s v = BinOp.shr.eval s v := by
  have hs' : (EvmYul.UInt256.ofNat s).val.val = s := by
    have h := toNat_ofNat_u256 s; rwa [Nat.mod_eq_of_lt hs] at h
  have hv' : (EvmYul.UInt256.ofNat v).val.val = v := by
    have h := toNat_ofNat_u256 v; rwa [Nat.mod_eq_of_lt hv] at h
  simp only [shrWord, ofEvmWord, toEvmWord, norm, modulus_eq, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hv,
    EvmYul.UInt256.shiftRight, BinOp.eval]
  have hle : ((EvmYul.UInt256.ofNat s).val ≥ 256) ↔ 256 ≤ s := by
    rw [ge_iff_le, Fin.le_def, hs']; simp [EvmYul.UInt256.size]
  by_cases h : s < 256
  · rw [if_neg (by rw [hle]; omega), if_pos h]
    show ((EvmYul.UInt256.ofNat v).val.val >>> (EvmYul.UInt256.ofNat s).val.val) % EvmYul.UInt256.size
      % wordSize = _
    rw [hs', hv', Nat.shiftRight_eq_div_pow, size_eq, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)
  · rw [if_pos (by rw [hle]; omega), if_neg h]
    rfl

theorem apply_shl (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .shl (.word a) (.word b) = .ok (.word (BinOp.shl.eval b a)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, norm_lt ha, norm_lt hb, bind,
    Except.bind, Functor.map, Except.map, shlWord_eq b a hb ha]

theorem apply_shr (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .shr (.word a) (.word b) = .ok (.word (BinOp.shr.eval b a)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, norm_lt ha, norm_lt hb, bind,
    Except.bind, Functor.map, Except.map, shrWord_eq b a hb ha]

/-- Checked division by zero panics with `0x12`. -/
theorem apply_div_zero (a : Nat) (ha : a < wordSize) :
    BinaryOp.apply true .div (.word a) (.word 0) = .error (.panic 0x12) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedDiv, norm_lt ha,
    norm_lt (show 0 < wordSize by decide), bind, Except.bind, Functor.map, Except.map,
    RevertData.divByZero]

theorem apply_lt (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .lt (.word a) (.word b) = .ok (.word (if a < b then 1 else 0)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, bind, Except.bind, Functor.map,
    Except.map, ltWord_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem apply_gt (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .gt (.word a) (.word b) = .ok (.word (if b < a then 1 else 0)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, bind, Except.bind, Functor.map,
    Except.map, gtWord_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem apply_eq (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .eq (.word a) (.word b) = .ok (.word (if a = b then 1 else 0)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, bind, Except.bind, Functor.map, Except.map, boolWord, wordEq,
    norm_lt ha, norm_lt hb]

theorem apply_ne (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .ne (.word a) (.word b) = .ok (.word (if a = b then 0 else 1)) := by
  by_cases h : a = b <;>
  simp [BinaryOp.apply, Value.forceAbiLazy, bind, Except.bind, Functor.map, Except.map, boolWord, wordEq,
    norm_lt ha, norm_lt hb, h]

theorem apply_ge (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .ge (.word a) (.word b) = .ok (.word (if a < b then 0 else 1)) := by
  by_cases h : a < b <;>
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, bind, Except.bind, Functor.map,
    Except.map, ltWord_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, boolWord, wordTruthy, h,
    SolidCore.Solidity.Shared.norm, modulus_eq]

theorem apply_le (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .le (.word a) (.word b) = .ok (.word (if b < a then 0 else 1)) := by
  by_cases h : b < a <;>
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, bind, Except.bind, Functor.map,
    Except.map, gtWord_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, boolWord, wordTruthy, h,
    SolidCore.Solidity.Shared.norm, modulus_eq]

/-- SolidCore's `!` on a word is `iszero`. -/
theorem apply_not (a : Nat) (ha : a < wordSize) :
    UnaryOp.apply true .logicalNot (.word a) = .ok (.word (if a = 0 then 1 else 0)) := by
  by_cases h : a = 0 <;>
  simp [UnaryOp.apply, boolWord, wordTruthy, SolidCore.Solidity.Shared.norm, modulus_eq,
    Nat.mod_eq_of_lt ha, h]

theorem notWord_eq (a : Nat) (ha : a < wordSize) :
    SolidCore.Solidity.Shared.notWord a = wordSize - 1 - a := by
  have h1 : wordSize - 1 < wordSize := by decide
  have hsub : wordSize - 1 - a < wordSize := by omega
  unfold SolidCore.Solidity.Shared.notWord SolidCore.Solidity.Shared.liftEvmUnary
    SolidCore.Solidity.Shared.ofEvmWord SolidCore.Solidity.Shared.toEvmWord
  rw [norm_lt ha]
  have hlnot : (EvmYul.UInt256.lnot (EvmYul.UInt256.ofNat a)).toNat = wordSize - 1 - a := by
    have hs : EvmYul.UInt256.lnot (EvmYul.UInt256.ofNat a) =
        EvmYul.UInt256.sub (EvmYul.UInt256.ofNat (EvmYul.UInt256.size - 1)) (EvmYul.UInt256.ofNat a) := rfl
    rw [hs, toNat_sub_u256, toNat_ofNat_u256, toNat_ofNat_u256, size_eq,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt ha]
    have : wordSize - a + (wordSize - 1) = wordSize + (wordSize - 1 - a) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
  rw [hlnot, norm_lt hsub]

/-- SolidCore's `~` on a word is `UnOp.not`. -/
theorem apply_bitNot (a : Nat) (ha : a < wordSize) :
    UnaryOp.apply true .bitNot (.word a) = .ok (.word (wordSize - 1 - a)) := by
  simp [UnaryOp.apply, notWord_eq a ha]

theorem modWord_eq (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) (hb0 : b ≠ 0) :
    SolidCore.Solidity.Shared.modWord a b = a % b := by
  have hm : a % b < wordSize := Nat.lt_trans (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) hb
  have ha' : (EvmYul.UInt256.ofNat a).val.val = a := (toNat_ofNat_u256 a).trans (Nat.mod_eq_of_lt ha)
  have hb' : (EvmYul.UInt256.ofNat b).val.val = b := (toNat_ofNat_u256 b).trans (Nat.mod_eq_of_lt hb)
  have hne : (EvmYul.UInt256.ofNat b).val ≠ 0 := fun h => hb0 (by simpa [hb'] using congrArg Fin.val h)
  have hbeq : ((EvmYul.UInt256.ofNat b).val == 0) = false := beq_false_of_ne hne
  unfold SolidCore.Solidity.Shared.modWord SolidCore.Solidity.Shared.liftEvmBinary
    SolidCore.Solidity.Shared.ofEvmWord SolidCore.Solidity.Shared.toEvmWord
  rw [norm_lt ha, norm_lt hb]
  have hmod : (EvmYul.UInt256.mod (EvmYul.UInt256.ofNat a) (EvmYul.UInt256.ofNat b)).toNat = a % b := by
    unfold EvmYul.UInt256.mod
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte, EvmYul.UInt256.toNat]
    change ((EvmYul.UInt256.ofNat a).val % (EvmYul.UInt256.ofNat b).val).val = a % b
    simp [Fin.val_mod, ha', hb']
  rw [hmod, norm_lt hm]

theorem apply_mod (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) (hb0 : b ≠ 0) :
    BinaryOp.apply true .mod (.word a) (.word b) = .ok (.word (a % b)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedMod,
    SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hb, hb0, modWord_eq a b ha hb hb0,
    bind, Except.bind, Functor.map, Except.map]

theorem apply_mod_zero (a : Nat) (_ha : a < wordSize) :
    BinaryOp.apply true .mod (.word a) (.word 0) = .error (.panic 0x12) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedMod,
    SolidCore.Solidity.Shared.norm, modulus_eq, RevertData.divByZero, bind, Except.bind]

private theorem u256_eq0_false {m : Nat} (hm : m < wordSize) (hm0 : m ≠ 0) :
    EvmYul.UInt256.eq0 (EvmYul.UInt256.ofNat m) = false := by
  have hm' : (EvmYul.UInt256.ofNat m).val.val = m := (toNat_ofNat_u256 m).trans (Nat.mod_eq_of_lt hm)
  change ((EvmYul.UInt256.ofNat m).val == (0 : Fin EvmYul.UInt256.size)) = false
  exact beq_false_of_ne fun h => hm0 (by simpa [hm'] using congrArg Fin.val h)

theorem addmodWord_eq (a b m : Nat) (ha : a < wordSize) (hb : b < wordSize)
    (hm : m < wordSize) (hm0 : m ≠ 0) :
    SolidCore.Solidity.Shared.addmodWord a b m = (a + b) % m := by
  have hlt : (a + b) % m < wordSize := Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)) hm
  have ha' : (EvmYul.UInt256.ofNat a).val.val = a := (toNat_ofNat_u256 a).trans (Nat.mod_eq_of_lt ha)
  have hb' : (EvmYul.UInt256.ofNat b).val.val = b := (toNat_ofNat_u256 b).trans (Nat.mod_eq_of_lt hb)
  have hm' : (EvmYul.UInt256.ofNat m).toNat = m := (toNat_ofNat_u256 m).trans (Nat.mod_eq_of_lt hm)
  unfold SolidCore.Solidity.Shared.addmodWord SolidCore.Solidity.Shared.liftEvmTernary
    SolidCore.Solidity.Shared.ofEvmWord SolidCore.Solidity.Shared.toEvmWord
  rw [norm_lt ha, norm_lt hb, norm_lt hm]
  unfold EvmYul.UInt256.addMod
  rw [u256_eq0_false hm hm0]
  simp only [Bool.false_eq_true, ↓reduceIte, ha', hb', hm', toNat_ofNat_u256]
  change SolidCore.Solidity.Shared.norm ((a + b) % m % wordSize) = (a + b) % m
  rw [Nat.mod_eq_of_lt hlt, norm_lt hlt]

theorem mulmodWord_eq (a b m : Nat) (ha : a < wordSize) (hb : b < wordSize)
    (hm : m < wordSize) (hm0 : m ≠ 0) :
    SolidCore.Solidity.Shared.mulmodWord a b m = (a * b) % m := by
  have hlt : (a * b) % m < wordSize := Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)) hm
  have ha' : (EvmYul.UInt256.ofNat a).val.val = a := (toNat_ofNat_u256 a).trans (Nat.mod_eq_of_lt ha)
  have hb' : (EvmYul.UInt256.ofNat b).val.val = b := (toNat_ofNat_u256 b).trans (Nat.mod_eq_of_lt hb)
  have hm' : (EvmYul.UInt256.ofNat m).toNat = m := (toNat_ofNat_u256 m).trans (Nat.mod_eq_of_lt hm)
  unfold SolidCore.Solidity.Shared.mulmodWord SolidCore.Solidity.Shared.liftEvmTernary
    SolidCore.Solidity.Shared.ofEvmWord SolidCore.Solidity.Shared.toEvmWord
  rw [norm_lt ha, norm_lt hb, norm_lt hm]
  unfold EvmYul.UInt256.mulMod
  rw [u256_eq0_false hm hm0]
  simp only [Bool.false_eq_true, ↓reduceIte, ha', hb', hm', toNat_ofNat_u256]
  change SolidCore.Solidity.Shared.norm ((a * b) % m % wordSize) = (a * b) % m
  rw [Nat.mod_eq_of_lt hlt, norm_lt hlt]

/-- A lookup of the field `x` that keeps it when `ok` accepts it finds it in the context. -/
private theorem of_find {fields : List StorageField} {ctx : Context}
    (hf : ctx.storageFields = fields) {x : String} {ok : StorageField → Bool} {β : Type}
    {g : StorageField → β} {r : β}
    (h : (match fields.find? (fun f => f.name == x) with
      | some f => if ok f then some (g f) else none
      | none => none) = some r) :
    ∃ f, ctx.storageField? x = some f ∧ ok f = true ∧ g f = r := by
  split at h
  · rename_i f hfind
    split at h
    · rename_i hok
      exact ⟨f, by simp [Context.storageField?, hf, hfind], hok, Option.some.inj h⟩
    · simp at h
  · simp at h

/-- What the fragment knows of a field it reads and writes. -/
structure FieldOk (ctx : Context) (x : String) (f : StorageField) : Prop where
  find : ctx.storageField? x = some f
  layout : f.layout? = some (.scalar .uint256)
  transient : f.transient = false
  bytes : 0 < f.packedBytes
  fits : f.packedOffset + f.packedBytes ≤ 32
  slot : f.slot < wordSize

theorem fieldOf?_spec {fields : List StorageField} {ctx : Context} (hf : ctx.storageFields = fields)
    {x : String} {k off bytes : Nat} (h : fieldOf? fields x = some (k, off, bytes)) :
    ∃ f, FieldOk ctx x f ∧ f.slot = k ∧ f.packedOffset = off ∧ f.packedBytes = bytes := by
  obtain ⟨f, hfind, hok, hg⟩ :=
    of_find (ok := fieldOk) (g := fun f => (f.slot, f.packedOffset, f.packedBytes)) hf h
  simp only [Prod.mk.injEq] at hg
  obtain ⟨rfl, rfl, rfl⟩ := hg
  simp only [fieldOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hl, ht⟩, hb⟩, ho⟩, hs⟩ := hok
  exact ⟨f, ⟨hfind, by split at hl <;> simp_all, ht, hb, ho, hs⟩, rfl, rfl, rfl⟩

theorem toNat_land_u256 (x y : EvmYul.UInt256) :
    (x.land y).toNat = (x.toNat &&& y.toNat) % wordSize := rfl
theorem toNat_lor_u256 (x y : EvmYul.UInt256) :
    (x.lor y).toNat = (x.toNat ||| y.toNat) % wordSize := rfl
theorem toNat_xor_u256 (x y : EvmYul.UInt256) :
    (x.xor y).toNat = (x.toNat ^^^ y.toNat) % wordSize := rfl

theorem apply_bitAnd (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .bitAnd (.word a) (.word b) = .ok (.word ((a &&& b) % wordSize)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, bind, Except.bind, Functor.map,
    Except.map, SolidCore.Solidity.Shared.andWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord, toNat_land_u256,
    toNat_ofNat_u256, norm_lt ha, norm_lt hb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_mod]

theorem apply_bitOr (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .bitOr (.word a) (.word b) = .ok (.word ((a ||| b) % wordSize)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, bind, Except.bind, Functor.map,
    Except.map, SolidCore.Solidity.Shared.orWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord, toNat_lor_u256,
    toNat_ofNat_u256, norm_lt ha, norm_lt hb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_mod]

theorem apply_bitXor (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .bitXor (.word a) (.word b) = .ok (.word ((a ^^^ b) % wordSize)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, bind, Except.bind, Functor.map,
    Except.map, SolidCore.Solidity.Shared.xorWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord, toNat_xor_u256,
    toNat_ofNat_u256, norm_lt ha, norm_lt hb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_mod]

/-- SolidCore's checked cleanup to `b` bits keeps a word below `2 ^ b` and panics on any other. -/
theorem uintCleanup_lt (w b : Nat) (hw : w < wordSize) (hb0 : 0 < b) (hb : b ≤ 256) :
    uintCleanup? true b (.word w) = if w < 2 ^ b then .ok (.word w) else .error (.panic 0x11) := by
  simp [uintCleanup?, Value.forceAbiLazy, Value.asStorageWord?, norm_lt hw, uintCast?, bind,
    Except.bind, hb0, hb, RevertData.overflow]
  by_cases h : w < 2 ^ b
  · simp [h, Nat.mod_eq_of_lt h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

theorem fieldMask_lt {bytes : Nat} (h : bytes ≤ 32) : fieldMask bytes < wordSize := by
  unfold fieldMask
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show bytes * 8 ≤ 256 by omega)
  have := Nat.two_pow_pos (bytes * 8)
  simp only [wordSize]; omega

theorem eval_and_mask (ρ : Val) (e : WExpr) {bytes : Nat} (h : bytes ≤ 32) :
    (WExpr.bin .and e (.lit (fieldMask bytes))).eval ρ = e.eval ρ % 2 ^ (bytes * 8) := by
  simp only [WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt (fieldMask_lt h)]
  rw [fieldMask, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem readField_eval (ρ : Val) (e : WExpr) {off bytes : Nat} (h : off + bytes ≤ 32)
    (hb : 0 < bytes) : (readField e off bytes).eval ρ = fieldValue (e.eval ρ) off bytes := by
  unfold readField fieldValue
  by_cases h1 : off = 0 ∧ bytes = 32
  · simp only [h1, and_self, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h0 : off = 0
    · subst h0
      simp only [↓reduceIte, eval_and_mask ρ e (show bytes ≤ 32 by omega), Nat.zero_mul,
        Nat.pow_zero, Nat.div_one]
    · simp only [h0, ↓reduceIte, eval_and_mask ρ _ (show bytes ≤ 32 by omega)]
      have hs : off * 8 < 256 := by omega
      simp only [WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt (show off * 8 < wordSize from
        Nat.lt_of_lt_of_le hs (by decide)), hs, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (e.eval_lt ρ))]

theorem writeField_eval (ρ : Val) (old v : WExpr) {off bytes : Nat} (h : off + bytes ≤ 32)
    (hb : 0 < bytes) :
    (writeField old v off bytes).eval ρ = fieldWrite (old.eval ρ) (v.eval ρ) off bytes := by
  unfold writeField fieldWrite
  by_cases h1 : off = 0 ∧ bytes = 32
  · simp only [h1, and_self, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have hob8 : off * 8 + bytes * 8 ≤ 256 := by omega
    have hcl := clearMask_lt (off * 8) (bytes * 8) hob8
    have hlt := replace_lt (old.eval_lt ρ) (v.eval ρ) _ _ hob8
    have hshl : (v.eval ρ % 2 ^ (bytes * 8)) <<< (off * 8) < wordSize := by
      exact Nat.lt_of_le_of_lt Nat.right_le_or hlt
    have hval : (if off = 0 then WExpr.bin .and v (.lit (fieldMask bytes))
        else .bin .shl (.lit (off * 8)) (.bin .and v (.lit (fieldMask bytes)))).eval ρ =
        (v.eval ρ % 2 ^ (bytes * 8)) <<< (off * 8) := by
      split
      · rename_i h0
        subst h0
        rw [eval_and_mask ρ v (by omega)]
        simp
      · rename_i h0
        have hs : off * 8 < 256 := by omega
        rw [eval_bin, eval_and_mask ρ v (by omega), eval_lit, Nat.mod_eq_of_lt (show off * 8 < wordSize from
          Nat.lt_of_lt_of_le hs (by decide))]
        simp only [BinOp.eval, hs, ↓reduceIte]
        rw [Nat.shiftLeft_eq] at hshl ⊢
        rw [Nat.mod_mod, Nat.mod_eq_of_lt hshl]
    rw [eval_bin, hval, eval_bin, eval_lit, Nat.mod_eq_of_lt hcl]
    simp only [BinOp.eval]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (old.eval_lt ρ)), Nat.mod_eq_of_lt hlt]

/-- What SolidCore's runtime holds of a symbolic state, for an expression: the context's
storage fields are the contract's, arithmetic is checked, every local the state knows holds
its word, and every slot holds the word the writes leave there. -/
structure ExprRel (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime)
    (S : SymState) : Prop where
  fields : ctx.storageFields = fields
  checked : ctx.checked = true
  sender : ctx.sender = S.caller.eval ρ
  hash : ρ.hash = solHash
  ok : ρ.Ok
  locals : ∀ x e, S.word? x = some e → rt.lookupLocal? x = some (.word (e.eval ρ))
  store : ∀ k, k < wordSize → rt.state.loadSlot k = Writes.store ρ S.writes k
  refs : ∀ x t, S.ref? x = some t → rt.lookupLocal? x = some (.storageRef t)
  ptrs : ∀ x n m, S.ptr? x = some (n, m) →
    rt.lookupLocal? x = some (.storageSlotRef m (ptrLayout n))
  mrefs : ∀ x id, S.mref? x = some id → rt.lookupLocal? x = some (.memoryRef id)
  mem : ∀ id ws, S.mem.lookup id = some ws → rt.loadMemory? id = some (memArr ρ ws)
  b32s : ∀ x e, S.b32? x = some e → rt.lookupLocal? x = some (.fixedBytes 32 (e.eval ρ))
  ints : ∀ x e, S.int? x = some e → rt.lookupLocal? x = some (.int (e.eval ρ))
  bns : ∀ x n e, S.bn? x = some (n, e) →
    rt.lookupLocal? x = some (.fixedBytes n (e.eval ρ / 2 ^ (8 * (32 - n))))
  next : ∀ k, S.next = some k → rt.nextMemory = k

/-- What SolidCore's evaluation of an erased expression gives: `Panic(0x11)` when one of its
overflow conditions holds, `Panic(0x12)` on division by zero, and otherwise its word,
with the runtime unchanged. -/
def exprResult (ρ : Val) (gs : List WExpr) (v : WExpr) (rt : Runtime) : SolI (Value × Runtime) :=
  if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gs))))
  else .done (.ok (.word (v.eval ρ), rt))

theorem load_field {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : FieldOk ctx x f) (hw : rt.state.loadSlot f.slot < wordSize) :
    rt.loadStorageField ctx x =
      .ok (.word (fieldValue (rt.state.loadSlot f.slot) f.packedOffset f.packedBytes)) := by
  have := hf.bytes
  have := hf.fits
  simp [Runtime.loadStorageField, hf.find, hf.layout, StorageField.storageValueFromWord?,
    Ty.storageValueFromWord?, State.loadFieldWord, StorageField.isPacked,
    SolidCore.Solidity.Source.wordBytes, State.loadFieldSlot, hf.transient, fieldValue, wordBitRange,
    StorageField.packedBitWidth, StorageField.packedBitOffset, norm_lt hw]
  by_cases h : f.packedOffset = 0 ∧ f.packedBytes = 32
  · simp [h]
  · have hlt : rt.state.loadSlot f.slot / 2 ^ (f.packedOffset * 8) % 2 ^ (f.packedBytes * 8) <
        wordSize :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [if_pos (by omega), if_neg h, if_neg (by omega), norm_lt hlt]

theorem loadHeader_field {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : FieldOk ctx x f) (hw : rt.state.loadSlot f.slot < wordSize) :
    rt.loadStorageFieldHeader ctx x =
      .ok (.word (fieldValue (rt.state.loadSlot f.slot) f.packedOffset f.packedBytes)) := by
  simp only [Runtime.loadStorageFieldHeader, hf.find, hf.layout]
  exact load_field hf hw

theorem guard_add (ρ : Val) (l r : WExpr) :
    ((WExpr.bin .lt (.bin .add l r) l).eval ρ != 0) = decide (wordSize ≤ l.eval ρ + r.eval ρ) := by
  have hl := l.eval_lt ρ
  have hr := r.eval_lt ρ
  simp only [WExpr.eval, BinOp.eval, Nat.mod_mod]
  by_cases h : wordSize ≤ l.eval ρ + r.eval ρ
  · have : (l.eval ρ + r.eval ρ) % wordSize < l.eval ρ := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
    simp [this, h]
  · have : ¬ (l.eval ρ + r.eval ρ) % wordSize < l.eval ρ := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [this, h]

theorem guard_sub (ρ : Val) (l r : WExpr) :
    ((WExpr.bin .lt l r).eval ρ != 0) = decide (l.eval ρ < r.eval ρ) := by
  simp only [WExpr.eval, BinOp.eval]
  by_cases h : l.eval ρ < r.eval ρ <;> simp [h]

theorem guard_mul (ρ : Val) (l r : WExpr) :
    ((WExpr.un .iszero (.bin .or (.un .iszero r) (.bin .eq (.bin .div (.bin .mul l r) r) l))).eval ρ
      != 0) = decide (wordSize ≤ l.eval ρ * r.eval ρ) := by
  have hl := l.eval_lt ρ
  have hr := r.eval_lt ρ
  simp only [WExpr.eval]
  generalize l.eval ρ = a at *
  generalize r.eval ρ = b at *
  by_cases hb0 : b = 0
  · subst hb0
    by_cases ha0 : a = 0
    · subst ha0; simp [UnOp.eval, BinOp.eval]
    · have : (0 = a) = False := propext ⟨fun h => ha0 h.symm, False.elim⟩
      simp [UnOp.eval, BinOp.eval, this]
  · have key : (a * b % wordSize) / b = a ↔ a * b < wordSize := by
      constructor
      · intro h
        by_contra h'
        have h1 : a * b % wordSize < wordSize := Nat.mod_lt _ (by decide)
        have h2 : (a * b % wordSize) / b * b ≤ a * b % wordSize := Nat.div_mul_le_self _ _
        rw [h] at h2
        omega
      · intro h
        rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hb0)]
    have hdiv : a * b % wordSize / b < wordSize :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
    simp only [UnOp.eval, BinOp.eval, hb0, ↓reduceIte, Nat.mod_mod, Nat.mod_eq_of_lt hdiv,
      Nat.zero_mod, Nat.zero_or]
    by_cases h : a * b % wordSize / b = a
    · have := key.mp h
      simp [h, Nat.not_le.mpr this]
    · have : wordSize ≤ a * b := Nat.not_lt.mp (fun h' => h (key.mpr h'))
      simp [h, this]

theorem bind_done_ok' {α β : Type} (a : α) (k : α → SolI β) :
    ((.done (.ok a) : SolI α) >>= k) = k a := rfl

theorem bind_exprResult {α : Type} (ρ : Val) (gs : List WExpr) (v : WExpr) (rt : Runtime)
    (k : Value × Runtime → SolI α) :
    (exprResult ρ gs v rt >>= k) =
      if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gs))))
      else k (.word (v.eval ρ), rt) := by
  unfold exprResult
  split <;> rfl

/-- A step on an erased operand that maps its word `v` to `w` keeps the operand's guards. -/
private theorem exprResult_bind {ρ : Val} {gs : List WExpr} {v w : WExpr} {rt : Runtime}
    {k : Value × Runtime → SolI (Value × Runtime)}
    (hk : k (.word (v.eval ρ), rt) = .done (.ok (.word (w.eval ρ), rt))) :
    (exprResult ρ gs v rt >>= k) = exprResult ρ gs w rt := by
  rw [bind_exprResult]
  unfold exprResult
  split
  · rfl
  · exact hk


theorem add_wrap_lt {a b : Nat} (ha : a < wordSize) (hb : b < wordSize) (h : wordSize ≤ a + b) :
    (a + b) % wordSize < a := by
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

theorem add_nowrap_le {a b : Nat} (h : a + b < wordSize) : a ≤ (a + b) % wordSize := by
  rw [Nat.mod_eq_of_lt h]; omega

theorem any_append (p : WExpr → Bool) (a b : List WExpr) :
    (a ++ b).any p = (a.any p || b.any p) := List.any_append

theorem uintCleanup_256 (w : Nat) (hw : w < wordSize) :
    uintCleanup? true 256 (.word w) = .ok (.word w) := by
  simp [uintCleanup?, Value.forceAbiLazy, Value.asStorageWord?, norm_lt hw, uintCast?, bind,
    Except.bind, Nat.mod_eq_of_lt hw]
  exact hw

/-- SolidCore's truncating cast to `b` bits keeps the word's low `b` bits. -/
theorem uintCast_word (w b : Nat) (hw : w < wordSize) (hb0 : 0 < b) (hb : b ≤ 256) :
    uintCast? b (.word w) = .ok (.word (w % 2 ^ b)) := by
  simp [uintCast?, Value.forceAbiLazy, Value.asStorageWord?, norm_lt hw, bind, Except.bind, hb0, hb]

theorem uintCast_fixedBytes (sz w b : Nat) (hw : w < wordSize) (hb0 : 0 < b) (hb : b ≤ 256) :
    uintCast? b (.fixedBytes sz w) = .ok (.word (w % 2 ^ b)) := by
  simp [uintCast?, Value.forceAbiLazy, Value.asStorageWord?, norm_lt hw, bind, Except.bind, hb0, hb]

theorem uintCast_int (w b : Nat) (hw : w < wordSize) (hb0 : 0 < b) (hb : b ≤ 256) :
    uintCast? b (.int w) = .ok (.word (w % 2 ^ b)) := by
  simp [uintCast?, Value.forceAbiLazy, Value.asStorageWord?, norm_lt hw, bind, Except.bind, hb0, hb]

/-- The word `and e (2 ^ b - 1)` is `e`'s low `b` bits. -/
theorem eval_and_pow (ρ : Val) (e : WExpr) {b : Nat} (hb : b ≤ 256) :
    (WExpr.bin .and e (.lit (2 ^ b - 1))).eval ρ = e.eval ρ % 2 ^ b := by
  have hle : 2 ^ b ≤ wordSize := Nat.pow_le_pow_right (by decide) hb
  have hlt : 2 ^ b - 1 < wordSize :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos b) (by decide)) hle
  simp only [WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt hlt]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hle)

/-- The word a constant slot holds is the writes' read of it. -/
theorem slot_read {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : ExprRel ρ fields ctx rt S) {k : Nat} (hk : k < wordSize) :
    rt.state.loadSlot k = (S.writes.read (.lit k)).eval ρ := by
  rw [Writes.eval_read hrel.ok, hrel.store k hk]
  simp only [WExpr.eval, Nat.mod_eq_of_lt hk]

theorem norm_mod (n : Nat) : SolidCore.Solidity.Shared.norm n = n % wordSize := rfl

theorem loadSlot_mod (st : State) (k : Nat) : st.loadSlot (k % wordSize) = st.loadSlot k := by
  simp only [State.loadSlot, StorageMap.lookup?, norm_mod, Nat.mod_mod]

/-- SolidCore hashes an `address` or `uint256` mapping key word as itself. -/
theorem key_word {ty : Ty} (hty : ty = .address ∨ ty = .uint256) {w : Nat} (h : w < wordSize) :
    coerceMappingKeyWordAs ty (.word w) = .ok w := by
  rcases hty with rfl | rfl <;>
  simp [coerceMappingKeyWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_lt h,
    bind, Except.bind]

/-- The slot of a mapping's entry at an `address` or `uint256` key word: `solHash key slot`. -/
theorem slot_key (slot : Nat) {ty : Ty} (hty : ty = .address ∨ ty = .uint256) {w : Nat}
    (h : w < wordSize) : mappingStorageSlotForKey slot ty (.word w) = .ok (solHash w slot) := by
  have hk := key_word hty h
  rcases hty with rfl | rfl <;>
  simp only [mappingStorageSlotForKey, hk, bind, Except.bind, mappingStorageSlot_eq]

/-- One key of a storage path through a mapping. -/
theorem resolve_step (st : State) (slot : Nat) {ty : Ty} (hty : ty = .address ∨ ty = .uint256)
    (l : StorageLayout) (rest : List Value) {w : Nat} (h : w < wordSize) :
    st.resolveStoragePathSlot slot (.mapping ty l) (.word w :: rest) =
      st.resolveStoragePathSlot (solHash w slot) l rest := by
  rw [State.resolveStoragePathSlot.eq_2, slot_key _ hty h]
  rfl

/-- SolidCore's slot hash is a word. -/
theorem solHash_lt (a b : Nat) : solHash a b < wordSize := by
  simp only [solHash, keccakWord, bytesToWordBE, norm_mod]
  exact Nat.mod_lt _ (by decide)

/-- What the fragment knows of a nested mapping it reads and writes. -/
structure Map2Ok (ctx : Context) (x : String) (f : StorageField) : Prop where
  find : ctx.storageField? x = some f
  layout : f.layout? = some (.mapping .address (.mapping .address (.scalar .uint256)))
  transient : f.transient = false
  slot : f.slot < wordSize

theorem map2Of?_spec {fields : List StorageField} {ctx : Context} (hf : ctx.storageFields = fields)
    {x : String} {k : Nat} (h : map2Of? fields x = some k) :
    ∃ f, Map2Ok ctx x f ∧ f.slot = k := by
  obtain ⟨f, hfind, hok, rfl⟩ := of_find (ok := map2Ok) (g := StorageField.slot) hf h
  simp only [map2Ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨hl, ht⟩, hsl⟩ := hok
  exact ⟨f, ⟨hfind, by split at hl <;> simp_all, ht, hsl⟩, rfl⟩

/-- The slot of the entry of a nested mapping at two key words. -/
theorem resolve_map2 {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : Map2Ok ctx x f) {w1 w2 : Nat} (h1 : w1 < wordSize) (h2 : w2 < wordSize) :
    rt.resolveStorageBasePath ctx (.field x) [.word w1, .word w2] =
      .ok (solHash w2 (solHash w1 f.slot), .scalar .uint256) := by
  have ha : (Ty.address = .address ∨ Ty.address = .uint256) := .inl rfl
  simp only [Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hf.find, hf.layout,
    hf.transient, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
    Except.pure]
  rw [resolve_step _ _ ha _ _ h1, resolve_step _ _ ha _ _ h2, State.resolveStoragePathSlot.eq_1]

/-- SolidCore reads the entry of a nested mapping at two key words as the writes' read of the slot
word `hash key2 (hash key1 slot)`. -/
theorem loadPath_map2 {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {x : String} {k : Nat}
    (hk : map2Of? fields x = some k) {w1 w2 : Nat} (h1 : w1 < wordSize) (h2 : w2 < wordSize) :
    rt.loadStorageBasePath ctx (.field x) [.word w1, .word w2] =
      .ok (.word (Writes.store ρ S.writes (solHash w2 (solHash w1 k % wordSize) % wordSize))) := by
  obtain ⟨f, hf, rfl⟩ := map2Of?_spec hrel.fields hk
  rw [Runtime.loadStorageBasePath, resolve_map2 hf h1 h2]
  simp only [bind, Except.bind, State.loadStorageLayoutAt, StorageLayout.depth,
    State.loadStorageLayoutAtFuel, loadStorageWordAs, Ty.storageValueFromWord?]
  rw [Nat.mod_eq_of_lt (solHash_lt w1 f.slot), ← loadSlot_mod,
    hrel.store _ (Nat.mod_lt _ (by decide))]

/-- What the fragment knows of a mapping it reads and writes. -/
structure MapOk (ctx : Context) (x : String) (f : StorageField) : Prop where
  find : ctx.storageField? x = some f
  layout : f.layout? = some (.mapping .address (.scalar .uint256)) ∨
    f.layout? = some (.mapping .uint256 (.scalar .uint256))
  transient : f.transient = false
  slot : f.slot < wordSize

theorem mapOf?_spec {fields : List StorageField} {ctx : Context} (hf : ctx.storageFields = fields)
    {x : String} {k : Nat} (h : mapOf? fields x = some k) :
    ∃ f, MapOk ctx x f ∧ f.slot = k := by
  obtain ⟨f, hfind, hok, rfl⟩ := of_find (ok := mapOk) (g := StorageField.slot) hf h
  simp only [mapOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨hl, ht⟩, hsl⟩ := hok
  exact ⟨f, ⟨hfind, by split at hl <;> simp_all, ht, hsl⟩, rfl⟩

/-- SolidCore reads the entry of a mapping at a key word as the writes' read of the slot word
`hash key slot`. -/
theorem loadIndex_map {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {x : String} {k : Nat}
    (hk : mapOf? fields x = some k) {w : Nat} (hw : w < wordSize) :
    rt.loadStorageIndex ctx x (.word w) =
      .ok (.word (Writes.store ρ S.writes (solHash w k % wordSize))) := by
  obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
  have hsl : rt.state.loadSlot (solHash w f.slot) = Writes.store ρ S.writes (solHash w f.slot % wordSize) := by
    rw [← loadSlot_mod, hrel.store _ (Nat.mod_lt _ (by decide))]
  rcases hf.layout with hl | hl <;>
  simp [Runtime.loadStorageIndex, hf.find, hl, mappingStorageSlotForKey, coerceMappingKeyWordAs,
    Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_lt hw, bind, Except.bind,
    State.loadStorageLayoutAt, State.loadStorageLayoutAtFuel, loadStorageWordAs,
    Ty.storageValueFromWord?, mappingStorageSlot_eq, hsl, pure, Except.pure, StorageLayout.depth]

/-- What the fragment knows of a mapping to `bool` it reads and writes. -/
structure BoolMapOk (ctx : Context) (x : String) (f : StorageField) : Prop where
  find : ctx.storageField? x = some f
  layout : f.layout? = some (.mapping .address (.scalar .bool)) ∨
    f.layout? = some (.mapping .uint256 (.scalar .bool))
  transient : f.transient = false
  slot : f.slot < wordSize

theorem boolMapOf?_spec {fields : List StorageField} {ctx : Context} (hf : ctx.storageFields = fields)
    {x : String} {k : Nat} (h : boolMapOf? fields x = some k) :
    ∃ f, BoolMapOk ctx x f ∧ f.slot = k := by
  obtain ⟨f, hfind, hok, rfl⟩ := of_find (ok := boolMapOk) (g := StorageField.slot) hf h
  simp only [boolMapOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨hl, ht⟩, hsl⟩ := hok
  exact ⟨f, ⟨hfind, by split at hl <;> simp_all, ht, hsl⟩, rfl⟩

/-- The `bool` of a storage word, as `boolOfWord` computes it: whether its low byte is not zero. -/
theorem boolOfWord_eval (ρ : Val) (w : WExpr) :
    (boolOfWord w).eval ρ = if w.eval ρ % 256 = 0 then 0 else 1 := by
  have hm : (w.eval ρ &&& 255 % wordSize) % wordSize = w.eval ρ % 256 := by
    rw [Nat.mod_eq_of_lt (show 255 < wordSize by decide), show (255 : Nat) = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
  simp only [boolOfWord, WExpr.eval, BinOp.eval, UnOp.eval, hm, Nat.zero_mod]
  by_cases h : w.eval ρ % 256 = 0 <;> simp [h]

/-- SolidCore reads the entry of a mapping to `bool` at a key word as whether the low byte of the
writes' read of the slot word `hash key slot` is not zero. -/
theorem loadIndex_boolMap {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {x : String} {k : Nat}
    (hk : boolMapOf? fields x = some k) {w : Nat} (hw : w < wordSize) :
    rt.loadStorageIndex ctx x (.word w) =
      .ok (.word (if Writes.store ρ S.writes (solHash w k % wordSize) % 256 = 0 then 0 else 1)) := by
  obtain ⟨f, hf, rfl⟩ := boolMapOf?_spec hrel.fields hk
  have hsl : rt.state.loadSlot (solHash w f.slot) = Writes.store ρ S.writes (solHash w f.slot % wordSize) := by
    rw [← loadSlot_mod, hrel.store _ (Nat.mod_lt _ (by decide))]
  have hlt : Writes.store ρ S.writes (solHash w f.slot % wordSize) < wordSize :=
    Writes.store_word hrel.ok _ _
  rcases hf.layout with hl | hl <;>
  simp [Runtime.loadStorageIndex, hf.find, hl, mappingStorageSlotForKey, coerceMappingKeyWordAs,
    Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_lt hw, bind, Except.bind,
    State.loadStorageLayoutAt, State.loadStorageLayoutAtFuel, loadStorageWordAs,
    Ty.storageValueFromWord?, mappingStorageSlot_eq, hsl, StorageLayout.depth, norm_lt hlt]

/-- The slot of a mapping's entry at a key word, through its storage path. -/
theorem resolve_map {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : MapOk ctx x f) {w : Nat} (h : w < wordSize) :
    rt.resolveStorageBasePath ctx (.field x) [.word w] = .ok (solHash w f.slot, .scalar .uint256) := by
  rcases hf.layout with hl | hl
  · have ha : (Ty.address = .address ∨ Ty.address = .uint256) := .inl rfl
    simp only [Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hf.find, hl,
      hf.transient, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
      Except.pure]
    rw [resolve_step _ _ ha _ _ h, State.resolveStoragePathSlot.eq_1]
  · have ha : (Ty.uint256 = .address ∨ Ty.uint256 = .uint256) := .inr rfl
    simp only [Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hf.find, hl,
      hf.transient, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
      Except.pure]
    rw [resolve_step _ _ ha _ _ h, State.resolveStoragePathSlot.eq_1]

/-- SolidCore loads the entry of a mapping at a key word through its storage path (a public
getter's `.load` read) as the writes' read of the slot word `hash key slot`, as
`loadIndex_map` reads it. -/
theorem loadPath_map {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {x : String} {k : Nat}
    (hk : mapOf? fields x = some k) {w : Nat} (hw : w < wordSize) :
    rt.loadStorageBasePath ctx (.field x) [.word w] =
      .ok (.word (Writes.store ρ S.writes (solHash w k % wordSize))) := by
  obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
  rw [Runtime.loadStorageBasePath, resolve_map hf hw]
  simp only [bind, Except.bind, State.loadStorageLayoutAt, StorageLayout.depth,
    State.loadStorageLayoutAtFuel, loadStorageWordAs, Ty.storageValueFromWord?]
  rw [← loadSlot_mod, hrel.store _ (Nat.mod_lt _ (by decide))]

/-- The slot of the entry of a mapping to `bool` at a key word, through its storage path. -/
theorem resolve_boolMap {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : BoolMapOk ctx x f) {w : Nat} (h : w < wordSize) :
    rt.resolveStorageBasePath ctx (.field x) [.word w] = .ok (solHash w f.slot, .scalar .bool) := by
  rcases hf.layout with hl | hl
  · have ha : (Ty.address = .address ∨ Ty.address = .uint256) := .inl rfl
    simp only [Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hf.find, hl,
      hf.transient, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
      Except.pure]
    rw [resolve_step _ _ ha _ _ h, State.resolveStoragePathSlot.eq_1]
  · have ha : (Ty.uint256 = .address ∨ Ty.uint256 = .uint256) := .inr rfl
    simp only [Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hf.find, hl,
      hf.transient, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
      Except.pure]
    rw [resolve_step _ _ ha _ _ h, State.resolveStoragePathSlot.eq_1]

/-- SolidCore loads the entry of a mapping to `bool` at a key word through its storage path as
`loadIndex_boolMap` reads it: whether the low byte of the writes' read of `hash key slot` is
not zero. -/
theorem loadPath_boolMap {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {x : String} {k : Nat}
    (hk : boolMapOf? fields x = some k) {w : Nat} (hw : w < wordSize) :
    rt.loadStorageBasePath ctx (.field x) [.word w] =
      .ok (.word (if Writes.store ρ S.writes (solHash w k % wordSize) % 256 = 0 then 0 else 1)) := by
  obtain ⟨f, hf, rfl⟩ := boolMapOf?_spec hrel.fields hk
  have hsl : rt.state.loadSlot (solHash w f.slot) = Writes.store ρ S.writes (solHash w f.slot % wordSize) := by
    rw [← loadSlot_mod, hrel.store _ (Nat.mod_lt _ (by decide))]
  have hlt : Writes.store ρ S.writes (solHash w f.slot % wordSize) < wordSize :=
    Writes.store_word hrel.ok _ _
  rw [Runtime.loadStorageBasePath, resolve_boolMap hf hw]
  simp [bind, Except.bind, State.loadStorageLayoutAt, StorageLayout.depth,
    State.loadStorageLayoutAtFuel, loadStorageWordAs, Ty.storageValueFromWord?, hsl, norm_lt hlt]

private theorem isWordFieldB_eq {l : StorageLayout} (h : isWordFieldB l = true) : l = wordField := by
  unfold isWordFieldB at h
  split at h
  · rfl
  · simp at h

private theorem all_isWordFieldB : ∀ {ls : List StorageLayout}, ls.all isWordFieldB = true →
    ls = List.replicate ls.length wordField
  | [], _ => rfl
  | l :: ls, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.length_cons, List.replicate_succ, isWordFieldB_eq h.1, ← all_isWordFieldB h.2]

/-- What the fragment knows of a fixed-size array or struct of whole-word `uint256` fields it
reads and writes. -/
structure ArrOk (ctx : Context) (x : String) (f : StorageField) (n : Nat) : Prop where
  find : ctx.storageField? x = some f
  layout : f.layout? = some (.fixedArray n (.scalar .uint256)) ∨ f.layout? = some (ptrLayout n)
  transient : f.transient = false
  fits : f.slot + n ≤ wordSize

theorem arrOf?_spec {fields : List StorageField} {ctx : Context} (hf : ctx.storageFields = fields)
    {x : String} {k n : Nat} (h : arrOf? fields x = some (k, n)) :
    ∃ f, ArrOk ctx x f n ∧ f.slot = k := by
  obtain ⟨f, hfind, hok, hg⟩ :=
    of_find (ok := arrOk) (g := fun f => (f.slot, arrLen f.layout?)) hf h
  simp only [Prod.mk.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  simp only [arrOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hl, ht⟩ := hok
  split at hl
  · rename_i m hlay
    simp only [decide_eq_true_eq] at hl
    exact ⟨f, ⟨hfind, Or.inl (by simp [hlay, arrLen]), ht, by simpa [hlay, arrLen] using hl⟩, rfl⟩
  · rename_i fs hlay
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    have hfs := all_isWordFieldB hl.1
    refine ⟨f, ⟨hfind, Or.inr ?_, ht, by simpa [hlay, arrLen] using hl.2⟩, rfl⟩
    rw [hlay, arrLen, ptrLayout, ← hfs]
  · simp at hl

/-- The slot of a fixed-size array's element at a constant index below its length: the array's
slot plus the index. -/
theorem arrSlot {ctx : Context} {x : String} {f : StorageField} {n : Nat} (hf : ArrOk ctx x f n)
    {j : Nat} (hj : j < n) :
    fixedArrayLayoutStorageSlotAndLayout? f.slot j (.scalar .uint256) =
      some (f.slot + j, .scalar .uint256) := by
  have hfit : f.slot + n ≤ wordSize := hf.fits
  have hsum : f.slot + j < wordSize := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit
  have hs : f.slot < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum
  have hjw : j < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_left j f.slot) hsum
  simp [fixedArrayLayoutStorageSlotAndLayout?, StorageLayout.arrayElementOffsetAndLayout?,
    StorageLayout.slotSpan, norm_lt hs, norm_lt hjw, normWord, norm_lt hsum, bind, Option.bind]

/-- The slot of a struct of `n` whole-word fields at field `j < n`: the struct's slot plus `j`. -/
theorem structSlot {ctx : Context} {x : String} {f : StorageField} {n : Nat} (hf : ArrOk ctx x f n)
    {j : Nat} (hj : j < n) :
    structFieldStorageSlot? f.slot (List.replicate n wordField) j =
      some (f.slot + j, wordField) := by
  have hfit : f.slot + n ≤ wordSize := hf.fits
  have hsum : f.slot + j < wordSize := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit
  have hs : f.slot < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum
  have hff := fieldFrom_wordFields n j 0 hj
  simp only [Nat.zero_add] at hff
  simp [structFieldStorageSlot?, StorageLayouts.fieldOffsetAndLayout?, hff,
    bind, Option.bind, normWord, norm_lt hs, norm_lt hsum]

/-- SolidCore reads the element of a fixed-size array or struct of words at a constant index below
its length as the writes' read of the slot word `slot + index`. -/
theorem loadIndex_arr {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {x : String} {k n : Nat}
    (hk : arrOf? fields x = some (k, n)) {j : Nat} (hj : j < n) :
    rt.loadStorageIndex ctx x (.word j) = .ok (.word (Writes.store ρ S.writes (k + j))) := by
  obtain ⟨f, hf, rfl⟩ := arrOf?_spec hrel.fields hk
  have hfit : f.slot + n ≤ wordSize := hf.fits
  have hsum : f.slot + j < wordSize := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit
  have hjw : j < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_left j f.slot) hsum
  have hsl : rt.state.loadSlot (f.slot + j) = Writes.store ρ S.writes (f.slot + j) :=
    hrel.store _ hsum
  have hlt : Writes.store ρ S.writes (f.slot + j) < wordSize := by
    have hr := Writes.eval_read (ws := S.writes) hrel.ok (.lit (f.slot + j))
    simp only [WExpr.eval, Nat.mod_eq_of_lt hsum] at hr
    rw [← hr]; exact WExpr.eval_lt ρ _
  have hn : ¬ n ≤ j := by omega
  rcases hf.layout with hlay | hlay
  · simp [Runtime.loadStorageIndex, hf.find, hlay, Value.expectWord, norm_lt hjw, hn,
      arrSlot hf hj, bind, Except.bind, State.loadStorageLayoutAt, State.loadStorageLayoutAtFuel,
      loadStorageWordAs, Ty.storageValueFromWord?, StorageLayout.depth, hsl]
  · simp only [Runtime.loadStorageIndex, hf.find, hlay, ptrLayout, Value.expectWord, norm_lt hjw,
      bind, Except.bind]
    rw [structSlot hf hj]
    simp [State.loadStorageLayoutAt, State.loadStorageLayoutAtFuel, wordField, wordBitRange,
      packedStorageValueFromWord?, Ty.storageValueFromWord?, StorageLayout.depth, hsl,
      SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hlt]

/-- What the fragment knows of a dynamic array of words it reads the length of and pops. -/
structure DynOk (ctx : Context) (x : String) (f : StorageField) : Prop where
  find : ctx.storageField? x = some f
  layout : f.layout? = some (.dynamicArray (.scalar .uint256))
  transient : f.transient = false
  slot : f.slot < wordSize

theorem dynOf?_spec {fields : List StorageField} {ctx : Context} (hf : ctx.storageFields = fields)
    {x : String} {k : Nat} (h : dynOf? fields x = some k) :
    ∃ f, DynOk ctx x f ∧ f.slot = k := by
  obtain ⟨f, hfind, hok, rfl⟩ := of_find (ok := dynOk) (g := StorageField.slot) hf h
  simp only [dynOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨hl, ht⟩, hsl⟩ := hok
  exact ⟨f, ⟨hfind, by split at hl <;> simp_all, ht, hsl⟩, rfl⟩

/-- SolidCore reads the length of a dynamic array of words as the word of its slot. -/
theorem load_dyn {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : DynOk ctx x f) :
    rt.loadStorageField ctx x = .ok (.word (rt.state.loadSlot f.slot)) := by
  simp [Runtime.loadStorageField, hf.find, hf.layout, State.loadFieldSlot, hf.transient]

theorem loadHeader_dyn {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : DynOk ctx x f) :
    rt.loadStorageFieldHeader ctx x = .ok (.word (rt.state.loadSlot f.slot)) := by
  simp [Runtime.loadStorageFieldHeader, Runtime.loadStorageField, hf.find, hf.layout,
    State.loadFieldSlot, hf.transient]

/-- SolidCore's slot and layout of field `j` of a struct of whole-word fields at slot `s`: the
slot `s` plus the field's offset, a whole word. -/
theorem resolvePtr {ctx : Context} {rt : Runtime} {s n j off : Nat} (hs : s < wordSize)
    (hj : j < wordSize) (hoff : ptrField? n j = some off) :
    rt.resolveStorageBasePath ctx (.slot s (ptrLayout n)) [.word j] =
      .ok ((s + off) % wordSize, wordField) := by
  unfold ptrField? at hoff
  split at hoff
  · rename_i hjn
    simp only [Option.some.injEq] at hoff
    subst hoff
    have hfo : StorageLayouts.fieldOffsetAndLayout? j 0 (List.replicate n wordField) =
        some (j, wordField) := by
      have := fieldFrom_wordFields n j 0 hjn
      simpa [StorageLayouts.fieldOffsetAndLayout?] using this
    simp [Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, ptrLayout,
      State.resolveStoragePathSlot, Value.expectWord, norm_lt hj, structFieldStorageSlot?, hfo,
      normWord, norm_lt hs, bind, Except.bind, pure, Except.pure, SolidCore.Solidity.Shared.norm,
      modulus_eq, Option.bind, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hs]
  · simp at hoff

/-- SolidCore reads field `j` of a struct of whole-word fields at slot `s` as the word of the
field's slot. -/
theorem loadPtr {ctx : Context} {rt : Runtime} {s n j off : Nat} (hs : s < wordSize)
    (hj : j < wordSize) (hoff : ptrField? n j = some off)
    (hw : rt.state.loadSlot ((s + off) % wordSize) < wordSize) :
    rt.loadStorageBasePath ctx (.slot s (ptrLayout n)) [.word j] =
      .ok (.word (rt.state.loadSlot ((s + off) % wordSize))) := by
  rw [Runtime.loadStorageBasePath, resolvePtr hs hj hoff]
  simp [bind, Except.bind, State.loadStorageLayoutAt, State.loadStorageLayoutAtFuel,
    StorageLayout.depth, wordField, wordBitRange, packedStorageValueFromWord?,
    Ty.storageValueFromWord?, SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hw]

theorem all_wordField : ∀ {ls : List StorageLayout}, ls.all isWordField = true →
    ls = List.replicate ls.length wordField
  | [], _ => rfl
  | l :: ls, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.length_cons, List.replicate_succ, isWordField_eq h.1, ← all_wordField h.2]

/-- What the fragment knows of a mapping to structs of whole-word fields. -/
structure MapSOk (ctx : Context) (x : String) (f : StorageField) (n : Nat) : Prop where
  find : ctx.storageField? x = some f
  layout : ∃ kt, (kt = .address ∨ kt = .uint256) ∧ f.layout? = some (.mapping kt (ptrLayout n))
  transient : f.transient = false
  slot : f.slot < wordSize

theorem mapSOf?_spec {fields : List StorageField} {ctx : Context} (hf : ctx.storageFields = fields)
    {x : String} {k n : Nat} (h : mapSOf? fields x = some (k, n)) :
    ∃ f, MapSOk ctx x f n ∧ f.slot = k := by
  unfold mapSOf? at h
  split at h
  · rename_i f hfind
    split at h
    · rename_i kt ls hl
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hk, hls⟩, ht⟩, hs⟩ := hc
        refine ⟨f, ⟨by simp [Context.storageField?, hf, hfind], ⟨kt, ?_, ?_⟩, ht, hs⟩, rfl⟩
        · cases kt <;> simp_all [keyOk]
        · rw [hl, ptrLayout, ← all_wordField hls]
      · simp at h
    · simp at h
  · simp at h

/-- SolidCore binds a pointer to the entry of a mapping to structs at a key word to the struct at
the slot `solHash key slot`. -/
theorem bindPtr {ctx : Context} {rt : Runtime} {x : String} {f : StorageField} {n : Nat}
    (hf : MapSOk ctx x f n) {w : Nat} (hw : w < wordSize) :
    rt.bindStorageRef ctx (.field x) [.word w] =
      .ok (.storageSlotRef (solHash w f.slot) (ptrLayout n)) := by
  obtain ⟨kt, hkt, hl⟩ := hf.layout
  simp only [Runtime.bindStorageRef, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
    hf.find, hl, hf.transient, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
    pure, Except.pure]
  rw [resolve_step _ _ (by rcases hkt with rfl | rfl <;> simp) _ _ hw,
    State.resolveStoragePathSlot.eq_1]

/-- SolidCore writes field `j` of a struct of whole-word fields at slot `s` to the field's slot. -/
theorem storePtr {ctx : Context} {rt : Runtime} {s n j off v : Nat} (hs : s < wordSize)
    (hj : j < wordSize) (hoff : ptrField? n j = some off) (hv : v < wordSize) :
    rt.storeStorageBasePathWithDeepClear ctx (.slot s (ptrLayout n)) [.word j] (.word v) =
      .ok { rt with state := rt.state.storeSlot ((s + off) % wordSize) v } := by
  simp [Runtime.storeStorageBasePathWithDeepClear, resolvePtr hs hj hoff,
    Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel,
    State.storeStorageLayoutAtWithDeepClear, State.storeStorageLayoutAtWithDeepClearFuelMode,
    State.storeStorageLayoutAt, StorageLayout.clearDepth, wordField, wordReplaceBitRange,
    coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?,
    SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hv, bind, Except.bind, pure,
    Except.pure]

/-- What the fragment knows of an `address` field it reads. -/
structure AddrFieldOk (ctx : Context) (x : String) (f : StorageField) : Prop where
  find : ctx.storageField? x = some f
  layout : f.layout? = some (.scalar .address)
  transient : f.transient = false
  bytes : f.packedBytes = 20
  fits : f.packedOffset + 20 ≤ 32
  slot : f.slot < wordSize

theorem addrFieldOf?_spec {fields : List StorageField} {ctx : Context} (hf : ctx.storageFields = fields)
    {x : String} {k off : Nat} (h : addrFieldOf? fields x = some (k, off)) :
    ∃ f, AddrFieldOk ctx x f ∧ f.slot = k ∧ f.packedOffset = off := by
  obtain ⟨f, hfind, hok, hg⟩ :=
    of_find (ok := addrFieldOk) (g := fun f => (f.slot, f.packedOffset)) hf h
  simp only [Prod.mk.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  simp only [addrFieldOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hl, ht⟩, hb⟩, ho⟩, hsl⟩ := hok
  exact ⟨f, ⟨hfind, by split at hl <;> simp_all, ht, hb, ho, hsl⟩, rfl, rfl⟩

/-- What the fragment knows of a field it writes a word to: an unsigned field or an `address`. -/
structure StoreFieldOk (ctx : Context) (x : String) (f : StorageField) : Prop where
  find : ctx.storageField? x = some f
  layout : f.layout? = some (.scalar .uint256) ∨ f.layout? = some (.scalar .address)
  transient : f.transient = false
  bytes : 0 < f.packedBytes
  fits : f.packedOffset + f.packedBytes ≤ 32
  slot : f.slot < wordSize

theorem FieldOk.store {ctx : Context} {x : String} {f : StorageField} (h : FieldOk ctx x f) :
    StoreFieldOk ctx x f :=
  ⟨h.find, .inl h.layout, h.transient, h.bytes, h.fits, h.slot⟩

theorem AddrFieldOk.store {ctx : Context} {x : String} {f : StorageField} (h : AddrFieldOk ctx x f) :
    StoreFieldOk ctx x f :=
  ⟨h.find, .inr h.layout, h.transient, by rw [h.bytes]; decide, by rw [h.bytes]; exact h.fits, h.slot⟩

theorem storeFieldOf?_spec {fields : List StorageField} {ctx : Context}
    (hf : ctx.storageFields = fields) {x : String} {k off bytes : Nat}
    (h : storeFieldOf? fields x = some (k, off, bytes)) :
    ∃ f, StoreFieldOk ctx x f ∧ f.slot = k ∧ f.packedOffset = off ∧ f.packedBytes = bytes := by
  unfold storeFieldOf? at h
  split at h
  · rename_i r hr
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨f, hok, h1, h2, h3⟩ := fieldOf?_spec hf hr
    exact ⟨f, hok.store, h1, h2, h3⟩
  · simp only [Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨k', off', ha, hkk⟩ := h
    simp only [Prod.mk.injEq] at hkk
    obtain ⟨rfl, rfl, rfl⟩ := hkk
    obtain ⟨f, hok, h1, h2⟩ := addrFieldOf?_spec hf ha
    exact ⟨f, hok.store, h1, h2, hok.bytes⟩

/-! Controls of the fields the erasure writes a word to: an unsigned word field fills its slot, an
`address` field writes its 20 bytes, and a `bool` field, a packed field or a transient one has no
word write. A `bool` field takes only a word the facts bound by 1, through `boolFieldOf?` (below;
`FieldTests` checks both writes in `eraseStmt`). -/

example : storeFieldOf? [{ name := "x", slot := 0, layout? := some (.scalar .uint256) }] "x" =
    some (0, 0, 32) := by decide

example : storeFieldOf?
    [{ name := "owner", slot := 1, layout? := some (.scalar .address), packedBytes := 20 }] "owner" =
    some (1, 0, 20) := by decide

example : storeFieldOf?
    [{ name := "flag", slot := 0, layout? := some (.scalar .bool), packedBytes := 1 }] "flag" =
    none := by decide

example : storeFieldOf?
    [{ name := "owner", slot := 1, layout? := some (.scalar .address), packedBytes := 20,
       transient := true }] "owner" = none := by decide

example : storeFieldOf?
    [{ name := "owner", slot := 1, layout? := some (.scalar .address), packedBytes := 20,
       packedOffset := 13 }] "owner" = none := by decide

example : storeFieldOf? [{ name := "x", slot := 0, layout? := some (.scalar .uint256) }] "y" =
    none := by decide

/-! Controls of the `bool` write path: a `bool` field has it, an `address` field (the word path's)
and a transient `bool` field do not, so each field kind has one write path. -/

example : boolFieldOf?
    [{ name := "flag", slot := 2, layout? := some (.scalar .bool), packedBytes := 1, packedOffset := 20 }]
    "flag" = some (2, 20) := by decide

example : boolFieldOf?
    [{ name := "owner", slot := 1, layout? := some (.scalar .address), packedBytes := 20 }] "owner" =
    none := by decide

example : boolFieldOf?
    [{ name := "flag", slot := 0, layout? := some (.scalar .bool), packedBytes := 1,
       transient := true }] "flag" = none := by decide

theorem load_addrField {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : AddrFieldOk ctx x f) (hw : rt.state.loadSlot f.slot < wordSize) :
    rt.loadStorageField ctx x =
      .ok (.word (fieldValue (rt.state.loadSlot f.slot) f.packedOffset 20)) := by
  have := hf.fits
  have hv : fieldValue (rt.state.loadSlot f.slot) f.packedOffset 20 < 2 ^ 160 := by
    unfold fieldValue
    simp only [show ¬ (f.packedOffset = 0 ∧ (20 : Nat) = 32) by omega, ↓reduceIte]
    exact Nat.mod_lt _ (by decide)
  simp [Runtime.loadStorageField, hf.find, hf.layout, StorageField.storageValueFromWord?,
    Ty.storageValueFromWord?, State.loadFieldWord, StorageField.isPacked,
    SolidCore.Solidity.Source.wordBytes, State.loadFieldSlot, hf.transient, fieldValue, wordBitRange,
    StorageField.packedBitWidth, StorageField.packedBitOffset, norm_lt hw, hf.bytes,
    SolidCore.Solidity.Shared.Account.addressWord]
  have hx : rt.state.loadSlot f.slot / 2 ^ (f.packedOffset * 8) %
      1461501637330902918203684832716283019655932542976 < wordSize :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [norm_lt hx, norm_lt hx, SolidCore.Solidity.Shared.Account.addressModulus,
    show (2 : Nat) ^ 160 = 1461501637330902918203684832716283019655932542976 from rfl, Nat.mod_mod]

theorem loadHeader_addrField {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : AddrFieldOk ctx x f) (hw : rt.state.loadSlot f.slot < wordSize) :
    rt.loadStorageFieldHeader ctx x =
      .ok (.word (fieldValue (rt.state.loadSlot f.slot) f.packedOffset 20)) := by
  simp only [Runtime.loadStorageFieldHeader, hf.find, hf.layout]
  exact load_addrField hf hw

/-- What the fragment knows of a `bool` field it reads and writes. -/
structure BoolFieldOk (ctx : Context) (x : String) (f : StorageField) : Prop where
  find : ctx.storageField? x = some f
  layout : f.layout? = some (.scalar .bool)
  transient : f.transient = false
  bytes : f.packedBytes = 1
  fits : f.packedOffset + 1 ≤ 32
  slot : f.slot < wordSize

theorem boolFieldOf?_spec {fields : List StorageField} {ctx : Context} (hf : ctx.storageFields = fields)
    {x : String} {k off : Nat} (h : boolFieldOf? fields x = some (k, off)) :
    ∃ f, BoolFieldOk ctx x f ∧ f.slot = k ∧ f.packedOffset = off := by
  obtain ⟨f, hfind, hok, hg⟩ :=
    of_find (ok := boolFieldOk) (g := fun f => (f.slot, f.packedOffset)) hf h
  simp only [Prod.mk.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  simp only [boolFieldOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hl, ht⟩, hb⟩, ho⟩, hsl⟩ := hok
  exact ⟨f, ⟨hfind, by split at hl <;> simp_all, ht, hb, ho, hsl⟩, rfl, rfl⟩

/-- SolidCore reads a `bool` field as 1 when its byte is not zero, else 0. -/
theorem load_boolField {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : BoolFieldOk ctx x f) (hw : rt.state.loadSlot f.slot < wordSize) :
    rt.loadStorageField ctx x =
      .ok (.word (if fieldValue (rt.state.loadSlot f.slot) f.packedOffset 1 = 0 then 0 else 1)) := by
  have := hf.fits
  have hlt : rt.state.loadSlot f.slot / 2 ^ (f.packedOffset * 8) % 256 < wordSize :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  simp [Runtime.loadStorageField, hf.find, hf.layout, StorageField.storageValueFromWord?,
    Ty.storageValueFromWord?, State.loadFieldWord, StorageField.isPacked,
    SolidCore.Solidity.Source.wordBytes, State.loadFieldSlot, hf.transient, fieldValue, wordBitRange,
    StorageField.packedBitWidth, StorageField.packedBitOffset, norm_lt hw, hf.bytes, norm_lt hlt]

theorem loadHeader_boolField {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : BoolFieldOk ctx x f) (hw : rt.state.loadSlot f.slot < wordSize) :
    rt.loadStorageFieldHeader ctx x =
      .ok (.word (if fieldValue (rt.state.loadSlot f.slot) f.packedOffset 1 = 0 then 0 else 1)) := by
  simp only [Runtime.loadStorageFieldHeader, hf.find, hf.layout]
  exact load_boolField hf hw

theorem boolOfByte_eval (ρ : Val) (b : WExpr) :
    (boolOfByte b).eval ρ = if b.eval ρ = 0 then 0 else 1 := by
  simp only [boolOfByte, WExpr.eval, UnOp.eval, BinOp.eval, Nat.zero_mod]
  by_cases h : b.eval ρ = 0 <;> simp [h]


/-! ## The hash of two words -/

theorem uintCast_fixed (sz w : Nat) : uintCast? 256 (.fixedBytes sz w) = .ok (.word (w % wordSize)) := by
  simp [uintCast?, Value.forceAbiLazy, Value.asStorageWord?, SolidCore.Solidity.Shared.norm, bind,
    Except.bind, SolidCore.Solidity.Shared.wordModulus]
  rw [size_eq]
  show w % wordSize % wordSize = _
  rw [Nat.mod_mod]

theorem materialize_word (ctx : Context) (rt : Runtime) (a : Nat) :
    rt.materializeForValueUse ctx (.word a) = .ok (.word a) := by
  simp [Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel]

theorem materialize_bytes (ctx : Context) (rt : Runtime) (bs : List Byte) :
    rt.materializeForValueUse ctx (.bytes bs) = .ok (.bytes bs) := by
  simp [Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel]

/-- The ABI encoding of two `uint256` words is their 64 bytes, as the slot hash hashes them. -/
theorem encode2_words (a b : Nat) :
    abiEncodeValues? [.uint256, .uint256] [.word a, .word b] =
      some (storageWordBytes a ++ storageWordBytes b) := by
  simp [abiEncodeValues?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, abiEncodeValuesAux?, Ty.isDynamicAbi,
    Ty.staticAbiHeadWords?, abiEncodeStaticValue?, abiStaticBytes?, storageWordBytes]

theorem normByte_wordToBytesBE : ∀ (k a : Nat), (wordToBytesBE k a).map normByte = wordToBytesBE k a
  | 0, _ => rfl
  | k + 1, a => by
    simp only [wordToBytesBE, List.map_append, normByte_wordToBytesBE k, List.map_cons, List.map_nil]
    simp [normByte, SolidCore.Solidity.Shared.Account.byte]

/-- SolidCore evaluates `uint256(keccak256(abi.encode(x, y)))` of two `uint256` words to the hash
of their words: `Panic(0x11)` when an overflow condition of either holds, else `solHash` of them. -/
theorem eval_hash_pair (ρ : Val) (hash : ρ.hash = solHash) (n m k : Nat) (hn : n = m + 1)
    (hm : m = k + 1) (ctx : Context) (rt : Runtime) (x y : Expr) (gx gy : List WExpr) (vx vy : WExpr)
    (ihx : Expr.evalFuel n ctx rt x = exprResult ρ gx vx rt)
    (ihy : Expr.evalFuel m ctx rt y = exprResult ρ gy vy rt) :
    Expr.evalFuel (n + 4) ctx rt
        (.castOp .uintCast 256 (.keccak256 (.encode .plain none [] [.uint256, .uint256] [x, y]))) =
      exprResult ρ (gx ++ gy) (.hash vx vy) rt := by
  simp only [Expr.evalFuel, Expr.evalListFuel]
  rw [ihx, bind_exprResult]
  by_cases hgx : (gx.any fun g => WExpr.eval ρ g != 0) = true
  · simp only [hgx, ite_true]
    unfold exprResult
    simp only [any_append, failCode_append, hgx, Bool.true_or, ite_true]
    rfl
  · simp only [hgx, Bool.false_eq_true, ite_false]
    rw [Expr.evalListFuel.eq_def]
    subst hn
    simp only
    rw [ihy, bind_exprResult]
    by_cases hgy : (gy.any fun g => WExpr.eval ρ g != 0) = true
    · simp only [hgy, ite_true]
      unfold exprResult
      simp only [any_append, failCode_append, hgx, hgy, Bool.or_true, ite_true, Bool.false_eq_true,
        ite_false]
      rfl
    · simp only [hgy, Bool.false_eq_true, ite_false]
      rw [Expr.evalListFuel.eq_def]
      unfold exprResult
      simp only [any_append, hgx, hgy, Bool.false_or, Bool.false_eq_true, ite_false]
      simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
        EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
        materialize_bytes, encode2_words, Value.asBytes?, uintCast_fixed, SolI.ofExcept, Except.bind]
      subst hm
      simp only [EvmCompiler.Simulation.Interaction.bind, Runtime.materializeForValueUseList,
        materialize_word, materialize_bytes, encode2_words, uintCast_fixed, Except.bind]
      simp [EvmCompiler.Simulation.Interaction.bind, Runtime.materializeForValueUseList,
        materialize_word, materialize_bytes, encode2_words, uintCast_fixed, bind, Except.bind, pure,
        Except.pure, WExpr.eval, hash, solHash, storageWordBytes, normByte_wordToBytesBE]

/-- An atom evaluates to its word at any fuel. -/
theorem eval_atom {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : ExprRel ρ fields ctx rt S) {x : Expr} {v : WExpr} (h : eraseAtom S x = some v) (k : Nat) :
    Expr.evalFuel (k + 1) ctx rt x = exprResult ρ [] v rt := by
  cases x with
  | word w =>
    simp only [eraseAtom, Option.some.injEq] at h
    subst h
    simp [Expr.evalFuel, exprResult, WExpr.eval, normWord, SolidCore.Solidity.Shared.norm, modulus_eq]
    rfl
  | var x =>
    simp only [eraseAtom] at h
    have hl := hrel.locals x v h
    simp [Expr.evalFuel, exprResult, Runtime.lookupStorageBase?, hl, Runtime.derefMemoryValue]
    rfl
  | caller =>
    simp only [eraseAtom, Option.some.injEq] at h
    subst h
    simp only [Expr.evalFuel, exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte,
      hrel.sender]
    rfl
  | _ => simp [eraseAtom] at h

theorem hashPair?_spec {S : SymState} {b : Nat} {e : Expr} {v : WExpr} (h : hashPair? S b e = some v) :
    b = 256 ∧ ∃ x y vx vy, e = .keccak256 (.encode .plain none [] [.uint256, .uint256] [x, y]) ∧
      eraseAtom S x = some vx ∧ eraseAtom S y = some vy ∧ v = .hash vx vy := by
  unfold hashPair? at h
  split at h
  · rename_i hb
    refine ⟨hb, ?_⟩
    split at h
    · rename_i x y
      split at h
      · rename_i vx vy hx hy
        simp only [Option.some.injEq] at h
        exact ⟨x, y, vx, vy, rfl, hx, hy, h.symm⟩
      · simp at h
    · simp at h
  · simp at h

/-- SolidCore evaluates a one-key index list whose key evaluates as an erased expression to the
key's word, after its overflow checks. -/
theorem evalList_one {ρ : Val} {ctx : Context} {rt : Runtime} {i : Expr} {gs : List WExpr}
    {v : WExpr} (m : Nat) (hi : Expr.evalFuel (m + 1) ctx rt i = exprResult ρ gs v rt) :
    Expr.evalListFuel (m + 2) ctx rt [i] =
      if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gs))))
      else .done (.ok ([.word (v.eval ρ)], rt)) := by
  rw [Expr.evalListFuel]
  simp only [hi, bind_exprResult]
  split
  · rfl
  · rw [Expr.evalListFuel]; rfl

/-- SolidCore evaluates a two-key index list whose keys evaluate as erased expressions to the two
keys' words, after their overflow checks, the first key's first. -/
theorem evalList_two {ρ : Val} {ctx : Context} {rt : Runtime} {i1 i2 : Expr}
    {g1 g2 : List WExpr} {v1 v2 : WExpr} (m : Nat)
    (h1 : Expr.evalFuel (m + 2) ctx rt i1 = exprResult ρ g1 v1 rt)
    (h2 : Expr.evalFuel (m + 1) ctx rt i2 = exprResult ρ g2 v2 rt) :
    Expr.evalListFuel (m + 3) ctx rt [i1, i2] =
      if (g1 ++ g2).any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ (g1 ++ g2)))))
      else .done (.ok ([.word (v1.eval ρ), .word (v2.eval ρ)], rt)) := by
  rw [Expr.evalListFuel]
  simp only [h1, bind_exprResult]
  by_cases hg1 : g1.any (fun g => g.eval ρ != 0) = true
  · simp only [hg1, any_append, failCode_append, Bool.true_or, ↓reduceIte]
  · simp only [hg1, Bool.false_eq_true, ↓reduceIte, any_append, failCode_append, Bool.false_or]
    rw [evalList_one m h2]
    split <;> rfl

theorem norm0' : SolidCore.Solidity.Shared.norm 0 = 0 := rfl
theorem norm1' : SolidCore.Solidity.Shared.norm 1 = 1 := rfl

namespace Conditional

theorem gate_active (ρ : Val) {c : WExpr} (hc : c.eval ρ ≠ 0) (g : WExpr) :
    (gate c g).eval ρ = g.eval ρ ∧ codeOf (gate c g) = codeOf g := by
  unfold gate
  split
  · simp [divGuard, WExpr.eval, hc]
  · simp [WExpr.eval, hc, codeOf]

theorem gate_off (ρ : Val) {c : WExpr} (hc : c.eval ρ = 0) (g : WExpr) :
    (gate c g).eval ρ = 0 := by
  unfold gate
  split <;> simp [WExpr.eval, hc, divGuard, BinOp.eval]

theorem enabled {ρ : Val} {c : WExpr} (hc : c.eval ρ ≠ 0) (gs : List WExpr) :
    (checksIf c gs).any (fun g => g.eval ρ != 0) = gs.any (fun g => g.eval ρ != 0) ∧
      failCode ρ (checksIf c gs) = failCode ρ gs := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    have eqs := gate_active ρ hc g
    unfold checksIf at *
    simp only [List.map_cons, List.any_cons, failCode, eqs.1, eqs.2, ih.1, ih.2, and_self]

theorem disabled {ρ : Val} {c : WExpr} (hc : c.eval ρ = 0) (gs : List WExpr) :
    (checksIf c gs).any (fun g => g.eval ρ != 0) = false := by
  simp [checksIf, List.any_map, Function.comp_def, gate_off ρ hc]


theorem result_if (ρ : Val) (c x y : WExpr) (ls rs : List WExpr) (rt : Runtime) :
    exprResult ρ (choose c ls rs) (.sel c x y) rt =
    if c.eval ρ = 0 then exprResult ρ rs y rt else exprResult ρ ls x rt := by
  simp only [exprResult, choose, any_append, failCode_append, WExpr.eval]
  by_cases hz : c.eval ρ = 0
  · have ht : (WExpr.un .iszero c).eval ρ ≠ 0 := by simp [WExpr.eval, UnOp.eval, hz]
    have hr := enabled ht rs
    simp only [hz, disabled hz ls, hr.1, hr.2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · have ht : (WExpr.un .iszero c).eval ρ = 0 := by simp [WExpr.eval, UnOp.eval, hz]
    have hl := enabled hz ls
    simp only [hz, disabled ht rs, hl.1, hl.2, Bool.or_false, ↓reduceIte]
    split <;> rfl

theorem eval_choice_expr {ρ : Val} {ctx : Context} {rt : Runtime} {c t e : Expr}
    {gs ls rs : List WExpr} {v x y : WExpr} (n : Nat)
    (ic : Expr.evalFuel n ctx rt c = exprResult ρ gs v rt)
    (it : Expr.evalFuel n ctx rt t = exprResult ρ ls x rt)
    (ie : Expr.evalFuel n ctx rt e = exprResult ρ rs y rt) :
    Expr.evalFuel (n + 1) ctx rt (.ternary c t e) =
      exprResult ρ (gs ++ choose v ls rs) (.sel v x y) rt := by
  rw [Expr.evalFuel, ic]
  simp only [bind_exprResult]
  by_cases fail : gs.any (fun g => g.eval ρ != 0) = true
  · simp only [exprResult, any_append, failCode_append, fail, Bool.true_or, ↓reduceIte]
  · have clean : gs.any (fun g => g.eval ρ != 0) = false := Bool.eq_false_iff.mpr fail
    have same : exprResult ρ (gs ++ choose v ls rs) (.sel v x y) rt =
        exprResult ρ (choose v ls rs) (.sel v x y) rt := by
      simp only [exprResult, any_append, failCode_append, clean, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]
    rw [same, result_if]
    simp only [clean, Bool.false_eq_true, ↓reduceIte, bind, EvmCompiler.Simulation.Interaction.bind,
      Value.expectWord, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, wordTruthy,
      norm_lt (v.eval_lt ρ)]
    by_cases h : v.eval ρ = 0 <;> simp [h,it,ie]

end Conditional

theorem eval_boolAnd {ρ : Val} {ctx : Context} {rt : Runtime} {l r : Expr} {gl gr : List WExpr}
    {vl vr : WExpr} (n : Nat)
    (ihl : Expr.evalFuel n ctx rt l = exprResult ρ gl vl rt)
    (ihr : Expr.evalFuel n ctx rt r = exprResult ρ gr vr rt)
    (hbl : boolish vl = true) (hbr : boolish vr = true)
    (hng : (gr.all fun g => vl == .un .iszero g) = true) :
    Expr.evalFuel (n + 1) ctx rt (.binary .boolAnd l r) = exprResult ρ gl (.bin .and vl vr) rt := by
  have hl1 := boolish_le ρ vl hbl
  have hr1 := boolish_le ρ vr hbr
  rw [Expr.evalFuel, ihl]
  unfold exprResult
  by_cases hgl : gl.any (fun g => g.eval ρ != 0) = true
  · simp only [hgl, ↓reduceIte]; rfl
  · simp only [hgl, Bool.false_eq_true, ↓reduceIte]
    by_cases hv : vl.eval ρ = 0
    · simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, wordTruthy, pure, EvmCompiler.Simulation.Interaction.pure,
          norm_lt (vl.eval_lt ρ), norm_lt (vr.eval_lt ρ), boolWord, WExpr.eval, BinOp.eval, norm0', norm1', hv] <;> rfl
    · have hv1 : vl.eval ρ = 1 := by omega
      have hgr : gr.any (fun g => g.eval ρ != 0) = false := by
        rw [List.any_eq_false]
        intro g hg
        have := List.all_eq_true.mp hng g hg
        simp only [beq_iff_eq] at this
        rw [this] at hv1
        simp only [WExpr.eval, UnOp.eval] at hv1
        split at hv1
        · simp_all
        · simp at hv1
      rcases (show vr.eval ρ = 0 ∨ vr.eval ρ = 1 by omega) with h0 | h0 <;>
        simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, wordTruthy, pure, EvmCompiler.Simulation.Interaction.pure,
          norm_lt (vl.eval_lt ρ), norm_lt (vr.eval_lt ρ), boolWord, WExpr.eval, BinOp.eval, norm0', norm1', hv1, h0, ihr, exprResult, hgr] <;> rfl

theorem eval_boolOr {ρ : Val} {ctx : Context} {rt : Runtime} {l r : Expr} {gl gr : List WExpr}
    {vl vr : WExpr} (n : Nat)
    (ihl : Expr.evalFuel n ctx rt l = exprResult ρ gl vl rt)
    (ihr : Expr.evalFuel n ctx rt r = exprResult ρ gr vr rt)
    (hbl : boolish vl = true) (hbr : boolish vr = true)
    (hng : (gr.all fun g => g == vl) = true) :
    Expr.evalFuel (n + 1) ctx rt (.binary .boolOr l r) = exprResult ρ gl (.bin .or vl vr) rt := by
  have hl1 := boolish_le ρ vl hbl
  have hr1 := boolish_le ρ vr hbr
  rw [Expr.evalFuel, ihl]
  unfold exprResult
  by_cases hgl : gl.any (fun g => g.eval ρ != 0) = true
  · simp only [hgl, ↓reduceIte]; rfl
  · simp only [hgl, Bool.false_eq_true, ↓reduceIte]
    by_cases hv : vl.eval ρ = 0
    · have hgr : gr.any (fun g => g.eval ρ != 0) = false := by
        rw [List.any_eq_false]
        intro g hg
        have := List.all_eq_true.mp hng g hg
        simp only [beq_iff_eq] at this
        subst this
        simp [hv]
      rcases (show vr.eval ρ = 0 ∨ vr.eval ρ = 1 by omega) with h0 | h0 <;>
        simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, wordTruthy, pure, EvmCompiler.Simulation.Interaction.pure,
          norm_lt (vl.eval_lt ρ), norm_lt (vr.eval_lt ρ), boolWord, WExpr.eval, BinOp.eval, norm0', norm1', hv, h0, ihr, exprResult, hgr] <;> rfl
    · have hv1 : vl.eval ρ = 1 := by omega
      rcases (show vr.eval ρ = 0 ∨ vr.eval ρ = 1 by omega) with h0 | h0 <;>
        simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, wordTruthy, pure, EvmCompiler.Simulation.Interaction.pure,
          norm_lt (vl.eval_lt ρ), norm_lt (vr.eval_lt ρ), boolWord, WExpr.eval, BinOp.eval, norm0', norm1', hv1, h0] <;> rfl

theorem eval_boolNorm (ρ : Val) (v : WExpr) :
    (if boolish v then v else .un .iszero (.un .iszero v)).eval ρ =
      boolWord (wordTruthy (v.eval ρ)) := by
  by_cases hb : boolish v = true
  · have hle := boolish_le ρ v hb
    simp only [hb, ↓reduceIte, wordTruthy, norm_lt (v.eval_lt ρ), boolWord]
    by_cases hv : v.eval ρ = 0
    · simp [hv]
    · have hv1 : v.eval ρ = 1 := by omega
      simp [hv1]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, WExpr.eval, UnOp.eval, wordTruthy,
      norm_lt (v.eval_lt ρ), boolWord]
    by_cases hv : v.eval ρ = 0 <;> simp [hv]

theorem eval_boolAnd_sel {ρ : Val} {ctx : Context} {rt : Runtime} {l r : Expr} {gl gr : List WExpr}
    {vl vr : WExpr} (n : Nat)
    (ihl : Expr.evalFuel n ctx rt l = exprResult ρ gl vl rt)
    (ihr : Expr.evalFuel n ctx rt r = exprResult ρ gr vr rt) :
    Expr.evalFuel (n + 1) ctx rt (.binary .boolAnd l r) =
      exprResult ρ (gl ++ Conditional.choose vl gr [])
        (.sel vl (if boolish vr then vr else .un .iszero (.un .iszero vr)) (.lit 0)) rt := by
  rw [Expr.evalFuel, ihl]
  simp only [bind_exprResult]
  by_cases fail : gl.any (fun g => g.eval ρ != 0) = true
  · simp only [exprResult, any_append, failCode_append, fail, Bool.true_or, ↓reduceIte]
  · have clean : gl.any (fun g => g.eval ρ != 0) = false := Bool.eq_false_iff.mpr fail
    have same : exprResult ρ (gl ++ Conditional.choose vl gr [])
        (.sel vl (if boolish vr then vr else .un .iszero (.un .iszero vr)) (.lit 0)) rt =
        exprResult ρ (Conditional.choose vl gr [])
        (.sel vl (if boolish vr then vr else .un .iszero (.un .iszero vr)) (.lit 0)) rt := by
      simp only [exprResult, any_append, failCode_append, clean, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]
    rw [same, Conditional.result_if]
    simp only [clean, Bool.false_eq_true, ↓reduceIte, bind, EvmCompiler.Simulation.Interaction.bind,
      Value.expectWord, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, wordTruthy,
      norm_lt (vl.eval_lt ρ)]
    by_cases hv : vl.eval ρ = 0
    · simp only [hv, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
        EvmCompiler.Simulation.Interaction.pure, exprResult, List.any_nil, WExpr.eval, boolWord]
      rfl
    · have hne : (!(vl.eval ρ == 0)) = true := by simp [hv]
      simp only [hv, hne, ↓reduceIte, ihr]
      unfold exprResult
      by_cases hgr : gr.any (fun g => g.eval ρ != 0) = true
      · simp only [hgr, ↓reduceIte]; rfl
      · simp only [hgr, Bool.false_eq_true, ↓reduceIte,
          EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure,
          eval_boolNorm ρ vr, wordTruthy, norm_lt (vr.eval_lt ρ)]

theorem eval_boolOr_sel {ρ : Val} {ctx : Context} {rt : Runtime} {l r : Expr} {gl gr : List WExpr}
    {vl vr : WExpr} (n : Nat)
    (ihl : Expr.evalFuel n ctx rt l = exprResult ρ gl vl rt)
    (ihr : Expr.evalFuel n ctx rt r = exprResult ρ gr vr rt) :
    Expr.evalFuel (n + 1) ctx rt (.binary .boolOr l r) =
      exprResult ρ (gl ++ Conditional.choose vl [] gr)
        (.sel vl (.lit 1) (if boolish vr then vr else .un .iszero (.un .iszero vr))) rt := by
  rw [Expr.evalFuel, ihl]
  simp only [bind_exprResult]
  by_cases fail : gl.any (fun g => g.eval ρ != 0) = true
  · simp only [exprResult, any_append, failCode_append, fail, Bool.true_or, ↓reduceIte]
  · have clean : gl.any (fun g => g.eval ρ != 0) = false := Bool.eq_false_iff.mpr fail
    have same : exprResult ρ (gl ++ Conditional.choose vl [] gr)
        (.sel vl (.lit 1) (if boolish vr then vr else .un .iszero (.un .iszero vr))) rt =
        exprResult ρ (Conditional.choose vl [] gr)
        (.sel vl (.lit 1) (if boolish vr then vr else .un .iszero (.un .iszero vr))) rt := by
      simp only [exprResult, any_append, failCode_append, clean, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]
    rw [same, Conditional.result_if]
    simp only [clean, Bool.false_eq_true, ↓reduceIte, bind, EvmCompiler.Simulation.Interaction.bind,
      Value.expectWord, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, wordTruthy,
      norm_lt (vl.eval_lt ρ)]
    by_cases hv : vl.eval ρ = 0
    · simp only [hv, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ihr]
      unfold exprResult
      by_cases hgr : gr.any (fun g => g.eval ρ != 0) = true
      · simp only [hgr, ↓reduceIte]; rfl
      · simp only [hgr, Bool.false_eq_true, ↓reduceIte,
          EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure,
          eval_boolNorm ρ vr, wordTruthy, norm_lt (vr.eval_lt ρ)]
    · have hne : (!(vl.eval ρ == 0)) = true := by simp [hv]
      simp only [hv, hne, ↓reduceIte, pure,
        EvmCompiler.Simulation.Interaction.pure, exprResult, List.any_nil, WExpr.eval, boolWord,
        wordSize]
      rfl

theorem normByte_idem (v : Nat) : normByte (normByte v) = normByte v := by
  simp [normByte, SolidCore.Solidity.Shared.Account.byte]

theorem normByte_comp : normByte ∘ normByte = normByte := by
  funext v
  exact normByte_idem v

theorem map_normByte_idem (bs : List Nat) : (bs.map normByte).map normByte = bs.map normByte := by
  simp only [List.map_map]
  congr 1
  funext v
  exact normByte_idem v

theorem keccakWord_lt (bs : List Byte) : keccakWord bs < wordSize := by
  simp only [keccakWord, bytesToWordBE, norm_mod]
  exact Nat.mod_lt _ (by decide)

/-- The shape of a nonempty `packedLits?`: a string literal first. -/
theorem packedLits_cons {w : List Nat} {t : List Ty} {e : Expr} {es : List Expr} {bs : List Byte}
    (h : packedLits? w t (e :: es) = some bs) :
    ∃ ws tys b rest, w = 0 :: ws ∧ t = .bytesCalldata :: tys ∧ e = .byteArray b ∧
      packedLits? ws tys es = some rest ∧ bs = b.map normByte ++ rest := by
  rcases w with _ | ⟨_ | w, ws⟩ <;> rcases t with _ | ⟨t, tys⟩
  all_goals first | (simp [packedLits?] at h; done) | skip
  cases t <;> cases e
  all_goals first | (simp [packedLits?] at h; done) | skip
  simp only [packedLits?, Option.map_eq_some_iff] at h
  obtain ⟨rest, hr, rfl⟩ := h
  exact ⟨_, _, _, rest, rfl, rfl, rfl, hr, rfl⟩

theorem packedLits_nil {w : List Nat} {t : List Ty} {bs : List Byte}
    (h : packedLits? w t [] = some bs) : w = [] ∧ t = [] ∧ bs = [] := by
  rcases w with _ | ⟨_ | w, ws⟩ <;> rcases t with _ | ⟨t, tys⟩
  all_goals first | (simp [packedLits?] at h; done) | skip
  simp only [packedLits?, Option.some.injEq] at h
  exact ⟨rfl, rfl, h.symm⟩

theorem packedLits_norm : ∀ {es : List Expr} {w : List Nat} {t : List Ty} {bs : List Byte},
    packedLits? w t es = some bs → bs.map normByte = bs
  | [], _, _, _, h => by
    obtain ⟨-, -, rfl⟩ := packedLits_nil h
    rfl
  | _ :: _, _, _, _, h => by
    obtain ⟨ws, tys, b, rest, -, -, -, hr, rfl⟩ := packedLits_cons h
    simp only [List.map_append, map_normByte_idem, packedLits_norm hr]

/-- SolidCore evaluates string literals as their bytes, in order. -/
theorem evalList_packedLits {ctx : Context} {rt : Runtime} :
    ∀ (es : List Expr) (w : List Nat) (t : List Ty) (bs : List Byte), packedLits? w t es = some bs →
      ∀ fuel, Expr.listEvalFuel es ≤ fuel →
      ∃ vs, Expr.evalListFuel fuel ctx rt es = .done (.ok (vs, rt)) ∧
        rt.materializeForValueUseList ctx vs = .ok vs ∧
        abiEncodePackedValues? w t vs = some bs
  | [], w, t, bs, h, fuel, hf => by
    obtain ⟨rfl, rfl, rfl⟩ := packedLits_nil h
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
    exact ⟨[], by simp [Expr.evalListFuel, pure, EvmCompiler.Simulation.Interaction.pure],
      rfl, rfl⟩
  | e :: es, w, t, bs, h, fuel, hf => by
    obtain ⟨ws, tys, b, rest, rfl, rfl, rfl, hr, rfl⟩ := packedLits_cons h
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 :=
      ⟨fuel - 1, by simp [Expr.listEvalFuel, Expr.orderFuel] at hf; omega⟩
    obtain ⟨vs, hv, hm, he⟩ := evalList_packedLits es ws tys rest hr n
      (by simp [Expr.listEvalFuel, Expr.orderFuel] at hf; omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
      ⟨n - 1, by simp [Expr.listEvalFuel, Expr.orderFuel] at hf; omega⟩
    refine ⟨.bytes (b.map normByte) :: vs, ?_, ?_, ?_⟩
    · rw [Expr.evalListFuel]
      simp only [Expr.evalFuel, bind, EvmCompiler.Simulation.Interaction.bind, pure,
        EvmCompiler.Simulation.Interaction.pure]
      rw [hv]
      rfl
    · simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse,
        Runtime.materializeForValueUseFuel, hm, bind, Except.bind]
    · simp [abiEncodePackedValues?, abiEncodePackedValue?, he, map_normByte_idem, normByte_idem,
        normByte_comp, bind, Option.bind]

theorem keccakLit_lt {e : Expr} {h : Nat} (he : keccakLit? e = some h) : h < wordSize := by
  unfold keccakLit? at he
  split at he
  · simp only [Option.some.injEq] at he
    subst he
    exact keccakWord_lt _
  · simp only [Option.map_eq_some_iff] at he
    obtain ⟨bs, -, rfl⟩ := he
    exact keccakWord_lt _
  · simp only [Option.some.injEq] at he
    subst he
    exact keccakWord_lt _
  · simp at he

/-- SolidCore evaluates `keccakLit?`'s expressions to the `bytes32` of their constant hash. -/
theorem eval_keccakLit {ctx : Context} {rt : Runtime} {e : Expr} {h : Nat}
    (he : keccakLit? e = some h) {fuel : Nat} (hf : Expr.orderFuel e < fuel) :
    Expr.evalFuel fuel ctx rt e = .done (.ok (.fixedBytes 32 h, rt)) := by
  unfold keccakLit? at he
  split at he
  · rename_i bs
    simp only [Option.some.injEq] at he
    subst he
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 2 := ⟨fuel - 2, by simp [Expr.orderFuel] at hf; omega⟩
    simp [Expr.evalFuel, Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel,
      Value.asBytes?, map_normByte_idem, normByte_idem, normByte_comp, bind,
      EvmCompiler.Simulation.Interaction.bind, pure,
      EvmCompiler.Simulation.Interaction.pure, liftM, monadLift, MonadLift.monadLift,
      SolI.ofExcept, Except.bind, wordBytes]
  · rename_i ws tys es
    simp only [Option.map_eq_some_iff] at he
    obtain ⟨bs, hbs, rfl⟩ := he
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 2 :=
      ⟨fuel - 2, by simp [Expr.orderFuel] at hf; omega⟩
    obtain ⟨vs, hv, hm, hen⟩ := evalList_packedLits (ctx := ctx) (rt := rt) es ws tys bs hbs n
      (by simp [Expr.orderFuel] at hf; omega)
    simp only [Expr.evalFuel]
    simp only [bind, EvmCompiler.Simulation.Interaction.bind, hv, pure,
      EvmCompiler.Simulation.Interaction.pure, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept,
      Except.bind, hm, hen]
    simp [Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, Value.asBytes?,
      packedLits_norm hbs, wordBytes]
  · rename_i sel
    simp only [Option.some.injEq] at he
    subst he
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 4 :=
      ⟨fuel - 4, by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega⟩
    simp [Expr.evalFuel, Expr.evalListFuel, Value.expectWord, normWord, Runtime.materializeForValueUseList,
      Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, abiEncodeValues?,
      Ty.listAbiHeadWords?, abiEncodeValuesAux?, Value.asBytes?, map_normByte_idem, normByte_idem,
      normByte_comp, bind, EvmCompiler.Simulation.Interaction.bind, pure,
      EvmCompiler.Simulation.Interaction.pure, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept,
      Except.bind, wordBytes, norm_mod, Nat.mod_mod]
  · simp at he

/-- `bnWord n e` is the value of a `bytesN` whose raw word is `e`: its top `n` bytes. -/
theorem eval_bnWord (ρ : Val) (n : Nat) (e : WExpr) :
    (bnWord n e).eval ρ = e.eval ρ / 2 ^ (8 * (32 - n)) := by
  have he := e.eval_lt ρ
  have hs : 8 * (32 - n) % wordSize = 8 * (32 - n) := Nat.mod_eq_of_lt (by
    simp only [wordSize]; omega)
  simp only [bnWord, WExpr.eval, BinOp.eval, hs]
  split
  · exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) he)
  · rename_i h
    have h256 : 8 * (32 - n) = 256 := by omega
    rw [h256]
    exact (Nat.div_eq_of_lt (by simpa [wordSize] using he)).symm

/-- SolidCore evaluates a signed-integer operand `intAtom` erases to the `Value.int` of its
word. -/
theorem eval_intAtom {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {e : Expr} {v : WExpr}
    (he : intAtom S e = some v) {fuel : Nat} (hf : Expr.orderFuel e < fuel) :
    Expr.evalFuel fuel ctx rt e = .done (.ok (.int (v.eval ρ), rt)) := by
  unfold intAtom at he
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  cases e with
  | intWord w =>
    simp only [Option.some.injEq] at he
    subst he
    simp [Expr.evalFuel, WExpr.eval, normWord, SolidCore.Solidity.Shared.norm, modulus_eq]
    rfl
  | var x =>
    have hl := hrel.ints x v he
    have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hl]
    simp [Expr.evalFuel, hbase, hl, Runtime.derefMemoryValue, pure,
      EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind, liftM,
      monadLift, MonadLift.monadLift, SolI.ofExcept, Except.bind]
  | _ => simp at he

/-- SolidCore evaluates a fixed-bytes operand `b32Atom` erases to the fixed-bytes value of its
word, at some width. -/
theorem eval_b32Atom {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {e : Expr} {v : WExpr}
    (he : b32Atom S e = some v) {fuel : Nat} (hf : Expr.orderFuel e < fuel) :
    ∃ sz, Expr.evalFuel fuel ctx rt e = .done (.ok (.fixedBytes sz (v.eval ρ), rt)) := by
  unfold b32Atom at he
  split at he
  · rename_i h hh
    simp only [Option.some.injEq] at he
    subst he
    rw [eval_keccakLit hh hf]
    exact ⟨32, by simp [WExpr.eval, Nat.mod_eq_of_lt (keccakLit_lt hh)]⟩
  · split at he
    · rename_i x _
      obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
      split at he
      · rename_i v' hv'
        simp only [Option.some.injEq] at he
        subst he
        have hl := hrel.b32s x v' hv'
        have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hl]
        exact ⟨32, by simp [Expr.evalFuel, hbase, hl, Runtime.derefMemoryValue, pure,
          EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind, liftM,
          monadLift, MonadLift.monadLift, SolI.ofExcept, Except.bind]⟩
      · obtain ⟨⟨m, w⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp he
        have hl := hrel.bns x m w hp
        have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hl]
        refine ⟨m, ?_⟩
        rw [eval_bnWord]
        simp [Expr.evalFuel, hbase, hl, Runtime.derefMemoryValue, pure,
          EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind, liftM,
          monadLift, MonadLift.monadLift, SolI.ofExcept, Except.bind]
    · simp at he

/-- SolidCore evaluates an operand `cmpAtom` erases to a fixed-bytes value or a word, whose word
is the operand's. -/
theorem eval_cmpAtom {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {e : Expr} {t : Bool} {v : WExpr}
    (he : cmpAtom S e = some (t, v)) {fuel : Nat} (hf : Expr.orderFuel e < fuel) :
    (∃ sz, Expr.evalFuel fuel ctx rt e = .done (.ok (.fixedBytes sz (v.eval ρ), rt))) ∨
      Expr.evalFuel fuel ctx rt e = .done (.ok (.word (v.eval ρ), rt)) := by
  unfold cmpAtom at he
  split at he
  · rename_i v' hv'
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    exact .inl (eval_b32Atom hrel hv' hf)
  · split at he
    · rename_i c _
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
      right
      have := eval_atom hrel (x := .word c) (v := .lit c) rfl n
      rw [this]
      rfl
    · simp at he

theorem ite01_mod (c : Prop) [Decidable c] : ((if c then 1 else 0 : Nat) % wordSize) = if c then 1 else 0 := by
  split <;> exact Nat.mod_eq_of_lt (by decide)

/-- SolidCore compares two fixed-bytes values, or one and a word, as their words. -/
theorem apply_b32 {op : BinaryOp} (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .gt) {a b : Nat}
    {A B : Value} (hA : (∃ sz, A = .fixedBytes sz a) ∨ A = .word a)
    (hB : (∃ sz, B = .fixedBytes sz b) ∨ B = .word b) :
    BinaryOp.apply true op A B = BinaryOp.apply true op (.word a) (.word b) := by
  rcases hA with ⟨sa, rfl⟩ | rfl <;> rcases hB with ⟨sb, rfl⟩ | rfl <;>
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.preservesFixedBytesWidth, bind, Except.bind,
      Functor.map, Except.map]

/-- SolidCore evaluates a comparison `b32Cmp` erases to its word. -/
theorem eval_b32Cmp {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {op : BinaryOp} {l r : Expr} {v : WExpr}
    (hb : b32Cmp S op l r = some v) {n : Nat} (hf : Expr.orderFuel (.binary op l r) < n + 1) :
    Expr.evalFuel (n + 1) ctx rt (.binary op l r) = exprResult ρ [] v rt := by
  unfold b32Cmp at hb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨⟨tl, vl⟩, hvl, ⟨tr, vr⟩, hvr, hb⟩ := hb
  have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
  have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
  have hal := vl.eval_lt ρ
  have har := vr.eval_lt ρ
  have hgen : ∀ A B : Value,
      ((∃ sz, A = .fixedBytes sz (vl.eval ρ)) ∨ A = .word (vl.eval ρ)) →
      ((∃ sz, B = .fixedBytes sz (vr.eval ρ)) ∨ B = .word (vr.eval ρ)) →
      Expr.evalFuel n ctx rt l = .done (.ok (A, rt)) →
      Expr.evalFuel n ctx rt r = .done (.ok (B, rt)) →
      Expr.evalFuel (n + 1) ctx rt (.binary op l r) = exprResult ρ [] v rt := by
    intro A B hA hB ihl ihr
    split at hb
    · simp at hb
    cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;>
      simp only [Expr.evalFuel, ihr, ihl, hrel.checked, pure, EvmCompiler.Simulation.Interaction.pure,
        bind, EvmCompiler.Simulation.Interaction.bind]
    all_goals rw [apply_b32 (by simp) hA hB]
    all_goals simp only [apply_eq _ _ hal har, apply_ne _ _ hal har, apply_lt _ _ hal har,
      apply_gt _ _ hal har]
    all_goals by_cases h : vl.eval ρ = vr.eval ρ <;>
      simp [exprResult, WExpr.eval, BinOp.eval, UnOp.eval, liftM, monadLift, MonadLift.monadLift,
        SolI.ofExcept, h, ite01_mod]
  rcases eval_cmpAtom hrel hvl hfl with ⟨sl, ihl⟩ | ihl <;>
  rcases eval_cmpAtom hrel hvr hfr with ⟨sr, ihr⟩ | ihr
  · exact hgen _ _ (.inl ⟨sl, rfl⟩) (.inl ⟨sr, rfl⟩) ihl ihr
  · exact hgen _ _ (.inl ⟨sl, rfl⟩) (.inr rfl) ihl ihr
  · exact hgen _ _ (.inr rfl) (.inl ⟨sr, rfl⟩) ihl ihr
  · exact hgen _ _ (.inr rfl) (.inr rfl) ihl ihr

theorem eval_erase (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime)
    (S : SymState) (hrel : ExprRel ρ fields ctx rt S) (e : Expr) :
    ∀ (gs : List WExpr) (v : WExpr) (fuel : Nat), eraseExpr fields S e = some (gs, v) →
      Expr.orderFuel e < fuel → Expr.evalFuel fuel ctx rt e = exprResult ρ gs v rt := by
  intro gs v fuel h hf
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  cases e with
  | word w =>
    simp only [eraseExpr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact eval_atom hrel rfl n
  | var x =>
    simp only [eraseExpr, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact eval_atom hrel (x := .var x) he n
  | castOp k b e =>
    cases k
    case uintCleanup =>
      cases he : eraseExpr fields S e with
      | none => simp [eraseExpr, he] at h
      | some p =>
      obtain ⟨gs0, v0⟩ := p
      have ih := eval_erase ρ fields ctx rt S hrel e gs0 v0 n he
        (by simp [Expr.orderFuel] at hf; omega)
      have hv0 := v0.eval_lt ρ
      by_cases hb : b = 256
      · subst hb
        simp only [eraseExpr, he, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Expr.evalFuel, ih, hrel.checked]
        refine exprResult_bind ?_
        simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
          MonadLift.monadLift, uintCleanup_256 _ hv0, SolI.ofExcept]
        rfl
      · by_cases hb2 : 0 < b ∧ b < 256
        · simp only [eraseExpr, he, Option.bind_eq_bind, Option.bind_some, hb, hb2, and_self,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Expr.evalFuel, ih, hrel.checked]
          unfold exprResult
          simp only [any_append, failCode_append, List.any_cons, List.any_nil, Bool.or_false]
          by_cases hg : gs0.any (fun g => g.eval ρ != 0) = true
          · simp only [hg, Bool.true_or, ↓reduceIte]
            rfl
          · simp only [hg, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
              MonadLift.monadLift, uintCleanup_lt _ _ hv0 hb2.1 (by omega), SolI.ofExcept]
            have hpos := Nat.two_pow_pos b
            have hm : (2 ^ b - 1) % wordSize = 2 ^ b - 1 :=
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hpos (by decide))
                (Nat.pow_le_pow_right (by decide) (by omega)))
            by_cases hc : v0.eval ρ < 2 ^ b
            · have hc' : ¬ 2 ^ b - 1 < v0.eval ρ := by omega
              simp [hc, WExpr.eval, BinOp.eval, hm, hc']
              try rfl
            · have hc' : 2 ^ b - 1 < v0.eval ρ := by omega
              simp [hc, WExpr.eval, BinOp.eval, hm, hc']
              try rfl
        · simp [eraseExpr, he, hb, hb2] at h
    case uintCast =>
      cases hh : hashPair? S b e with
      | some v' =>
        obtain ⟨rfl, x, y, vx, vy, rfl, hx, hy, rfl⟩ := hashPair?_spec hh
        simp only [eraseExpr, hh, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hn : 5 ≤ n := by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
        have := eval_hash_pair ρ hrel.hash (k + 2) (k + 1) k rfl rfl ctx rt x y [] [] vx vy
          (eval_atom hrel hx (k + 1)) (eval_atom hrel hy k)
        simpa using this
      | none =>
      cases he : eraseExpr fields S e with
      | none =>
        cases hb32 : b32Atom S e with
        | none =>
          cases hint : intAtom S e with
          | none => simp [eraseExpr, hh, he, hb32, hint] at h
          | some v0 =>
          have hev := eval_intAtom hrel hint (fuel := n) (by simp [Expr.orderFuel] at hf; omega)
          have hv0 := v0.eval_lt ρ
          by_cases hb : b = 256
          · subst hb
            simp only [eraseExpr, hh, he, hb32, hint, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Expr.evalFuel, hev, exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte,
              bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
              uintCast_int _ _ hv0 (by decide) (Nat.le_refl _), Nat.mod_eq_of_lt hv0, SolI.ofExcept]
            rfl
          · by_cases hb2 : 0 < b ∧ b < 256
            · simp only [eraseExpr, hh, he, hb32, hint, hb, hb2, and_self, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Expr.evalFuel, hev, exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte,
                bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
                uintCast_int _ _ hv0 hb2.1 (by omega), SolI.ofExcept,
                eval_and_pow ρ v0 (show b ≤ 256 by omega)]
              rfl
            · simp [eraseExpr, hh, he, hb32, hint, hb, hb2] at h
        | some v0 =>
        obtain ⟨sz, hev⟩ := eval_b32Atom hrel hb32 (fuel := n) (by simp [Expr.orderFuel] at hf; omega)
        have hv0 := v0.eval_lt ρ
        by_cases hb : b = 256
        · subst hb
          simp only [eraseExpr, hh, he, hb32, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Expr.evalFuel, hev, exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte,
            bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
            uintCast_fixedBytes _ _ _ hv0 (by decide) (Nat.le_refl _), Nat.mod_eq_of_lt hv0,
            SolI.ofExcept]
          rfl
        · by_cases hb2 : 0 < b ∧ b < 256
          · simp only [eraseExpr, hh, he, hb32, hb, hb2, and_self, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Expr.evalFuel, hev, exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte,
              bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
              uintCast_fixedBytes _ _ _ hv0 hb2.1 (by omega), SolI.ofExcept,
              eval_and_pow ρ v0 (show b ≤ 256 by omega)]
            rfl
          · simp [eraseExpr, hh, he, hb32, hb, hb2] at h
      | some p =>
      obtain ⟨gs0, v0⟩ := p
      have ih := eval_erase ρ fields ctx rt S hrel e gs0 v0 n he
        (by simp [Expr.orderFuel] at hf; omega)
      have hv0 := v0.eval_lt ρ
      by_cases hb : b = 256
      · subst hb
        simp only [eraseExpr, hh, he, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Expr.evalFuel, ih]
        refine exprResult_bind ?_
        simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
          MonadLift.monadLift, uintCast_word _ _ hv0 (by decide) (Nat.le_refl _),
          Nat.mod_eq_of_lt hv0, SolI.ofExcept]
        rfl
      · by_cases hb2 : 0 < b ∧ b < 256
        · simp only [eraseExpr, hh, he, Option.bind_eq_bind, Option.bind_some, hb, hb2, and_self,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Expr.evalFuel, ih]
          refine exprResult_bind ?_
          simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
            MonadLift.monadLift, uintCast_word _ _ hv0 hb2.1 (by omega), SolI.ofExcept,
            eval_and_pow ρ v0 (show b ≤ 256 by omega)]
          rfl
        · simp [eraseExpr, hh, he, hb, hb2] at h
    all_goals simp [eraseExpr] at h
  | binary op l r =>
    cases hb : b32Cmp S op l r with
    | some v' =>
      have hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .gt := by
        cases op <;> simp [b32Cmp, Option.bind_eq_some_iff] at hb ⊢
      rcases hop with rfl | rfl | rfl | rfl <;>
      · simp only [eraseExpr, hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact eval_b32Cmp hrel hb hf
    | none =>
    by_cases hdiv : op = .div
    · subst hdiv
      cases hl : eraseExpr fields S l with
      | none => simp [eraseExpr, hl] at h
      | some pl =>
      cases hr : eraseExpr fields S r with
      | none => simp [eraseExpr, hl, hr] at h
      | some pr =>
      obtain ⟨gl, vl⟩ := pl
      obtain ⟨gr, vr⟩ := pr
      simp only [eraseExpr, hl, hr, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i k
        split at h
        · simp at h
        · rename_i hk0
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
          have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
          have ihl := eval_erase ρ fields ctx rt S hrel l gl vl n hl hfl
          have ihr := eval_erase ρ fields ctx rt S hrel r [] (.lit k) n hr hfr
          have hal := vl.eval_lt ρ
          have hk : k % wordSize < wordSize := Nat.mod_lt _ (by decide)
          have hq : vl.eval ρ / (k % wordSize) < wordSize :=
            Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hal
          simp only [Expr.evalFuel, ihr, bind_exprResult, hrel.checked]
          unfold exprResult
          simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, ihl, bind_exprResult]
          by_cases hgl : gl.any (fun g => g.eval ρ != 0) = true
          · simp [hgl]
          · simp only [hgl, Bool.false_eq_true, ↓reduceIte]
            simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
              EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
              WExpr.eval, apply_div _ _ hal hk hk0, SolI.ofExcept, BinOp.eval, hk0, if_false,
              Nat.mod_eq_of_lt hq]
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
        have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
        have ihl := eval_erase ρ fields ctx rt S hrel l gl vl n hl hfl
        have ihr := eval_erase ρ fields ctx rt S hrel r gr vr n hr hfr
        have hal := vl.eval_lt ρ
        have har := vr.eval_lt ρ
        simp only [Expr.evalFuel, ihr, bind_exprResult, hrel.checked]
        unfold exprResult
        by_cases hgr : gr.any (fun g => g.eval ρ != 0) = true
        · simp [hgr]
        · simp only [hgr, Bool.false_eq_true, ↓reduceIte, ihl, bind_exprResult]
          by_cases hgl : gl.any (fun g => g.eval ρ != 0) = true
          · simp [hgl, hgr]
          · simp only [hgl, Bool.false_eq_true, ↓reduceIte]
            by_cases hb : vr.eval ρ = 0
            · simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
                EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift, hb,
                apply_div_zero _ hal, SolI.ofExcept]
              simp [hgl, hgr, divGuard, WExpr.eval, BinOp.eval, hb]
            · have hq : vl.eval ρ / vr.eval ρ < wordSize :=
                Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hal
              simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
                EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
                apply_div _ _ hal har hb, SolI.ofExcept]
              simp [hgl, hgr, divGuard, WExpr.eval, BinOp.eval, hb, Nat.mod_eq_of_lt hq]
    by_cases hmod : op = .mod
    · subst hmod
      cases hl : eraseExpr fields S l with
      | none => simp [eraseExpr, hl] at h
      | some pl =>
      cases hr : eraseExpr fields S r with
      | none => simp [eraseExpr, hl, hr] at h
      | some pr =>
      obtain ⟨gl, vl⟩ := pl
      obtain ⟨gr, vr⟩ := pr
      simp only [eraseExpr, hl, hr, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i k
        split at h
        · simp at h
        · rename_i hk0
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
          have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
          have ihl := eval_erase ρ fields ctx rt S hrel l gl vl n hl hfl
          have ihr := eval_erase ρ fields ctx rt S hrel r [] (.lit k) n hr hfr
          have hal := vl.eval_lt ρ
          have hk : k % wordSize < wordSize := Nat.mod_lt _ (by decide)
          have hq : vl.eval ρ % (k % wordSize) < wordSize :=
            Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)) hk
          simp only [Expr.evalFuel, ihr, bind_exprResult, hrel.checked]
          unfold exprResult
          simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, ihl, bind_exprResult]
          by_cases hgl : gl.any (fun g => g.eval ρ != 0) = true
          · simp [hgl]
          · simp only [hgl, Bool.false_eq_true, ↓reduceIte]
            simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
              EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
              WExpr.eval, apply_mod _ _ hal hk hk0, SolI.ofExcept, BinOp.eval, hk0, if_false,
              Nat.mod_eq_of_lt hq]
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
        have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
        have ihl := eval_erase ρ fields ctx rt S hrel l gl vl n hl hfl
        have ihr := eval_erase ρ fields ctx rt S hrel r gr vr n hr hfr
        have hal := vl.eval_lt ρ
        have har := vr.eval_lt ρ
        simp only [Expr.evalFuel, ihr, bind_exprResult, hrel.checked]
        unfold exprResult
        by_cases hgr : gr.any (fun g => g.eval ρ != 0) = true
        · simp [hgr]
        · simp only [hgr, Bool.false_eq_true, ↓reduceIte, ihl, bind_exprResult]
          by_cases hgl : gl.any (fun g => g.eval ρ != 0) = true
          · simp [hgl, hgr]
          · simp only [hgl, Bool.false_eq_true, ↓reduceIte]
            by_cases hb : vr.eval ρ = 0
            · simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
                EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift, hb,
                apply_mod_zero _ hal, SolI.ofExcept]
              simp [hgl, hgr, divGuard, WExpr.eval, BinOp.eval, hb]
            · have hq : vl.eval ρ % vr.eval ρ < wordSize :=
                Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)) har
              simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
                EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
                apply_mod _ _ hal har hb, SolI.ofExcept]
              simp [hgl, hgr, divGuard, WExpr.eval, BinOp.eval, hb, Nat.mod_eq_of_lt hq]
    cases hl : eraseExpr fields S l with
    | none => cases op <;> first | exact absurd rfl hdiv | exact absurd rfl hmod | simp [eraseExpr, hl, hb, binOf, negOf] at h
    | some pl =>
    cases hr : eraseExpr fields S r with
    | none => cases op <;> first | exact absurd rfl hdiv | exact absurd rfl hmod | simp [eraseExpr, hl, hr, hb, binOf, negOf] at h
    | some pr =>
    obtain ⟨gl, vl⟩ := pl
    obtain ⟨gr, vr⟩ := pr
    have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
    have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
    have ihl := eval_erase ρ fields ctx rt S hrel l gl vl n hl hfl
    have ihr := eval_erase ρ fields ctx rt S hrel r gr vr n hr hfr
    have hal := vl.eval_lt ρ
    have har := vr.eval_lt ρ
    cases op
    case div => exact absurd rfl hdiv
    case mod => exact absurd rfl hmod
    case boolAnd =>
      simp only [eraseExpr, hl, hr, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact eval_boolAnd n ihl ihr hc.1.1 hc.1.2 hc.2
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact eval_boolAnd_sel n ihl ihr
    case boolOr =>
      simp only [eraseExpr, hl, hr, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact eval_boolOr n ihl ihr hc.1.1 hc.1.2 hc.2
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact eval_boolOr_sel n ihl ihr
    all_goals simp only [eraseExpr, hl, hr, hb, binOf, negOf, overflow, Option.bind_eq_bind,
      Option.bind_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, Option.bind_none] at h
    all_goals first
      | (simp at h; done)
      | skip
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      simp only [Expr.evalFuel, ihr, bind_exprResult, hrel.checked]
      unfold exprResult
      by_cases hgr : gr.any (fun g => g.eval ρ != 0) = true
      · simp [hgr, any_append]
      · simp only [hgr, Bool.false_eq_true, ↓reduceIte, ihl, bind_exprResult]
        by_cases hgl : gl.any (fun g => g.eval ρ != 0) = true
        · simp [hgl, hgr, any_append]
        · simp only [hgl, Bool.false_eq_true, ↓reduceIte]
          simp only [any_append, ordered_any, hgl, hgr, Bool.false_or, List.any_cons, List.any_nil,
            Bool.or_false, guard_add, guard_sub, guard_mul]
          simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
            EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
            apply_add _ _ hal har, apply_sub _ _ hal har, apply_mul _ _ hal har, apply_lt _ _ hal har,
            apply_gt _ _ hal har, apply_eq _ _ hal har, apply_bitAnd _ _ hal har,
            apply_bitOr _ _ hal har, apply_bitXor _ _ hal har, apply_ge _ _ hal har,
            apply_le _ _ hal har, apply_ne _ _ hal har, apply_shl _ _ hal har, apply_shr _ _ hal har]
          split <;> simp_all [SolI.ofExcept, WExpr.eval, BinOp.eval, UnOp.eval, Nat.mod_mod]
          all_goals first
            | exact add_wrap_lt hal har (by assumption)
            | exact add_nowrap_le (by assumption)
            | (have := add_wrap_lt hal har (by assumption); omega)
            | (split <;> simp_all <;> first | omega | (have := add_wrap_lt hal har (by assumption); omega))
            | (split <;> simp_all <;> omega)
            | (split <;> simp_all)
            | (symm; exact Nat.mod_eq_of_lt (by
                split
                · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hal
                · decide))
  | ternary c t e =>
    simp only [eraseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨gc, vc⟩, hc, ⟨gt, vt⟩, ht, ⟨ge, ve⟩, he, rfl, rfl⟩ := h
    simp only [Expr.orderFuel] at hf
    exact Conditional.eval_choice_expr n
      (eval_erase ρ fields ctx rt S hrel c gc vc n hc (by omega))
      (eval_erase ρ fields ctx rt S hrel t gt vt n ht (by omega))
      (eval_erase ρ fields ctx rt S hrel e ge ve n he (by omega))
  | addMod l r m =>
    simp only [eraseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨gm, vm⟩, hm, ⟨gr, vr⟩, hr, ⟨gl, vl⟩, hl, h⟩ := h
    cases vl <;> cases vr <;> cases vm <;> simp only [reduceCtorEq] at h
    rename_i a b k
    have hfm : Expr.orderFuel m < n := by simp [Expr.orderFuel] at hf; omega
    have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
    have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
    have ihm := eval_erase ρ fields ctx rt S hrel m gm (.lit k) n hm hfm
    have ihr := eval_erase ρ fields ctx rt S hrel r gr (.lit b) n hr hfr
    have ihl := eval_erase ρ fields ctx rt S hrel l gl (.lit a) n hl hfl
    have ha : a % wordSize < wordSize := Nat.mod_lt _ (by decide)
    have hb' : b % wordSize < wordSize := Nat.mod_lt _ (by decide)
    have hk : k % wordSize < wordSize := Nat.mod_lt _ (by decide)
    by_cases hk0 : k % wordSize = 0
    · simp only [hk0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Expr.evalFuel, ihm, bind_exprResult]
      unfold exprResult
      by_cases hgm : gm.any (fun g => g.eval ρ != 0) = true
      · simp [hgm]
      · have hfc : failCode ρ (gm ++ [divGuard (.lit 0)]) = 0x12 := by
          simp [failCode_append, hgm, failCode, divGuard, WExpr.eval, BinOp.eval, codeOf]
        have hcz : checkedAddMod 0 0 0 = .error (.panic 0x12) := by
          simp [checkedAddMod, wordEq, SolidCore.Solidity.Shared.norm, modulus_eq, RevertData.divByZero]
        have hn0 : SolidCore.Solidity.Shared.norm 0 = 0 := norm_lt (by decide)
        rw [hfc]
        simp [hgm, any_append, divGuard, WExpr.eval, BinOp.eval, hk0, Value.expectWord,
          hn0, hcz, bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
          SolI.ofExcept, Except.bind, wordSize]
    · simp only [hk0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hres : (a % wordSize + b % wordSize) % (k % wordSize) < wordSize :=
        Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)) hk
      have hweq : wordEq (k % wordSize) 0 = false := by
        simp [wordEq, SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hk, hk0]
      simp only [Expr.evalFuel, ihm, bind_exprResult]
      unfold exprResult
      by_cases hgm : gm.any (fun g => g.eval ρ != 0) = true
      · simp [hgm]
      · simp only [hgm, Bool.false_eq_true, ↓reduceIte, WExpr.eval, Value.expectWord,
          norm_lt hk, checkedAddMod, hweq, bind, EvmCompiler.Simulation.Interaction.bind, liftM,
          monadLift, MonadLift.monadLift, SolI.ofExcept, Except.bind]
        rw [ihr]
        by_cases hgr : gr.any (fun g => g.eval ρ != 0) = true
        · simp [exprResult, hgm, hgr, any_append, failCode_append,
            EvmCompiler.Simulation.Interaction.bind]
        · simp only [exprResult, hgr, Bool.false_eq_true, ↓reduceIte,
            EvmCompiler.Simulation.Interaction.bind]
          rw [ihl]
          by_cases hgl : gl.any (fun g => g.eval ρ != 0) = true
          · simp [exprResult, hgm, hgr, hgl, any_append, failCode_append,
              EvmCompiler.Simulation.Interaction.bind]
          · simp only [exprResult, hgl, Bool.false_eq_true, ↓reduceIte,
              EvmCompiler.Simulation.Interaction.bind, any_append, hgm, hgr, Bool.false_or,
              WExpr.eval, Value.expectWord, norm_lt ha, norm_lt hb', norm_lt hk, checkedAddMod,
              hweq, addmodWord_eq _ _ _ ha hb' hk hk0, Nat.mod_eq_of_lt hres, SolI.ofExcept, pure,
              EvmCompiler.Simulation.Interaction.pure]
  | mulMod l r m =>
    simp only [eraseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨gm, vm⟩, hm, ⟨gr, vr⟩, hr, ⟨gl, vl⟩, hl, h⟩ := h
    cases vl <;> cases vr <;> cases vm <;> simp only [reduceCtorEq] at h
    rename_i a b k
    have hfm : Expr.orderFuel m < n := by simp [Expr.orderFuel] at hf; omega
    have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
    have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
    have ihm := eval_erase ρ fields ctx rt S hrel m gm (.lit k) n hm hfm
    have ihr := eval_erase ρ fields ctx rt S hrel r gr (.lit b) n hr hfr
    have ihl := eval_erase ρ fields ctx rt S hrel l gl (.lit a) n hl hfl
    have ha : a % wordSize < wordSize := Nat.mod_lt _ (by decide)
    have hb' : b % wordSize < wordSize := Nat.mod_lt _ (by decide)
    have hk : k % wordSize < wordSize := Nat.mod_lt _ (by decide)
    by_cases hk0 : k % wordSize = 0
    · simp only [hk0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Expr.evalFuel, ihm, bind_exprResult]
      unfold exprResult
      by_cases hgm : gm.any (fun g => g.eval ρ != 0) = true
      · simp [hgm]
      · have hfc : failCode ρ (gm ++ [divGuard (.lit 0)]) = 0x12 := by
          simp [failCode_append, hgm, failCode, divGuard, WExpr.eval, BinOp.eval, codeOf]
        have hcz : checkedMulMod 0 0 0 = .error (.panic 0x12) := by
          simp [checkedMulMod, wordEq, SolidCore.Solidity.Shared.norm, modulus_eq, RevertData.divByZero]
        have hn0 : SolidCore.Solidity.Shared.norm 0 = 0 := norm_lt (by decide)
        rw [hfc]
        simp [hgm, any_append, divGuard, WExpr.eval, BinOp.eval, hk0, Value.expectWord,
          hn0, hcz, bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
          SolI.ofExcept, Except.bind, wordSize]
    · simp only [hk0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hres : (a % wordSize * (b % wordSize)) % (k % wordSize) < wordSize :=
        Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)) hk
      have hweq : wordEq (k % wordSize) 0 = false := by
        simp [wordEq, SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hk, hk0]
      simp only [Expr.evalFuel, ihm, bind_exprResult]
      unfold exprResult
      by_cases hgm : gm.any (fun g => g.eval ρ != 0) = true
      · simp [hgm]
      · simp only [hgm, Bool.false_eq_true, ↓reduceIte, WExpr.eval, Value.expectWord,
          norm_lt hk, checkedMulMod, hweq, bind, EvmCompiler.Simulation.Interaction.bind, liftM,
          monadLift, MonadLift.monadLift, SolI.ofExcept, Except.bind]
        rw [ihr]
        by_cases hgr : gr.any (fun g => g.eval ρ != 0) = true
        · simp [exprResult, hgm, hgr, any_append, failCode_append,
            EvmCompiler.Simulation.Interaction.bind]
        · simp only [exprResult, hgr, Bool.false_eq_true, ↓reduceIte,
            EvmCompiler.Simulation.Interaction.bind]
          rw [ihl]
          by_cases hgl : gl.any (fun g => g.eval ρ != 0) = true
          · simp [exprResult, hgm, hgr, hgl, any_append, failCode_append,
              EvmCompiler.Simulation.Interaction.bind]
          · simp only [exprResult, hgl, Bool.false_eq_true, ↓reduceIte,
              EvmCompiler.Simulation.Interaction.bind, any_append, hgm, hgr, Bool.false_or,
              WExpr.eval, Value.expectWord, norm_lt ha, norm_lt hb', norm_lt hk, checkedMulMod,
              hweq, mulmodWord_eq _ _ _ ha hb' hk hk0, Nat.mod_eq_of_lt hres, SolI.ofExcept, pure,
              EvmCompiler.Simulation.Interaction.pure]
  | unary op e =>
    cases op
    case logicalNot =>
      cases he : eraseExpr fields S e with
      | none => simp [eraseExpr, he] at h
      | some p =>
      obtain ⟨gs0, v0⟩ := p
      simp only [eraseExpr, he, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := eval_erase ρ fields ctx rt S hrel e gs0 v0 n he
        (by simp [Expr.orderFuel] at hf; omega)
      simp only [Expr.evalFuel, ih, hrel.checked]
      refine exprResult_bind ?_
      simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
        MonadLift.monadLift, apply_not _ (v0.eval_lt ρ), SolI.ofExcept, pure,
        EvmCompiler.Simulation.Interaction.pure, WExpr.eval, UnOp.eval]
      split <;> rfl
    case bitNot =>
      cases he : eraseExpr fields S e with
      | none => simp [eraseExpr, he] at h
      | some p =>
      obtain ⟨gs0, v0⟩ := p
      simp only [eraseExpr, he, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := eval_erase ρ fields ctx rt S hrel e gs0 v0 n he
        (by simp [Expr.orderFuel] at hf; omega)
      have hv0 := v0.eval_lt ρ
      have hsub : wordSize - 1 - v0.eval ρ < wordSize := by omega
      simp only [Expr.evalFuel, ih, hrel.checked]
      refine exprResult_bind ?_
      simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
        MonadLift.monadLift, apply_bitNot _ hv0, SolI.ofExcept, pure,
        EvmCompiler.Simulation.Interaction.pure, WExpr.eval, UnOp.eval, Nat.mod_eq_of_lt hsub]
    all_goals simp [eraseExpr] at h
  | caller =>
    simp only [eraseExpr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact eval_atom hrel rfl n
  | storageRead m x idx =>
    cases m
    case element =>
      match idx, h with
      | [i], h =>
        cases hk : mapOf? fields x with
        | some k =>
          simp only [eraseExpr, hk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨⟨gs0, v0⟩, hi, rfl, rfl⟩ := h
          have ih := eval_erase ρ fields ctx rt S hrel i gs0 v0 n hi
            (by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega)
          simp only [Expr.evalFuel, ih]
          refine exprResult_bind ?_
          obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
          rw [loadIndex_map hrel hk (v0.eval_lt ρ), Writes.eval_read hrel.ok]
          simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot]
          rfl
        | none =>
          cases hk' : boolMapOf? fields x with
          | some k =>
            simp only [eraseExpr, hk, hk', Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨gs0, v0⟩, hi, rfl, rfl⟩ := h
            have ih := eval_erase ρ fields ctx rt S hrel i gs0 v0 n hi
              (by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega)
            simp only [Expr.evalFuel, ih]
            refine exprResult_bind ?_
            obtain ⟨f, hf, rfl⟩ := boolMapOf?_spec hrel.fields hk'
            rw [loadIndex_boolMap hrel hk' (v0.eval_lt ρ), boolOfWord_eval, Writes.eval_read hrel.ok]
            simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot]
            rfl
          | none =>
            simp only [eraseExpr, hk, hk', Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨k, len⟩, ha, ⟨gs0, v0⟩, hi, j, hj, h⟩ := h
            split at h
            · rename_i hc
              obtain ⟨rfl, hjl⟩ := hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain rfl : v0 = .lit j := by
                cases v0 <;> simp only [litOf?, Option.some.injEq, reduceCtorEq] at hj
                exact congrArg WExpr.lit hj
              have ih := eval_erase ρ fields ctx rt S hrel i [] (.lit j) n hi
                (by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega)
              simp only [Expr.evalFuel, ih]
              refine exprResult_bind ?_
              obtain ⟨f, hf, rfl⟩ := arrOf?_spec hrel.fields ha
              have hfit : f.slot + len ≤ wordSize := hf.fits
              have hsum : f.slot + j < wordSize :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjl _) hfit
              have hjw : j < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_left j f.slot) hsum
              have hl : (WExpr.lit j).eval ρ = j := Nat.mod_eq_of_lt hjw
              rw [hl, loadIndex_arr hrel ha hjl, Writes.eval_read hrel.ok]
              simp only [WExpr.eval, Nat.mod_eq_of_lt hsum]
              rfl
            · simp at h
    case load =>
      match idx, h with
      | [i], h =>
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 :=
          ⟨n - 2, by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega⟩
        have hfi : Expr.orderFuel i < m + 1 := by
          simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega
        cases hk : mapOf? fields x with
        | some k =>
          simp only [eraseExpr, hk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨⟨gs0, v0⟩, hi, rfl, rfl⟩ := h
          have ih := eval_erase ρ fields ctx rt S hrel i gs0 v0 (m + 1) hi hfi
          simp only [Expr.evalFuel, evalList_one m ih]
          unfold exprResult
          split
          · rfl
          · obtain ⟨f, hf', rfl⟩ := mapOf?_spec hrel.fields hk
            simp only [bind_done_ok', List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, Runtime.loadStoragePath, loadPath_map hrel hk (v0.eval_lt ρ),
              Writes.eval_read hrel.ok]
            simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf'.slot]
            rfl
        | none =>
          simp only [eraseExpr, hk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨k, hk', ⟨gs0, v0⟩, hi, rfl, rfl⟩ := h
          have ih := eval_erase ρ fields ctx rt S hrel i gs0 v0 (m + 1) hi hfi
          simp only [Expr.evalFuel, evalList_one m ih]
          unfold exprResult
          split
          · rfl
          · obtain ⟨f, hf', rfl⟩ := boolMapOf?_spec hrel.fields hk'
            simp only [bind_done_ok', List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, Runtime.loadStoragePath, loadPath_boolMap hrel hk' (v0.eval_lt ρ),
              boolOfWord_eval, Writes.eval_read hrel.ok]
            simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf'.slot]
            rfl
      | [i1, i2], h =>
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 :=
          ⟨n - 3, by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega⟩
        simp only [eraseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨k, hk, ⟨g1, v1⟩, h1, ⟨g2, v2⟩, h2, rfl, rfl⟩ := h
        have ih1 := eval_erase ρ fields ctx rt S hrel i1 g1 v1 (m + 2) h1
          (by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega)
        have ih2 := eval_erase ρ fields ctx rt S hrel i2 g2 v2 (m + 1) h2
          (by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega)
        simp only [Expr.evalFuel, evalList_two m ih1 ih2]
        unfold exprResult
        split
        · rfl
        · obtain ⟨f, hf', rfl⟩ := map2Of?_spec hrel.fields hk
          simp only [bind_done_ok', List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, Runtime.loadStoragePath,
            loadPath_map2 hrel hk (v1.eval_lt ρ) (v2.eval_lt ρ), Writes.eval_read hrel.ok]
          simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf'.slot,
            Nat.mod_eq_of_lt (solHash_lt _ _)]
          rfl
      | [], h => simp [eraseExpr] at h
      | _ :: _ :: _ :: _, h => simp [eraseExpr] at h
    all_goals
      cases idx <;> simp only [eraseExpr] at h
    all_goals first
      | (simp at h; done)
      | skip
    all_goals
      cases hk : fieldOf? fields x with
      | some p =>
        obtain ⟨k, off, bytes⟩ := p
        simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨f, hfx, rfl, rfl, rfl⟩ := fieldOf?_spec hrel.fields hk
        have hsl := slot_read hrel hfx.slot
        have hw : rt.state.loadSlot f.slot < wordSize := by
          rw [hsl]; exact WExpr.eval_lt _ _
        simp only [Expr.evalFuel, loadHeader_field hfx hw, load_field hfx hw, bind,
          EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept,
          exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte, hsl,
          readField_eval ρ _ hfx.fits hfx.bytes]
        try rfl
      | none =>
        cases hk' : addrFieldOf? fields x with
        | some p =>
          obtain ⟨k, off⟩ := p
          simp only [hk, hk', Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨f, hfx, rfl, rfl⟩ := addrFieldOf?_spec hrel.fields hk'
          have hsl := slot_read hrel hfx.slot
          have hw : rt.state.loadSlot f.slot < wordSize := by
            rw [hsl]; exact WExpr.eval_lt _ _
          simp only [Expr.evalFuel, loadHeader_addrField hfx hw, load_addrField hfx hw, bind,
            EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
            SolI.ofExcept, exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte, hsl,
            readField_eval ρ _ hfx.fits (by decide)]
          try rfl
        | none =>
          cases hkb : boolFieldOf? fields x with
          | some p =>
            obtain ⟨k, off⟩ := p
            simp only [hk, hk', hkb, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨f, hfx, rfl, rfl⟩ := boolFieldOf?_spec hrel.fields hkb
            have hsl := slot_read hrel hfx.slot
            have hw : rt.state.loadSlot f.slot < wordSize := by
              rw [hsl]; exact WExpr.eval_lt _ _
            simp only [Expr.evalFuel, loadHeader_boolField hfx hw, load_boolField hfx hw, bind,
              EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
              SolI.ofExcept, exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte, hsl,
              boolOfByte_eval, readField_eval ρ _ hfx.fits (by decide)]
            try rfl
          | none =>
            simp only [hk, hk', hkb, Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨k, hk'', rfl, rfl⟩ := h
            obtain ⟨f, hD, rfl⟩ := dynOf?_spec hrel.fields hk''
            have hsl := slot_read hrel hD.slot
            simp only [Expr.evalFuel, loadHeader_dyn hD, load_dyn hD, bind,
              EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
              SolI.ofExcept, exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte, hsl]
            try rfl
  | index base i2 =>
    cases base
    case var p =>
      cases ht : S.ref? p with
      | none =>
        cases hpt0 : S.ptr? p with
        | some pr =>
          obtain ⟨np, ms⟩ := pr
          simp only [eraseExpr, ht, hpt0, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨g2, v2⟩, h2, j, hj, off, hoff, h⟩ := h
          have hpt := hpt0
          split at h
          · rename_i hc
            obtain ⟨rfl, hjw⟩ := hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain rfl : v2 = .lit j := by
              cases v2 <;> simp only [litOf?, Option.some.injEq, reduceCtorEq] at hj
              exact congrArg WExpr.lit hj
            have hl : (WExpr.lit j).eval ρ = j := Nat.mod_eq_of_lt hjw
            have hms : ms < wordSize := by
              unfold SymState.ptr? at hpt
              split at hpt
              · split at hpt
                · split at hpt
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hpt
                    rw [← hpt.2]; exact Nat.mod_lt _ (by decide)
                  · simp at hpt
                · simp at hpt
              · simp at hpt
            have hp := hrel.ptrs p np ms hpt
            have hbase : rt.lookupStorageBase? p = some (.slot ms (ptrLayout np)) := by
              simp [Runtime.lookupStorageBase?, hp]
            have hfi : Expr.orderFuel i2 + 1 < n := by
              simp only [Expr.orderFuel] at hf
              omega
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            have ih2 := eval_erase ρ fields ctx rt S hrel i2 [] (.lit j) (m + 1) h2 (by omega)
            have hsl := slot_read hrel (Nat.mod_lt (ms + off) (show 0 < wordSize by decide))
            have hw : rt.state.loadSlot ((ms + off) % wordSize) < wordSize := by
              rw [hsl]; exact WExpr.eval_lt _ _
            rw [Expr.evalFuel]
            simp only [Expr.hasStorageRoot, Expr.hasStorageRefRoot, hbase, Option.isSome_some,
              Bool.false_eq_true, ↓reduceIte, Expr.resolveLValueFuel]
            simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind_done_ok', ih2, exprResult,
              List.any_nil, Bool.false_eq_true, ↓reduceIte, hl]
            simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
              MonadLift.monadLift, SolI.ofExcept, ResolvedLValue.read, ResolvedLValue.readRaw,
              List.nil_append, loadPtr hms hjw hoff hw, Except.bind, Runtime.derefMemoryValue, hsl]
          · simp at h
        | none =>
          simp only [eraseExpr, ht, hpt0, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨id, hid, ws, hws, j, hj, h⟩ := h
          split at h
          · rename_i hc
            obtain ⟨hjl, hjw⟩ := hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain rfl : i2 = .word j := by
              cases i2 <;> simp only [wordLit?, Option.some.injEq, reduceCtorEq] at hj
              exact congrArg Expr.word hj
            have hl := hrel.mrefs p id hid
            have hm := hrel.mem id ws hws
            have hbase : rt.lookupStorageBase? p = none := by
              simp [Runtime.lookupStorageBase?, hl]
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by simp [Expr.orderFuel] at hf; omega⟩
            have hget : ws.getD j (.lit 0) = ws[j] := by simp [List.getD_eq_getElem?_getD, hjl]
            rw [Expr.evalFuel]
            simp only [Expr.hasStorageRoot, Expr.hasStorageRefRoot, hbase, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, Bool.or_self]
            rw [Expr.evalListFuel, Expr.evalFuel]
            simp only [hbase, hl, Runtime.derefMemoryValue, Runtime.loadMemory?] at hm ⊢
            simp only [hm, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, pure,
              EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind]
            rw [Expr.evalListFuel, Expr.evalFuel]
            simp [Expr.evalListFuel, hm, memArr, Value.index?, Value.expectWord, normWord, norm_lt hjw, listGet?_map,
              List.getElem?_map, hjl, exprResult, hget, pure, EvmCompiler.Simulation.Interaction.pure,
              bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
              SolI.ofExcept, Except.bind, Runtime.derefMemoryValue]
          · simp at h
      | some t =>
      simp only [eraseExpr, ht, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨k, len⟩, ha, ⟨g2, v2⟩, h2, j, hj, h⟩ := h
      split at h
      · rename_i hc
        obtain ⟨rfl, hjl⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain rfl : v2 = .lit j := by
          cases v2 <;> simp only [litOf?, Option.some.injEq, reduceCtorEq] at hj
          exact congrArg WExpr.lit hj
        obtain ⟨f, hA, rfl⟩ := arrOf?_spec hrel.fields ha
        have hfit : f.slot + len ≤ wordSize := hA.fits
        have hsum : f.slot + j < wordSize := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjl _) hfit
        have hjw : j < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_left j f.slot) hsum
        have hl : (WExpr.lit j).eval ρ = j := Nat.mod_eq_of_lt hjw
        have hp := hrel.refs p t ht
        have hbase : rt.lookupStorageBase? p = some (.field t) := by
          simp [Runtime.lookupStorageBase?, hp]
        have hfi : Expr.orderFuel i2 + 1 < n := by
          simp only [Expr.orderFuel] at hf
          omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have ih2 := eval_erase ρ fields ctx rt S hrel i2 [] (.lit j) (m + 1) h2 (by omega)
        rw [Expr.evalFuel]
        simp only [Expr.hasStorageRoot, Expr.hasStorageRefRoot, hbase, Option.isSome_some,
          Bool.false_eq_true, ↓reduceIte, Expr.resolveLValueFuel]
        simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind_done_ok', ih2, exprResult,
          List.any_nil, Bool.false_eq_true, ↓reduceIte, hl]
        simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, ResolvedLValue.read, ResolvedLValue.readRaw,
          loadIndex_arr hrel ha hjl, Except.bind, Runtime.derefMemoryValue]
        rw [Writes.eval_read hrel.ok]
        simp only [WExpr.eval, Nat.mod_eq_of_lt hsum]
      · simp at h
    case storageRead m x idx =>
      cases m
      case element =>
        rcases idx with _ | ⟨i1, _ | ⟨_, _⟩⟩
        · simp [eraseExpr] at h
        · simp only [eraseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨k, hk, ⟨g1, v1⟩, h1, ⟨g2, v2⟩, h2, rfl, rfl⟩ := h
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
            ⟨n - 1, by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega⟩
          have ih1 := eval_erase ρ fields ctx rt S hrel i1 g1 v1 m h1
            (by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega)
          have ih2 := eval_erase ρ fields ctx rt S hrel i2 g2 v2 (m + 1) h2
            (by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega)
          rw [Expr.evalFuel]
          rotate_left
          · intro _ h; cases h
          simp only [Expr.hasStorageRoot, ↓reduceIte, Expr.resolveLValueFuel, ih1, bind_exprResult]
          unfold exprResult
          by_cases hg1 : g1.any (fun g => g.eval ρ != 0) = true
          · simp only [hg1, any_append, failCode_append, Bool.true_or, ↓reduceIte]
            rfl
          · simp only [hg1, Bool.false_eq_true, ↓reduceIte, bind_done_ok', pure,
              EvmCompiler.Simulation.Interaction.pure, ResolvedLValue.asStoragePath?, ih2,
              bind_exprResult]
            by_cases hg2 : g2.any (fun g => g.eval ρ != 0) = true
            · simp only [hg2, hg1, any_append, failCode_append, Bool.or_true, ↓reduceIte,
                Bool.false_eq_true]
            · simp only [hg2, Bool.false_eq_true, ↓reduceIte, any_append, hg1, Bool.false_or,
                List.cons_append, List.nil_append]
              obtain ⟨f, hf, rfl⟩ := map2Of?_spec hrel.fields hk
              simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
                MonadLift.monadLift, SolI.ofExcept,
                loadPath_map2 hrel hk (v1.eval_lt ρ) (v2.eval_lt ρ)]
              rw [Writes.eval_read hrel.ok]
              simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot]
        · simp [eraseExpr] at h
      all_goals simp [eraseExpr] at h
    all_goals simp [eraseExpr] at h
  | length e =>
    cases e
    case var p =>
      simp only [eraseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨id, hid, ws, hws, h⟩ := h
      split at h
      case isFalse => simp at h
      rename_i hlw
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := hrel.mrefs p id hid
      have hm := hrel.mem id ws hws
      have hbase : rt.lookupStorageBase? p = none := by
        simp [Runtime.lookupStorageBase?, hl]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Expr.orderFuel] at hf; omega⟩
      rw [Expr.evalFuel]
      simp only [hbase]
      rw [Expr.evalFuel]
      simp only [hbase, hl, Runtime.derefMemoryValue, Runtime.loadMemory?] at hm ⊢
      simp [hm, memArr, Value.length?, exprResult, WExpr.eval, Nat.mod_eq_of_lt hlw, pure,
        EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind,
        liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, Except.bind]
    all_goals simp [eraseExpr] at h
  | _ => simp [eraseExpr] at h

/-! ## The hash of a memory array's word and a word -/

/-- The ABI encoding of a memory array of one `uint256` word and a `uint256` word is their 64
bytes, as the slot hash hashes them. -/
theorem encode_arr1_word (a b : Nat) :
    abiEncodeValues? [.fixedArray 1 .uint256, .uint256] [.fixedArray [.word a], .word b] =
      some (storageWordBytes a ++ storageWordBytes b) := by
  simp [abiEncodeValues?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, abiEncodeValuesAux?, Ty.isDynamicAbi,
    Ty.staticAbiHeadWords?, abiEncodeStaticValue?, abiEncodeStaticValueList?, abiStaticBytes?,
    storageWordBytes]

/-- `keccak256(abi.encode(a, y))` of a memory array `a` of one word and a `uint256` expression `y`
with no overflow conditions, a `bytes32`: the hash of the array's word, read when the encoder runs,
and `y`'s word. The module hashes the same 64 bytes of memory, so the hash stays `WExpr.hash`
and is never folded. -/
def encHash? (fields : List StorageField) (S : SymState) : Expr → Option WExpr
  | .keccak256 (.encode .plain none [] [.fixedArray 1 .uint256, .uint256] [.var p, y]) => do
    let id ← S.mref? p
    let ws ← S.mem.lookup id
    let (gs, v) ← eraseExpr fields S y
    if ws.length = 1 ∧ gs = [] then some (.hash (ws.headD (.lit 0)) v) else none
  | _ => none

theorem encHash?_spec {fields : List StorageField} {S : SymState} {e : Expr} {h : WExpr}
    (he : encHash? fields S e = some h) :
    ∃ p y id w v,
      e = .keccak256 (.encode .plain none [] [.fixedArray 1 .uint256, .uint256] [.var p, y]) ∧
      S.mref? p = some id ∧ S.mem.lookup id = some [w] ∧ eraseExpr fields S y = some ([], v) ∧
      h = .hash w v := by
  unfold encHash? at he
  split at he
  · rename_i p y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨id, hid, ws, hws, ⟨gs, v⟩, hv, he⟩ := he
    split at he
    · rename_i hc
      obtain ⟨hl, rfl⟩ := hc
      rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩
      · simp at hl
      · simp only [Option.some.injEq, List.headD_cons] at he
        exact ⟨p, y, id, w, v, rfl, hid, hws, hv, he.symm⟩
      · simp at hl
    · simp at he
  · simp at he

/-- SolidCore evaluates `keccak256(abi.encode(a, y))` of `encHash?` to the `bytes32` of the hash of
the array's word, read from memory when the encoder runs, and `y`'s word. -/
theorem eval_encHash {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {e : Expr} {h : WExpr}
    (he : encHash? fields S e = some h) {fuel : Nat} (hf : Expr.orderFuel e < fuel) :
    Expr.evalFuel fuel ctx rt e = .done (.ok (.fixedBytes 32 (h.eval ρ), rt)) := by
  obtain ⟨p, y, id, w, v, rfl, hid, hws, hv, rfl⟩ := encHash?_spec he
  have hl := hrel.mrefs p id hid
  have hm := hrel.mem id [w] hws
  have hbase : rt.lookupStorageBase? p = none := by
    simp [Runtime.lookupStorageBase?, hl]
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 4 :=
    ⟨fuel - 4, by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega⟩
  have hyf : Expr.orderFuel y < n := by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega
  have hy := eval_erase ρ fields ctx rt S hrel y [] v n hv hyf
  simp only [Expr.evalFuel, Expr.evalListFuel]
  simp only [hbase, hl, Runtime.derefMemoryValue, Runtime.loadMemory?] at hm ⊢
  simp only [hm, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, pure,
    EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind]
  rw [hy]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Expr.evalListFuel]
  simp only [exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte, memArr, List.map_cons,
    List.map_nil, pure, EvmCompiler.Simulation.Interaction.pure, bind,
    EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept,
    Except.bind]
  simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse,
    Runtime.materializeForValueUseFuel, Runtime.materializeForValueUseListFuel, encode_arr1_word,
    Value.asBytes?, WExpr.eval, hrel.hash, solHash, storageWordBytes, normByte_wordToBytesBE,
    Except.bind, bind, pure, Except.pure, wordBytes]
  exact (Nat.mod_eq_of_lt (by simpa [solHash, storageWordBytes, wordBytes] using solHash_lt (w.eval ρ) (v.eval ρ))).symm

/-- The ABI encoding of a struct of a memory array of one `uint256` word and a `uint256` word is
their 64 bytes, as the slot hash hashes them. -/
theorem encode_tup_arr1_word (a b : Nat) :
    abiEncodeValues? [.tuple [.fixedArray 1 .uint256, .uint256]]
        [.tuple [.fixedArray [.word a], .word b]] =
      some (storageWordBytes a ++ storageWordBytes b) := by
  simp [abiEncodeValues?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, abiEncodeValuesAux?, Ty.isDynamicAbi,
    Ty.staticAbiHeadWords?, abiEncodeStaticValue?, abiEncodeStaticValueList?, abiStaticBytes?,
    Ty.listHasDynamicAbi, Ty.listStaticAbiHeadWords?, abiEncodeStaticTupleValues?,
    abiEncodeDynamicPayload?, storageWordBytes]

/-- An expression a struct constructor evaluates as it evaluates it anywhere else: not a variable,
a conditional or an index, which may stay memory references. -/
def plainField : Expr → Bool
  | .var _ | .ternary .. | .index .. => false
  | _ => true

theorem memoryRefOrValue_plain {ctx : Context} {rt : Runtime} {y : Expr} (hy : plainField y = true)
    (f : Nat) :
    Expr.memoryRefOrValueFuel (f + 1) ctx rt y =
      (do let (v, rt') ← Expr.evalFuel f ctx rt y; pure (none, some v, rt')) := by
  cases y <;> simp only [plainField, Bool.false_eq_true] at hy <;>
    (rw [Expr.memoryRefOrValueFuel] <;> (intros; simp_all))

/-- `keccak256(abi.encode(S(a, y)))` of a struct of a memory array `a` of one word and a `uint256`
expression `y` with no overflow conditions, a `bytes32`: the hash of the array's word, read when the
encoder runs, and `y`'s word, as `encHash?` hashes them. The struct keeps `a` as a reference, so
the encoder reads it once memory holds an object. -/
def encTupHash? (fields : List StorageField) (S : SymState) : Expr → Option WExpr
  | .keccak256 (.encode .plain none [] [.tuple [.fixedArray 1 .uint256, .uint256]]
      [.tuple [.var p, y]]) => do
    let id ← S.mref? p
    let ws ← S.mem.lookup id
    let k ← S.next
    let (gs, v) ← eraseExpr fields S y
    if ws.length = 1 ∧ gs = [] ∧ 0 < k ∧ plainField y = true then some (.hash (ws.headD (.lit 0)) v)
    else none
  | _ => none

theorem encTupHash?_spec {fields : List StorageField} {S : SymState} {e : Expr} {h : WExpr}
    (he : encTupHash? fields S e = some h) :
    ∃ p y id w k v,
      e = .keccak256 (.encode .plain none [] [.tuple [.fixedArray 1 .uint256, .uint256]]
        [.tuple [.var p, y]]) ∧
      S.mref? p = some id ∧ S.mem.lookup id = some [w] ∧ S.next = some k ∧ 0 < k ∧
      eraseExpr fields S y = some ([], v) ∧ plainField y = true ∧ h = .hash w v := by
  unfold encTupHash? at he
  split at he
  · rename_i p y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨id, hid, ws, hws, k, hk, ⟨gs, v⟩, hv, he⟩ := he
    split at he
    · rename_i hc
      obtain ⟨hl, rfl, hk0, hy⟩ := hc
      rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩
      · simp at hl
      · simp only [Option.some.injEq, List.headD_cons] at he
        exact ⟨p, y, id, w, k, v, rfl, hid, hws, hk, hk0, hv, hy, he.symm⟩
      · simp at hl
    · simp at he
  · simp at he

/-- SolidCore evaluates `encTupHash?`'s expressions to the `bytes32` of the hash of the array's
word, read from memory when the encoder runs, and the second field's word. -/
theorem eval_encTupHash {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {e : Expr} {h : WExpr}
    (he : encTupHash? fields S e = some h) {fuel : Nat} (hf : Expr.orderFuel e < fuel) :
    Expr.evalFuel fuel ctx rt e = .done (.ok (.fixedBytes 32 (h.eval ρ), rt)) := by
  obtain ⟨p, y, id, w, k, v, rfl, hid, hws, hk, hk0, hv, hy, rfl⟩ := encTupHash?_spec he
  have hl := hrel.mrefs p id hid
  have hm := hrel.mem id [w] hws
  have hn := hrel.next k hk
  have hmr : rt.lookupMemoryRef? p = some id := by simp [Runtime.lookupMemoryRef?, hl]
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 7 :=
    ⟨fuel - 7, by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega⟩
  have hyf : Expr.orderFuel y < n := by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega
  have hye : ∀ m, n ≤ m → Expr.memoryRefOrValueFuel (m + 1) ctx rt y =
      .done (.ok (none, some (.word (v.eval ρ)), rt)) := by
    intro m hm
    rw [memoryRefOrValue_plain hy, eval_erase ρ fields ctx rt S hrel y [] v m hv (by omega)]
    simp [exprResult, pure, EvmCompiler.Simulation.Interaction.pure, bind,
      EvmCompiler.Simulation.Interaction.bind]
  obtain ⟨j, hj⟩ : ∃ j, rt.nextMemory = j + 1 := ⟨k - 1, by omega⟩
  simp only [Runtime.loadMemory?] at hm
  have hp : ∀ m, Expr.memoryRefOrValueFuel (m + 1) ctx rt (.var p) =
      .done (.ok (some id, none, rt)) := by
    intro m
    simp [Expr.memoryRefOrValueFuel, hmr, pure, EvmCompiler.Simulation.Interaction.pure]
  simp only [Expr.evalFuel, Expr.evalListFuel, Expr.evalTupleListFuel, hp, hye n (Nat.le_refl n),
    pure, EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind]
  simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse, hj,
    Runtime.materializeForValueUseFuel, Runtime.materializeForValueUseListFuel, Runtime.loadMemory?,
    hm, memArr, encode_tup_arr1_word, Value.asBytes?, WExpr.eval, hrel.hash, solHash,
    storageWordBytes, normByte_wordToBytesBE, Except.bind, bind, pure, Except.pure, wordBytes, liftM,
    monadLift, MonadLift.monadLift, SolI.ofExcept, EvmCompiler.Simulation.Interaction.bind,
    EvmCompiler.Simulation.Interaction.pure]
  exact (Nat.mod_eq_of_lt (by simpa [solHash, storageWordBytes, wordBytes] using solHash_lt (w.eval ρ) (v.eval ρ))).symm

/-! ## Hashes of byte strings and of a `bytes32` and a word -/

/-- An argument of a two-word `abi.encode` of the fragment as its word: a `uint256` expression with
no overflow conditions, or a `bytes32` string literal hash. -/
def encW? (fields : List StorageField) (S : SymState) : Ty → Expr → Option WExpr
  | .uint256, e => match eraseExpr fields S e with
    | some ([], v) => some v
    | _ => none
  | .fixedBytes 32, e => (keccakLit? e).map .lit
  | _, _ => none

/-- The value an argument of type `t` of `encW?` evaluates to. -/
def encVal : Ty → Nat → Value
  | .fixedBytes _, n => .fixedBytes 32 n
  | _, n => .word n

theorem eval_encW {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {t : Ty} {e : Expr} {w : WExpr}
    (he : encW? fields S t e = some w) {fuel : Nat} (hf : Expr.orderFuel e < fuel) :
    Expr.evalFuel fuel ctx rt e = .done (.ok (encVal t (w.eval ρ), rt)) ∧
      (t = .uint256 ∨ t = .fixedBytes 32) := by
  unfold encW? at he
  split at he
  · split at he
    · rename_i v hv
      simp only [Option.some.injEq] at he
      subst he
      refine ⟨?_, .inl rfl⟩
      rw [eval_erase ρ fields ctx rt S hrel e [] v fuel hv hf]
      simp [exprResult, encVal]
    · simp at he
  · simp only [Option.map_eq_some_iff] at he
    obtain ⟨h, hh, rfl⟩ := he
    refine ⟨?_, .inr rfl⟩
    rw [eval_keccakLit hh hf]
    simp [encVal, WExpr.eval, Nat.mod_eq_of_lt (keccakLit_lt hh)]
  · simp at he

theorem encode2_vals {t1 t2 : Ty} (h1 : t1 = .uint256 ∨ t1 = .fixedBytes 32)
    (h2 : t2 = .uint256 ∨ t2 = .fixedBytes 32) {a b : Nat} (ha : a < wordSize) (hb : b < wordSize) :
    abiEncodeValues? [t1, t2] [encVal t1 a, encVal t2 b] =
      some (storageWordBytes a ++ storageWordBytes b) := by
  have ha' : a < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := ha
  have hb' : b < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := hb
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
  simp [abiEncodeValues?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, abiEncodeValuesAux?, Ty.isDynamicAbi,
    Ty.staticAbiHeadWords?, abiEncodeStaticValue?, abiStaticBytes?, storageWordBytes, encVal,
    abiFixedBytesFits, wordBytes, ha', hb', norm_lt ha, norm_lt hb]

/-- `keccak256(abi.encode(x, y))` of two arguments `encW?` erases: the hash of their two words. -/
def encHashW? (fields : List StorageField) (S : SymState) : Expr → Option WExpr
  | .keccak256 (.encode .plain none [] [t1, t2] [x, y]) => do
    let a ← encW? fields S t1 x
    let b ← encW? fields S t2 y
    some (.hash a b)
  | _ => none

theorem eval_encHashW {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {e : Expr} {h : WExpr}
    (he : encHashW? fields S e = some h) {fuel : Nat} (hf : Expr.orderFuel e < fuel) :
    Expr.evalFuel fuel ctx rt e = .done (.ok (.fixedBytes 32 (h.eval ρ), rt)) := by
  unfold encHashW? at he
  split at he
  · rename_i t1 t2 x y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 3 :=
      ⟨fuel - 3, by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega⟩
    have hxf : Expr.orderFuel x < n := by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega
    obtain ⟨hx, ht1⟩ := eval_encW hrel ha hxf
    simp only [Expr.evalFuel, Expr.evalListFuel]
    rw [hx]
    simp only [bind, EvmCompiler.Simulation.Interaction.bind, pure,
      EvmCompiler.Simulation.Interaction.pure]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hyf : Expr.orderFuel y < m := by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega
    obtain ⟨hy, ht2⟩ := eval_encW hrel hb hyf
    simp only [Expr.evalListFuel]
    rw [hy]
    simp only [bind, EvmCompiler.Simulation.Interaction.bind, pure,
      EvmCompiler.Simulation.Interaction.pure]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega⟩
    simp only [Expr.evalListFuel]
    have hmat : ∀ t v, Runtime.materializeForValueUseFuel ctx rt (rt.nextMemory + 1) (encVal t v) =
        .ok (encVal t v) := by
      intro t v
      cases t <;> simp [encVal, Runtime.materializeForValueUseFuel]
    simp [Runtime.materializeForValueUseList, hmat, encode2_vals ht1 ht2 (a.eval_lt ρ) (b.eval_lt ρ),
      Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel,
      Value.asBytes?, WExpr.eval, hrel.hash, solHash, storageWordBytes, normByte_wordToBytesBE,
      Except.bind, bind, pure, Except.pure, wordBytes, liftM, monadLift, MonadLift.monadLift,
      SolI.ofExcept, EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.pure]
    have hlt := solHash_lt (a.eval ρ) (b.eval ρ)
    simp only [solHash, storageWordBytes, wordBytes] at hlt
    exact (Nat.mod_eq_of_lt hlt).symm
  · simp at he

/-- A `bytes32` the fragment computes: a string literal hash (a constant), `encHash?`'s hash of a
memory array's word and a word or of a struct of them, or `encHashW?`'s hash of two words. -/
def eraseB32 (fields : List StorageField) (S : SymState) (e : Expr) : Option WExpr :=
  match keccakLit? e with
  | some h => some (.lit h)
  | none =>
    match encHash? fields S e with
    | some v => some v
    | none =>
      match encTupHash? fields S e with
      | some v => some v
      | none => encHashW? fields S e

theorem eraseB32_keccak {fields : List StorageField} {S : SymState} {e : Expr} {h : WExpr}
    (he : eraseB32 fields S e = some h) : ∃ x, e = .keccak256 x := by
  unfold eraseB32 at he
  split at he
  · rename_i k hk
    unfold keccakLit? at hk
    split at hk <;> first | exact ⟨_, rfl⟩ | simp at hk
  · split at he
    · rename_i v hv
      obtain ⟨p, y, id, w, v, rfl, -⟩ := encHash?_spec hv
      exact ⟨_, rfl⟩
    · split at he
      · rename_i v hv
        obtain ⟨p, y, id, w, k, v, rfl, -⟩ := encTupHash?_spec hv
        exact ⟨_, rfl⟩
      · unfold encHashW? at he
        split at he
        · exact ⟨_, rfl⟩
        · simp at he

theorem eval_eraseB32 {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {e : Expr} {h : WExpr}
    (he : eraseB32 fields S e = some h) {fuel : Nat} (hf : Expr.orderFuel e < fuel) :
    Expr.evalFuel fuel ctx rt e = .done (.ok (.fixedBytes 32 (h.eval ρ), rt)) := by
  unfold eraseB32 at he
  split at he
  · rename_i k hk
    simp only [Option.some.injEq] at he
    subst he
    rw [eval_keccakLit hk hf]
    simp [WExpr.eval, Nat.mod_eq_of_lt (keccakLit_lt hk)]
  · split at he
    · rename_i v hv
      simp only [Option.some.injEq] at he
      subst he
      exact eval_encHash hrel hv hf
    · split at he
      · rename_i v hv
        simp only [Option.some.injEq] at he
        subst he
        exact eval_encTupHash hrel hv hf
      · exact eval_encHashW hrel he hf

end SolidCore.Refinement.Generic

