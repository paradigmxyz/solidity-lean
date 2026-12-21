import SolidCore.Refinement.Generic.Source
import SolidCore.Refinement.Generic.Event

/-!
# Statements of the fragment: erasure and simulation

`eraseStmt` erases a SolidCore statement of the fragment to a `Br`, a tree of branches on words
whose leaves say how the statement ends: normally with a new symbolic state, by returning words,
or by reverting (empty, or `Panic(code)`). `eval_stmt` proves that SolidCore's interpreter runs
the statement to the leaf the call's words select, with the runtime related to the leaf's
symbolic state by `StmtRel`: its locals scope by scope (`frameOf`), its storage as the writes
over the call's storage, and its logs.

The erasure reads the contract through an `EraseEnv`: its storage fields, its events and its
table of internal functions, which the relation asks to be the context's and the interpreter's.
-/

namespace SolidCore.Refinement.Generic
open SolidCore.Solidity.Source

/-- Why a statement of the fragment reverts: with empty data, with `Panic(code)`, or with
`Error(msg)`, as `require(c, msg)` and `revert(msg)` do. -/
inductive Fail where
  | empty
  | panic (code : Nat)
  | error (msg : String)
  deriving DecidableEq, Repr

/-- SolidCore's revert data of a revert. -/
def Fail.data : Fail → RevertData
  | .empty => .empty
  | .panic c => .panic c
  | .error m => .error m

/-- The revert of a `require` or `revert` with the reason `r`, if any. -/
def failOf : Option String → Fail
  | none => .empty
  | some m => .error m

/-- How a statement of the fragment ends. -/
inductive Leaf where
  | normal (S : SymState)
  /-- A return of the words `vals`, each held as its tag in `tags` says (a word when `tags` is
  shorter). -/
  | returned (S : SymState) (vals : List WExpr) (tags : List Tag)
  | reverted (f : Fail)
  /-- A revert whose data are the bytes `out`, words of the call: a custom error's selector and
  its arguments' words, as `revert E(a, b)` raises it (`eraseRevert`). -/
  | raised (out : List OByte)
  deriving DecidableEq, Repr

/-- A statement's outcome as a tree of branches on words. -/
inductive Br where
  | leaf (l : Leaf)
  | ite (c : WExpr) (t e : Br)
  deriving DecidableEq, Repr

def Br.eval (ρ : Val) : Br → Leaf
  | .leaf l => l
  | .ite c t e => if c.eval ρ = 0 then e.eval ρ else t.eval ρ

/-- Revert with `Panic(0x11)` when one of the overflow conditions holds, else go on. -/
def guards (gs : List WExpr) (rest : Br) : Br :=
  gs.foldr (fun g acc => .ite g (.leaf (.reverted (.panic (codeOf g)))) acc) rest

theorem guards_eval (ρ : Val) (gs : List WExpr) (rest : Br) :
    (guards gs rest).eval ρ =
      if gs.any (fun g => g.eval ρ != 0) then .reverted (.panic (failCode ρ gs)) else rest.eval ρ := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [guards, List.foldr_cons] at ih ⊢
    simp only [Br.eval, ih, List.any_cons, failCode]
    by_cases h : g.eval ρ = 0 <;> simp [h]

/-- A leaf with `f` applied to its state, if it has one. -/
def Leaf.mapS (f : SymState → SymState) : Leaf → Leaf
  | .normal S => .normal (f S)
  | .returned S vs ts => .returned (f S) vs ts
  | l => l

/-- Every leaf's state changed by `f`. -/
def Br.mapS (f : SymState → SymState) : Br → Br
  | .leaf l => .leaf (l.mapS f)
  | .ite c t e => .ite c (t.mapS f) (e.mapS f)

theorem Br.eval_mapS (ρ : Val) (f : SymState → SymState) : ∀ b : Br,
    (b.mapS f).eval ρ = (b.eval ρ).mapS f
  | .leaf _ => rfl
  | .ite c t e => by
    simp only [Br.mapS, Br.eval]
    split
    · exact Br.eval_mapS ρ f e
    · exact Br.eval_mapS ρ f t

/-- Run `k` on every leaf. -/
def Br.bindLeaf : Br → (Leaf → Option Br) → Option Br
  | .leaf l, k => k l
  | .ite c t e, k => do
    let t' ← t.bindLeaf k
    let e' ← e.bindLeaf k
    some (.ite c t' e')

theorem Br.bindLeaf_eval (ρ : Val) {k : Leaf → Option Br} : ∀ {b b' : Br}, b.bindLeaf k = some b' →
    ∃ c, k (b.eval ρ) = some c ∧ b'.eval ρ = c.eval ρ
  | .leaf l, b', h => ⟨b', h, rfl⟩
  | .ite c t e, b', h => by
    simp only [Br.bindLeaf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, e', he, rfl⟩ := h
    simp only [Br.eval]
    split
    · exact Br.bindLeaf_eval ρ he
    · exact Br.bindLeaf_eval ρ ht

/-- Run `k` on the state of every normal end. -/
def Br.bind : Br → (SymState → Option Br) → Option Br
  | .leaf (.normal S), k => k S
  | .leaf l, _ => some (.leaf l)
  | .ite c t e, k => do
    let t' ← t.bind k
    let e' ← e.bind k
    some (.ite c t' e')

/-- Assign the word `e` to the first local named `x`. -/
def Locals.set : Locals → String → WExpr → Option Locals
  | [], _, _ => none
  | (y, e') :: rest, x, e =>
    if y = x then some ((y, e) :: rest)
    else (Locals.set rest x e).map ((y, e') :: ·)

/-- Assign the word `e` to the local `x` of the innermost scope that has it. -/
def Scopes.set : Scopes → String → WExpr → Option Scopes
  | [], _, _ => none
  | L :: rest, x, e =>
    match L.set x e with
    | some L' => some (L' :: rest)
    | none => (Scopes.set rest x e).map (L :: ·)

/-- Declare the local `x` with the word `e` in the innermost scope. -/
def Scopes.declare : Scopes → String → WExpr → Scopes
  | [], x, e => [[(x, e)]]
  | L :: rest, x, e => ((x, e) :: L) :: rest

/-- How many locals named `x` the scopes hold, in all. -/
def Scopes.occ (sc : Scopes) (x : String) : Nat :=
  (sc.map fun L => L.countP fun p => p.1 == x).sum

/-- The state with a new innermost scope, as a block enters. -/
def SymState.push (S : SymState) : SymState := { S with scopes := [] :: S.scopes }

/-- The state without its innermost scope, as a block leaves. -/
def SymState.pop (S : SymState) : SymState := { S with scopes := S.scopes.drop 1 }

/-- A type whose values the fragment holds as words: `uint256` and `address`. -/
def wordTy : Ty → Bool
  | .uint256 => true
  | .address => true
  | _ => false

theorem wordTy_coerce {ty : Ty} (h : wordTy ty = true) (v : Nat) :
    ty.coerceValue? (.word v) = some (.word v) ∧ ty.defaultValue = .word 0 := by
  cases ty <;> simp_all [wordTy, Ty.coerceValue?, Ty.defaultValue]

/-- What the erasure reads of the contract: its storage fields, its events and the table of its
internal functions, with the facts that hold of every call it erases (`facts`: the argument
checks of the external function, which bound its `address` words for logs). -/
structure EraseEnv where
  fields : List StorageField
  events : List EventDecl
  tbl : FunctionTable
  facts : Facts := []
  /-- The contract's custom errors, which `revert E(...)` raises (`eraseRevert`). -/
  errors : List ErrorDecl := []

/-- The erasure of a list of expressions: their overflow conditions and their words. -/
def eraseExprs (fields : List StorageField) (S : SymState) : List Expr → Option (List WExpr × List WExpr)
  | [] => some ([], [])
  | e :: es => do
    let (g, v) ← eraseExpr fields S e
    let (gs, vs) ← eraseExprs fields S es
    some (g ++ gs, v :: vs)

/-- The word a branch reads: `a` for `a > 0`, which is zero exactly when `a` is, as solar branches
on `a` itself; any other word as it is. -/
def condWord : WExpr → WExpr
  | .bin .gt a (.lit 0) => a
  | v => v

theorem condWord_zero (ρ : Val) (v : WExpr) : (condWord v).eval ρ = 0 ↔ v.eval ρ = 0 := by
  unfold condWord
  split
  · rename_i a
    have ha := a.eval_lt ρ
    simp only [WExpr.eval, BinOp.eval, Nat.zero_mod]
    by_cases h : a.eval ρ = 0
    · simp [h]
    · have h0 : 0 < a.eval ρ := Nat.pos_of_ne_zero h
      simp [h, h0]
  · rfl

/-- The branch tree of a condition `c` choosing `t` or `e`: SolidCore's short-circuit `&&` and `||`
as nested branches, the right operand's checks only on the path that evaluates it; any other
condition as its checks and a branch on its word. -/
def condBr (fields : List StorageField) (S : SymState) : Expr → Br → Br → Option Br
  | .binary .boolAnd l r, t, e => do
    let bt ← condBr fields S r t e
    condBr fields S l bt e
  | .binary .boolOr l r, t, e => do
    let be ← condBr fields S r t e
    condBr fields S l t be
  | c, t, e => do
    let (gs, v) ← eraseExpr fields S c
    some (guards gs (.ite (condWord v) t e))

/-- The one `bytes32` a `return` of the fragment gives as `eraseB32` says. -/
def encRet? (fields : List StorageField) (S : SymState) : List Expr → Option WExpr
  | [e] => eraseB32 fields S e
  | _ => none

theorem encRet?_spec {fields : List StorageField} {S : SymState} {es : List Expr} {h : WExpr}
    (he : encRet? fields S es = some h) : ∃ e, es = [e] ∧ eraseB32 fields S e = some h := by
  unfold encRet? at he
  split at he
  · exact ⟨_, rfl, he⟩
  · simp at he

/-- A statement list, each statement erased by `f`. -/
def eraseSeq (f : Stmt → SymState → Option Br) : List Stmt → SymState → Option Br
  | [], S => some (.leaf (.normal S))
  | s :: rest, S => do
    let b ← f s S
    b.bind (eraseSeq f rest)

/-- The range check of a checked cleanup to `b` bits of the word `w`: none for `uint256`. -/
def cleanupGuard (b : Nat) (w : WExpr) : Option (List WExpr) :=
  if b = 256 then some []
  else if 0 < b ∧ b < 256 then some [.bin .gt w (.lit (2 ^ b - 1))]
  else none

/-- A binding the fragment holds as a word: a `uint256` or an `address`, not a storage
reference. -/
def wordDecl (b : BindingDecl) : Bool := wordTy b.ty && !b.isStorageRef

/-- An internal function's frame on entry: its parameters bound to the argument words, its
returns at zero. -/
def callFrame (fn : InternalFunction) (vs : List WExpr) : Locals :=
  (fn.params.zip vs).map (fun p => (p.1.name, p.2)) ++ fn.returns.map (fun r => (r.name, .lit 0))

/-- Assign words to locals, one after the other. -/
def Scopes.setMany : Scopes → List String → List WExpr → Option Scopes
  | sc, [], [] => some sc
  | sc, x :: xs, v :: vs => do
    let sc' ← Scopes.set sc x v
    Scopes.setMany sc' xs vs
  | _, _, _ => none

/-- Assign the word `e` to the local `x` the state holds as a word: none for a typed local. -/
def SymState.setW (S : SymState) (x : String) (e : WExpr) : Option Scopes :=
  if S.tags.get x = .word then Scopes.set S.scopes x e else none

/-- Assign words to locals the state holds as words, one after the other: none when one of them is
typed. -/
def SymState.setManyW (S : SymState) (xs : List String) (es : List WExpr) : Option Scopes :=
  if xs.all (fun x => S.tags.get x == .word) then Scopes.setMany S.scopes xs es else none

/-- The caller's state after an internal call returned the words `ws`: the call's targets
assigned, the callee's writes and logs. -/
def callAssign (targets : List String) (S S1 : SymState) (ws : List WExpr) : Option Br :=
  if targets = [] then some (.leaf (.normal { S with writes := S1.writes, logs := S1.logs, mem := S1.mem, next := S1.next }))
  else do
    let sc ← S.setManyW targets ws
    let S2 : SymState :=
      { scopes := sc, writes := S1.writes, logs := S1.logs, caller := S.caller, tags := S.tags, mem := S1.mem, next := S1.next }
    some (.leaf (.normal S2))

/-- The end of an internal call from the end of its callee's body: its named returns or its
returned words assigned to the targets, or the callee's revert. -/
def callLeaf (fn : InternalFunction) (targets : List String) (S : SymState) : Leaf → Option Br
  | .normal S1 => do
    let ws ← fn.returns.mapM fun r => S1.word? r.name
    callAssign targets S S1 ws
  | .returned S1 vs ts =>
    if ts ≠ [] then none
    else if vs = [] then do
      let ws ← fn.returns.mapM fun r => S1.word? r.name
      callAssign targets S S1 ws
    else if vs.length = fn.returns.length then callAssign targets S S1 vs
    else none
  | .reverted p => some (.leaf (.reverted p))
  | .raised out => some (.leaf (.raised out))

/-- A binding of a signed internal call: an `int256`, not a storage reference. -/
def intDecl (b : BindingDecl) : Bool :=
  (match b.ty with | .int256 => true | _ => false) && !b.isStorageRef

/-- The tags of an internal function whose parameters and returns are all signed. -/
def intTags (fn : InternalFunction) : Tags := (fn.params ++ fn.returns).map fun b => (b.name, .int)

/-- The caller's state after a signed internal call returned the words `ws`: the call's signed
targets assigned, the callee's writes and logs. -/
def callAssignI (targets : List String) (S S1 : SymState) (ws : List WExpr) : Option Br :=
  if targets.all (fun x => S.tags.get x == .int) then do
    let sc ← Scopes.setMany S.scopes targets ws
    some (.leaf (.normal { S with scopes := sc, writes := S1.writes, logs := S1.logs, mem := S1.mem, next := S1.next }))
  else none

/-- The end of a signed internal call from the end of its callee's body: its returned signed words
assigned to the targets, or the callee's revert. -/
def callLeafI (fn : InternalFunction) (targets : List String) (S : SymState) : Leaf → Option Br
  | .returned S1 vs ts =>
    if targets ≠ [] ∧ vs ≠ [] ∧ vs.length = fn.returns.length ∧ ts = vs.map (fun _ => .int) then
      callAssignI targets S S1 vs
    else none
  | .reverted p => some (.leaf (.reverted p))
  | .raised out => some (.leaf (.raised out))
  | .normal _ => none

/-- The number of words of a memory array type of words. -/
def fixedWords? : Ty → Option Nat
  | .fixedArray n .uint256 => some n
  | _ => none

/-- A right side the erasure writes into memory: not one SolidCore evaluates as a memory reference
it could alias (an index or a conditional). -/
def rhsPlain : Expr → Bool
  | .index _ _ => false
  | .ternary _ _ _ => false
  | _ => true

/-- A struct of one `uint256` field, as SolidCore types it: the tuple of one word. -/
def tup1Ty : Ty → Bool
  | .tuple [.uint256] => true
  | _ => false

theorem tup1Ty_spec {ty : Ty} (h : tup1Ty ty = true) : ty = .tuple [.uint256] := by
  unfold tup1Ty at h
  split at h
  · rfl
  · simp at h

/-- `bytes32`, as SolidCore types it. -/
def b32Ty : Ty → Bool
  | .fixedBytes 32 => true
  | _ => false

theorem b32Ty_spec {ty : Ty} (h : b32Ty ty = true) : ty = .fixedBytes 32 := by
  unfold b32Ty at h
  split at h
  · rfl
  · simp at h

/-- `keccak256(abi.encode(S(a, b[j] = z)))` of a struct of a memory array `a` of one word and a
word whose expression writes `z`, a word expression with no overflow conditions, into the word `j`
of a memory array `b` of words: the object of `b` after the write, and the hash of `a`'s word
after it (the struct keeps `a` as a reference, which may be `b`) and `z`'s word. -/
def encTupEff? (fields : List StorageField) (S : SymState) : Expr → Option (Nat × List WExpr × WExpr)
  | .keccak256 (.encode .plain none [] [.tuple [.fixedArray 1 .uint256, .uint256]]
      [.tuple [.var p, .castOp .uintCast 256 (.assignment none none (.index (.var q) (.word j)) z)]]) => do
    let id ← S.mref? q
    let wq ← S.mem.lookup id
    let (gs, v) ← eraseExpr fields S z
    let idp ← S.mref? p
    let wp ← ((id, wq.set j v) :: S.mem).lookup idp
    let k ← S.next
    if gs = [] ∧ j < wq.length ∧ j < wordSize ∧ wp.length = 1 ∧ 0 < k then
      some (id, wq.set j v, .hash (wp.headD (.lit 0)) v)
    else none
  | _ => none

theorem encTupEff?_spec {fields : List StorageField} {S : SymState} {e : Expr} {id : Nat}
    {ws : List WExpr} {h : WExpr} (he : encTupEff? fields S e = some (id, ws, h)) :
    ∃ p q j z wq v idp wp k,
      e = .keccak256 (.encode .plain none [] [.tuple [.fixedArray 1 .uint256, .uint256]]
        [.tuple [.var p, .castOp .uintCast 256 (.assignment none none (.index (.var q) (.word j)) z)]]) ∧
      S.mref? q = some id ∧ S.mem.lookup id = some wq ∧ eraseExpr fields S z = some ([], v) ∧
      S.mref? p = some idp ∧ ((id, wq.set j v) :: S.mem).lookup idp = some [wp] ∧
      S.next = some k ∧ 0 < k ∧ j < wq.length ∧ j < wordSize ∧ ws = wq.set j v ∧ h = .hash wp v := by
  unfold encTupEff? at he
  split at he
  · rename_i p q j z
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨id', hid, wq, hwq, ⟨gs, v⟩, hv, idp, hp, wp, hwp, k, hk, he⟩ := he
    split at he
    · rename_i hc
      obtain ⟨rfl, hjl, hjw, hl, hk0⟩ := hc
      rcases wp with _ | ⟨w, _ | ⟨_, _⟩⟩
      · simp at hl
      · simp only [Option.some.injEq, Prod.mk.injEq, List.headD_cons] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨p, q, j, z, wq, v, idp, w, k, rfl, hid, hwq, hv, hp, hwp, hk, hk0, hjl, hjw, rfl, rfl⟩
      · simp at hl
    · simp at he
  · simp at he

/-- A parameter the fragment passes a memory object to, by reference: an array of words, or a
struct of one word. -/

def memDecl (b : BindingDecl) : Bool := ((fixedWords? b.ty).isSome || tup1Ty b.ty) && !b.isStorageRef

/-- The tag of a parameter of a call with memory array parameters: a reference or a word. -/
def ptag (b : BindingDecl) : Tag := if memDecl b then .mref else .word

/-- The tags of an internal function's memory array parameters. -/
def memTags (fn : InternalFunction) : Tags := (fn.params.filter memDecl).map fun b => (b.name, .mref)

/-- An internal call the fragment erases with memory array parameters: each parameter a word or a
memory array of words, word returns, and no word parameter or return named as a memory array
parameter. -/
def memCallOk (fn : InternalFunction) (args : List Expr) : Bool :=
  fn.params.all (fun p => wordDecl p || memDecl p) && fn.returns.all wordDecl &&
    (fn.params ++ fn.returns).all
      (fun b => memDecl b || !((fn.params.filter memDecl).map (·.name)).contains b.name) &&
    args.length == fn.params.length

/-- The erasure of a call's arguments: a word for a word parameter, the literal id of a memory
array local for a memory array parameter. -/
def eraseArgM (fields : List StorageField) (S : SymState) (p : BindingDecl) (e : Expr) :
    Option (List WExpr × WExpr) :=
  if memDecl p then
    match e with
    | .var a => (S.mref? a).map fun id => ([], WExpr.lit id)
    | _ => none
  else eraseExpr fields S e

def eraseArgsM (fields : List StorageField) (S : SymState) :
    List BindingDecl → List Expr → Option (List WExpr × List WExpr)
  | [], [] => some ([], [])
  | p :: ps, e :: es => do
    let (g, v) ← eraseArgM fields S p e
    let (gs, vs) ← eraseArgsM fields S ps es
    some (g ++ gs, v :: vs)
  | _, _ => none

/-- The tags of an internal function whose returns are all storage pointers: each return a pointer
to no state variable yet, as SolidCore binds it on entry. -/
def refTags (fn : InternalFunction) : Tags :=
  fn.returns.map fun r => (r.name, .sref uninitializedStorageReturnTarget)

/-- An internal call the fragment erases with storage pointer returns: word or `bool` parameters,
whose names no return shares, and one or more returns, each a storage pointer. -/
def refCallOk (fn : InternalFunction) (args : List Expr) : Bool :=
  fn.returns.all (·.isStorageRef) && !fn.returns.isEmpty &&
    fn.params.all (fun p => !(fn.returns.any (·.name == p.name))) &&
    args.length == fn.params.length

/-- A storage pointer the fragment knows: to a whole state variable, or to a struct of `n` whole-word
fields at the literal slot `m`, `0 < m < 2 ^ 256`. -/
inductive PtrV where
  | whole (t : String)
  | slot (n m : Nat)

/-- SolidCore's value of a pointer. -/
def PtrV.val : PtrV → Value
  | .whole t => .storageRef t
  | .slot n m => .storageSlotRef m (ptrLayout n)

/-- The pointer the local `x` holds, when the state holds it as one. -/
def SymState.ptrV? (S : SymState) (x : String) : Option PtrV :=
  match S.ref? x with
  | some t => some (.whole t)
  | none => (S.ptr? x).map fun p => .slot p.1 p.2

/-- Point the local `p` to the struct of `n` whole-word fields at the literal slot `m`: its word
set to `m` when it already holds such a pointer (in its innermost scope), or retagged when it holds
a pointer to a whole state variable that the scopes hold once. -/
def setPtr (S : SymState) (p : String) (n m : Nat) : Option SymState :=
  if S.tags.get p = .sptr n then
    (Scopes.set S.scopes p (.lit m)).map fun sc => { S with scopes := sc }
  else if (S.ref? p).isSome ∧ Scopes.occ S.scopes p = 1 then
    (Scopes.set S.scopes p (.lit m)).map fun sc =>
      { S with scopes := sc, tags := (p, .sptr n) :: S.tags }
  else none

/-- Point the local `x` to the pointer `v`. -/
def setPtrV (S : SymState) (x : String) : PtrV → Option SymState
  | .whole t =>
    if (S.ref? x).isSome ∧ Scopes.occ S.scopes x = 1 then some { S with tags := (x, .sref t) :: S.tags }
    else none
  | .slot n m => setPtr S x n m

/-- Re-point the pointers `xs` to the pointers `vs`. -/
def retagMany : SymState → List String → List PtrV → Option SymState
  | S, [], [] => some S
  | S, x :: xs, v :: vs => do
    let S' ← setPtrV S x v
    retagMany S' xs vs
  | _, _, _ => none

/-- The end of an internal call with storage pointer returns from the end of its callee's body: the
pointers its returns hold, and the caller's targets re-pointed to them. -/
def callLeafR (fn : InternalFunction) (targets : List String) (S : SymState) : Leaf → Option Br
  | .normal S1 => do
    let ts ← fn.returns.mapM fun r => S1.ptrV? r.name
    if targets = [] then some (.leaf (.normal { S with writes := S1.writes, logs := S1.logs, mem := S1.mem, next := S1.next }))
    else do
      let S' ← retagMany S targets ts
      some (.leaf (.normal { S' with writes := S1.writes, logs := S1.logs, mem := S1.mem, next := S1.next }))
  | .returned S1 vs _ =>
    if vs = [] then do
      let ts ← fn.returns.mapM fun r => S1.ptrV? r.name
      if targets = [] then some (.leaf (.normal { S with writes := S1.writes, logs := S1.logs, mem := S1.mem, next := S1.next }))
      else do
        let S' ← retagMany S targets ts
        some (.leaf (.normal { S' with writes := S1.writes, logs := S1.logs, mem := S1.mem, next := S1.next }))
    else none
  | .reverted p => some (.leaf (.reverted p))
  | .raised out => some (.leaf (.raised out))

/-- The end of a `captureReturn`: a return of words assigned to its names. -/
def captureLeaf (names : List String) : Leaf → Option Br
  | .returned S1 vs ts =>
    if vs = [] ∨ names = [] then some (.leaf (.normal S1))
    else if ts ≠ [] then none
    else do
      let sc ← S1.setManyW names vs
      some (.leaf (.normal { S1 with scopes := sc }))
  | l => some (.leaf l)

/-- Which arguments of an event SolidCore takes as indexed, as `Stmt.emitEvent` computes it. -/
def emitFlags (decl? : Option EventDecl) (es : List Expr) : List Bool :=
  match decl? with
  | some decl =>
      if decl.fields.length == es.length then
        decl.fields.map (fun field => field.indexed)
      else if decl.fields.isEmpty then
        (List.range es.length).map (fun i => decide (i < decl.indexedCount))
      else
        List.replicate es.length false
  | none => List.replicate es.length false

/-- The order SolidCore evaluates an event's arguments in: the indexed ones last to first, then
the others first to last. -/
def emitSchedule (flags : List Bool) (n : Nat) : List Nat :=
  let positions := (List.range n).zip flags
  ((positions.filter (fun p => p.2)).reverse ++ positions.filter (fun p => !p.2)).map Prod.fst

/-- The values of an event's arguments in their positions, from the values in the order they
were evaluated in. -/
def unschedule {α : Type} (sched : List Nat) (vals : List α) (n : Nat) : List α :=
  (List.range n).filterMap (fun i => ((sched.zip vals).find? (fun p => p.1 == i)).map Prod.snd)

theorem unschedule_map {α β : Type} (f : α → β) (sched : List Nat) (vals : List α) (n : Nat) :
    unschedule sched (vals.map f) n = (unschedule sched vals n).map f := by
  simp only [unschedule, List.map_filterMap, List.zip_map_right, List.find?_map, Option.map_map]
  rfl

/-- A literal word of 0 or 1, as a `bool` local takes `true` or `false`. -/
def litBool : WExpr → Bool
  | .lit n => decide (n % wordSize ≤ 1)
  | _ => false

/-! ## Internal calls with `bool` parameters

An internal function whose parameters are words or `bool`s and whose returns are words: each
`bool` parameter's argument a word the facts bound by 1, which SolidCore binds as it is
(`Ty.coerceValue?` keeps a `bool` word of 0 or 1). It refuses a `bool` argument the erasure
cannot bound by 1. -/

/-- A parameter and its argument's word, for a call of word and `bool` parameters. -/
def wbArgOk (K : Facts) (p : BindingDecl) (v : WExpr) : Bool :=
  wordDecl p || ((match p.ty with | .bool => true | _ => false) && !p.isStorageRef &&
    decide (bound K v ≤ 1))

/-- Whether every parameter takes its argument's word, one argument per parameter. -/
def wbArgsOk (K : Facts) : List BindingDecl → List WExpr → Bool
  | [], [] => true
  | p :: ps, v :: vs => wbArgOk K p v && wbArgsOk K ps vs
  | _, _ => false

/-- A return of an internal call of word and `bool` returns: a word, or a `bool` (whose word
SolidCore's return checks is 0 or 1), not a storage reference. -/
def retWB (r : BindingDecl) : Bool :=
  wordDecl r || ((match r.ty with | .bool => true | _ => false) && !r.isStorageRef)

/-- Whether the end of a callee of word and `bool` returns returns words its returns take, each
`bool` one a word the facts bound by 1 (`wbArgsOk`): its named returns' words, or the returned
words. -/
def retWordsOk (K : Facts) (fn : InternalFunction) : Leaf → Bool
  | .normal S1 =>
    match fn.returns.mapM fun r => S1.word? r.name with
    | some ws => wbArgsOk K fn.returns ws
    | none => false
  | .returned S1 vs _ =>
    if vs = [] then
      match fn.returns.mapM fun r => S1.word? r.name with
      | some ws => wbArgsOk K fn.returns ws
      | none => false
    else wbArgsOk K fn.returns vs
  | _ => true

/-- `callLeaf` of a callee of word and `bool` returns, when its end returns words its returns
take. -/
def callLeafB (K : Facts) (fn : InternalFunction) (targets : List String) (S : SymState)
    (l : Leaf) : Option Br :=
  if retWordsOk K fn l then callLeaf fn targets S l else none

/-- The erasure of an internal call of word and `bool` parameters and word and `bool` returns,
its body erased by `rec`, as the call of word parameters is. -/
def eraseCallB (E : EraseEnv) (rec : Stmt → SymState → Option Br) (S : SymState)
    (fn : InternalFunction) (targets : List String) (args : List Expr) : Option Br :=
  if fn.returns.all retWB then do
    let (gs, vs) ← eraseExprs E.fields S args
    if wbArgsOk E.facts fn.params vs then do
      let S0 : SymState := { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs,
                             caller := S.caller, mem := S.mem, next := S.next }
      let b ← rec fn.body S0
      let b' ← b.bindLeaf (callLeafB E.facts fn targets S)
      some (guards gs b')
    else none
  else none

/-! ## Custom errors

`revert E(es)` of a custom error `E` the contract declares, whose arguments are static words:
each a `uint256` word, or an `address` word that fits in 160 bits on every path the facts hold on
(`errArgOk`, the rule `evFieldOk` applies to a log's fields). SolidCore evaluates the arguments in
order, then reverts with `RevertData.custom E` of their words, which the call returns ABI-encoded:
`E`'s selector, then the words. The erasure raises those bytes (`Leaf.raised`). It refuses an
error the contract does not declare, a dynamic or other argument type, an address it cannot
bound, and a selector that is not four bytes. -/

/-- An argument of a custom error the erasure raises, with its word. -/
def errArgOk (K : Facts) (ty : Ty) (w : WExpr) : Bool :=
  match ty with
  | .uint256 => true
  | .address => decide (bound K w < 2 ^ 160)
  | _ => false

/-- Whether every argument is one the erasure raises, one word per field. -/
def errArgsOk (K : Facts) : List Ty → List WExpr → Bool
  | [], [] => true
  | t :: ts, w :: ws => errArgOk K t w && errArgsOk K ts ws
  | _, _ => false

/-- The bytes of a custom error's revert data: its selector, then its argument words. -/
def errBytes (sel : Nat) (ws : List WExpr) : List OByte := litBytes 4 sel ++ ws.flatMap wordOBytes

/-- The erasure of `revert name(es)`: the arguments' overflow conditions, then the raised bytes. -/
def eraseRevert (E : EraseEnv) (S : SymState) (name : String) (es : List Expr) : Option Br := do
  let d ← E.errors.find? (fun d => d.name == name)
  let (gs, ws) ← eraseExprs E.fields S es
  if errArgsOk E.facts d.fields ws && decide (d.selector < 2 ^ 32) then
    some (guards gs (.leaf (.raised (errBytes d.selector ws))))
  else none

/-! ## `unchecked` blocks of the fragment

An `unchecked` block of the fragment is SafeMath's check of a wrapped result: one
`require((z = a op b) cmp c, msg)` whose local `z` takes the wrapped `a op b` (`+` or `-`
of locals, no overflow check) and whose condition compares it with `c` (`>=`, `<=` or
`!=`). SolidCore evaluates the right operand `c` first, then the assignment. -/

/-- The wrapping operators of an `unchecked` block of the fragment. -/
def wrapOf : BinaryOp → Option BinOp
  | .add => some .add
  | .sub => some .sub
  | .eq => some .eq
  | _ => none

/-- The exponent `j` of a constant power of two `2 ^ j`, `0 < j < 256`, when the word is one. -/
def powTwoOf? (n : Nat) : Option Nat :=
  let j := Nat.log2 (n % wordSize)
  if 0 < j ∧ j < 256 ∧ 2 ^ j = n % wordSize then some j else none

/-- The word of an expression of an `unchecked` block of the fragment: locals under `uint256`
cleanups and wrapping `+` and `-` of them, none of which reverts. -/
def wrapRead (S : SymState) : Expr → Option WExpr
  | .var x => S.word? x
  | .castOp .uintCleanup b e =>
    if b = 256 then wrapRead S e
    else if 0 < b ∧ b < 256 then (wrapRead S e).map fun v => .bin .and v (.lit (2 ^ b - 1))
    else none
  | .castOp .uintCast b e => if b = 256 then wrapRead S e else none
  -- `2 * x`, as solar strength-reduces it: `x + x`
  | .binary .mul (.word 2) r => (wrapRead S r).map fun v => .bin .add v v
  -- `2 ^ j ** x` for a constant power of two (`powTwoW`)
  | .binary .exp (.word n) r => do
    let j ← powTwoOf? n
    let v ← wrapRead S r
    some (powTwoW j v)
  | .binary op l r => do
    let o ← wrapOf op
    let vl ← wrapRead S l
    let vr ← wrapRead S r
    some (.bin o vl vr)
  | _ => none

/-- The word of `a >= b`, `a <= b` or `a != b`, with `<=` as solar compares, by `lt` of the
swapped operands. -/
def cmpOf : BinaryOp → WExpr → WExpr → Option WExpr
  | .ge, a, b => some (.un .iszero (.bin .lt a b))
  | .le, a, b => some (.un .iszero (.bin .lt b a))
  | .ne, a, b => some (.un .iszero (.bin .eq a b))
  | _, _, _ => none

/-- A `require` condition `(z = rhs) cmp c` of an `unchecked` block of the fragment: the local `z`,
its new word and the condition's word. -/
def uncheckedCond (S : SymState) : Expr → Option (String × WExpr × WExpr)
  | .binary cmp (.castOp .uintCleanup 256 (.assignment none none (.var z) rhs)) c => do
    let vc ← wrapRead S c
    let w ← wrapRead S rhs
    let v ← cmpOf cmp w vc
    some (z, w, v)
  | _ => none

/-- The erasure of the body of an `unchecked` block of the fragment: a block of one `require`
whose condition assigns a local, as SafeMath's `add` and `sub` check their wrapped result. -/
def eraseUnchecked (S : SymState) : Stmt → Option Br
  | .block [.requireStmt c r] => do
    let (z, w, v) ← uncheckedCond S.push c
    let L ← S.push.setW z w
    some (Br.mapS SymState.pop
      (.ite v (.leaf (.normal { S.push with scopes := L })) (.leaf (.reverted (failOf r)))))
  -- `unchecked { assert(c); }` on a wrapped condition
  | .block [.assertStmt c] => do
    let v ← wrapRead S.push c
    some (Br.mapS SymState.pop (.ite v (.leaf (.normal S.push)) (.leaf (.reverted (.panic 0x01)))))
  -- a block returning one wrapped word: `unchecked { return a + b; }`, its cleanups truncating
  | .block [.returnValues [e]] => do
    let v ← wrapRead S.push e
    some (Br.mapS SymState.pop (.leaf (.returned S.push [v] [])))
  | _ => none

/-! ### `unchecked` blocks of one storage write

`unchecked { m[k] = e; }`, `unchecked { x op= e; }` and `unchecked { m[k] op= e; }` of a
`uint256` state variable or mapping entry, `op` `+` or `-`: the words the wrapping operators of
the block compute (`wrapRead`), written with no overflow check, as OpenZeppelin's ERC20
`_update` moves balances. The block's other statements and other operators stay refused. -/

/-- The wrapping compound operators of an `unchecked` storage write. -/
def uwrapOf : BinaryOp → Option BinOp
  | .add => some .add
  | .sub => some .sub
  | _ => none

/-! ## Writes to a slot the facts bound below its field -/

/-- A word below `2 ^ n` has no bit of `clearMask 0 n`. -/
theorem and_clearMask_zero {x n : Nat} (hx : x < 2 ^ n) (hn : n ≤ 256) : x &&& clearMask 0 n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_clearMask 0 n i (by omega), Nat.zero_testBit]
  by_cases hi : n ≤ i
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))]
    simp
  · simp [hi]

/-- The write of `v` to the field at byte `off` of `bytes` bytes of slot `k`, whose word is `old`:
`writeField`, or, for a field at byte 0 of fewer than 32 bytes where the facts `K` bound the slot's
initial word `init k` and `old` below `2 ^ (8 * bytes)`, the field's masked word alone, since the
bits `writeField` keeps are zero there. Only a fact on `init k` itself (a clean sub-word slot,
`loneFacts`) gives that bound, so without one this is `writeField`. -/
def writeFieldK (K : Facts) (k : Nat) (old v : WExpr) (off bytes : Nat) : WExpr :=
  if off = 0 ∧ bytes < 32 ∧ K.bound (.init k) < 2 ^ (bytes * 8) ∧ bound K old < 2 ^ (bytes * 8) then
    .bin .and v (.lit (fieldMask bytes))
  else writeField old v off bytes

/-- On a call the facts hold on, `writeFieldK` is `writeField`. -/
theorem writeFieldK_eval {ρ : Val} {K : Facts} (h : K.Hold ρ) (k : Nat) (old v : WExpr)
    (off bytes : Nat) :
    (writeFieldK K k old v off bytes).eval ρ = (writeField old v off bytes).eval ρ := by
  unfold writeFieldK
  split
  · rename_i hc
    obtain ⟨rfl, hb, -, hold⟩ := hc
    have hx : old.eval ρ < 2 ^ (bytes * 8) := Nat.lt_of_le_of_lt (bound_sound h old) hold
    rw [writeField, if_neg (by omega)]
    simp only [↓reduceIte, WExpr.eval, BinOp.eval, Nat.zero_mul]
    rw [Nat.mod_eq_of_lt (clearMask_lt 0 (bytes * 8) (by omega)), and_clearMask_zero hx (by omega)]
    simp
  · rfl

/-- Unchecked cleanup of a wrapped increment/decrement word. -/
def incDecWrapU (cleanup? : Option ValueCleanup) (raw : WExpr) : Option WExpr :=
  match cleanup? with
  | none => some raw
  | some (.uint b) =>
    if b = 256 then some raw
    else if 0 < b ∧ b < 256 then some (.bin .and raw (.lit (2 ^ b - 1)))
    else none
  | _ => none

/-- The erasure of the one statement of an `unchecked` block that writes storage, in the block's
state `S`. -/
def eraseUStore (E : EraseEnv) (S : SymState) : Stmt → Option Br
  | .assign (.storageIndex x i) e => do
    let k ← mapOf? E.fields x
    let v ← wrapRead S e
    let key ← wrapRead S i
    some (.leaf (.normal { S with writes := S.writes.set (mkHash key (.lit k)) v }))
  | .exprStmt (.assignment (some op) (some (.uint 256)) (.storageRead .header x []) rhs) => do
    let (k, off, bytes) ← fieldOf? E.fields x
    let o ← uwrapOf op
    let v ← wrapRead S rhs
    let w := WExpr.bin o (readField (S.writes.read (.lit k)) off bytes) v
    some (.leaf (.normal
      { S with writes := S.writes.set (.lit k) (writeFieldK E.facts k (S.writes.read (.lit k)) w off bytes) }))
  | .exprStmt (.assignment (some op) (some (.uint 256)) (.storageRead .element x [idx]) rhs) => do
    let k ← mapOf? E.fields x
    let o ← uwrapOf op
    let v ← wrapRead S rhs
    let key ← wrapRead S idx
    let w := WExpr.bin o (S.writes.read (mkHash key (.lit k))) v
    some (.leaf (.normal { S with writes := S.writes.set (mkHash key (.lit k)) w }))
  | .exprStmt (.incDec op _ cleanup? target) => do
    let o ← uwrapOf op
    match target with
    | .var x => do
      let cur ← S.word? x
      let w ← incDecWrapU cleanup? (.bin o cur (.lit 1))
      let L ← S.setW x w
      some (.leaf (.normal { S with scopes := L }))
    | .storageRead .header x [] => do
      let (k, off, bytes) ← fieldOf? E.fields x
      let cur := readField (S.writes.read (.lit k)) off bytes
      let w ← incDecWrapU cleanup? (.bin o cur (.lit 1))
      some (.leaf (.normal
        { S with writes := S.writes.set (.lit k) (writeFieldK E.facts k (S.writes.read (.lit k)) w off bytes) }))
    | .storageRead .element x [idx] => do
      let k ← mapOf? E.fields x
      let key ← wrapRead S idx
      let cur := S.writes.read (mkHash key (.lit k))
      let w ← incDecWrapU cleanup? (.bin o cur (.lit 1))
      some (.leaf (.normal { S with writes := S.writes.set (mkHash key (.lit k)) w }))
    | _ => none
  | _ => none

/-- The erasure of an `unchecked` block of one storage write. -/
def eraseUncheckedW (E : EraseEnv) (S : SymState) : Stmt → Option Br
  | .block [s] => (eraseUStore E S.push s).map (Br.mapS SymState.pop)
  | _ => none

/-! ### `unchecked` blocks of one internal call

`unchecked { f(e1, ..., en); }` as the lowering hoists it: a block of a block of declarations of
the arguments, each a new `uint256` or `address` local of a literal, `msg.sender` or a word of the
wrapping operators of the block (`wrapReadL`), or a `bool` local of a literal 0 or 1, then the
call of those locals, whose callee runs checked (SolidCore's `Stmt.internalCall`), as
OpenZeppelin's ERC20 `_spendAllowance` calls `_approve`. The callee is erased as the call
of the checked fragment is; other statements in the block stay refused. -/

/-- The word of an argument declaration of an `unchecked` call. -/
def wrapReadL (S : SymState) : Expr → Option WExpr
  | .word n => some (.lit n)
  | .caller => some S.caller
  | e => wrapRead S e

/-- Whether a declaration of an `unchecked` call's argument binds its word as it is. -/
def declUOk (ty : Ty) (v : WExpr) : Bool :=
  wordTy ty || (match ty, v with
    | .bool, .lit n => decide (n % wordSize ≤ 1)
    | _, _ => false)

/-- The state after the argument declarations of an `unchecked` call. -/
def declsU (S : SymState) : List Stmt → Option SymState
  | [] => some S
  | .varDecl ty x (some e) :: rest => do
    let v ← wrapReadL S e
    if declUOk ty v && S.tags.get x == .word then
      declsU { S with scopes := S.scopes.declare x v } rest
    else none
  | _ => none

/-- Whether an argument is a local. -/
def isVarArg : Expr → Bool
  | .var _ => true
  | _ => false

/-- The erasure of the inner block `ss` of an `unchecked` call, the call erased by `rec`. -/
def eraseUCall (rec : Stmt → SymState → Option Br) (S : SymState) (ss : List Stmt) : Option Br :=
  match ss.reverse with
  | .captureReturn names (.internalCall targets callee args) :: rdecls =>
    if args.all isVarArg then do
      let S2 ← declsU S.push.push rdecls.reverse
      let b ← rec (.internalCall targets callee args) S2
      let b' ← b.bindLeaf (captureLeaf names)
      some ((b'.mapS SymState.pop).mapS SymState.pop)
    else none
  | _ => none

/-- Whether a word is written as a sign extension from `b` bits (`sextW b x`). -/
def isSextOf (b : Nat) : WExpr → Bool
  | .bin .sub (.bin .and (.bin .add _ (.lit h)) (.lit m)) (.lit h') =>
    h == 2 ^ (b - 1) && m == 2 ^ b - 1 && h' == 2 ^ (b - 1)
  | _ => false

/-- SolidCore's `intCast b` of a signed word: its sign extension from `b` bits, kept as it is when it
is one already, as solar keeps it. -/
def sextCast (b : Nat) (v : WExpr) : WExpr := if isSextOf b v then v else sextW b v

/-- The word of a signed expression of an `unchecked` block: a signed literal or local, its cleanup to
`b` bits (unchecked, the sign extension), a word literal cast to `int b`, and a wrapping `+` of
them; none reverts. -/
def wrapReadI (S : SymState) : Expr → Option WExpr
  | .intWord n => some (.lit n)
  | .var x => if S.tags.get x = .int then Scopes.get? S.scopes x else none
  | .castOp .intCleanup b e => do
    let v ← wrapReadI S e
    if b = 256 then some v else if 0 < b ∧ b < 256 then some (sextCast b v) else none
  | .castOp .intCast b (.word n) => if 0 < b ∧ b < 256 then some (sextCast b (.lit n)) else none
  | .binary .add l r => do
    let vl ← wrapReadI S l
    let vr ← wrapReadI S r
    some (.bin .add vl vr)
  | _ => none

/-- The body of an `unchecked` block that assigns a signed local a wrapped signed word:
`unchecked { x = x + 1; }` on an `int8`. -/
def eraseUncheckedI (S : SymState) : Stmt → Option Br
  | .block [.assign (.var x) (.castOp k b e)] =>
    if S.tags.get x = .int then do
      let v ← wrapReadI S.push (.castOp k b e)
      let L ← Scopes.set S.push.scopes x v
      some (Br.mapS SymState.pop (.leaf (.normal { S.push with scopes := L })))
    else none
  | _ => none

/-- SolidCore's checked signed `op` (`/` or `%`) of two constant words, when it neither reverts nor
leaves a word outside `2 ^ 256`: the erasure folds it to that constant, as solar does. -/
def intFold (op : BinaryOp) : Option WExpr → Option WExpr → Option WExpr
  | some (.lit a), some (.lit b) =>
    match BinaryOp.apply true op (.int (a % wordSize)) (.int (b % wordSize)) with
    | .ok (.int w) => if w < wordSize then some (.lit w) else none
    | _ => none
  | _, _ => none

/-- A pure unsigned word operand that `intCast` can reinterpret as signed. -/
def wordAtom (S : SymState) : Expr → Option WExpr
  | .word n => some (.lit n)
  | .var x => if S.tags.get x = .word then Scopes.get? S.scopes x else none
  | .castOp .uintCleanup 256 e => wordAtom S e
  | _ => none

/-- The word of a signed expression of the fragment: a signed literal, a local the state holds as
a signed word, or the 256-bit signed cleanup of one, none of which reverts. SolidCore holds each as
`Value.int` of the word. -/
def eraseIntExpr (S : SymState) : Expr → Option WExpr
  | .intWord n => some (.lit n)
  | .var x => if S.tags.get x = .int then Scopes.get? S.scopes x else none
  | .castOp .intCleanup 256 e => eraseIntExpr S e
  | .castOp .intCast b e => do
    let v ← match eraseIntExpr S e with | some v => some v | none => wordAtom S e
    if b = 256 then some v else if 0 < b ∧ b < 256 then some (sextCast b v) else none
  | .binary .div l r => intFold .div (eraseIntExpr S l) (eraseIntExpr S r)
  | .binary .mod l r => intFold .mod (eraseIntExpr S l) (eraseIntExpr S r)
  | _ => none

theorem intFold_spec {op : BinaryOp} {x y : Option WExpr} {v : WExpr} (h : intFold op x y = some v) :
    ∃ a b w, x = some (.lit a) ∧ y = some (.lit b) ∧
      BinaryOp.apply true op (.int (a % wordSize)) (.int (b % wordSize)) = .ok (.int w) ∧
      w < wordSize ∧ v = .lit w := by
  unfold intFold at h
  split at h
  · rename_i a b
    split at h
    · rename_i w hw
      split at h
      · rename_i hlt
        simp only [Option.some.injEq] at h
        exact ⟨a, b, w, rfl, rfl, hw, hlt, h.symm⟩
      · simp at h
    · simp at h
  · simp at h

/-- A returned signed expression: a checked signed `l + r` of signed expressions, its overflow check
`saddGuard` (which panics with `0x11`) and the sum; any other signed expression with no check. -/
def eraseIntG (S : SymState) : Expr → Option (List WExpr × WExpr)
  | .castOp .intCleanup 256 e => eraseIntG S e
  | .castOp .intCleanup b e =>
    if 0 < b ∧ b < 256 then (eraseIntExpr S e).map fun v => ([sextGuard b v], v) else none
  | .binary .add l r => do
    let vl ← eraseIntExpr S l
    let vr ← eraseIntExpr S r
    some ([saddGuard vl vr], .bin .add vl vr)
  | e => (eraseIntExpr S e).map fun v => ([], v)

/-- A list of returned signed expressions, left to right, with their checks. -/
def eraseIntGs (S : SymState) : List Expr → Option (List WExpr × List WExpr)
  | [] => some ([], [])
  | e :: es => do
    let (g, v) ← eraseIntG S e
    let (gs, vs) ← eraseIntGs S es
    some (g ++ gs, v :: vs)

/-- The erasure of the right side of an assignment to a signed local: a checked cleanup to `b`
bits of a signed expression, its range check `sextGuard b v` (which panics with `0x11`) and its
value `v`, which the check leaves unchanged; no check for `b = 256`. -/
def eraseIntCleaned (S : SymState) : Expr → Option (List WExpr × WExpr)
  | .castOp .intCleanup b e =>
    if 0 < b ∧ b < 256 then (eraseIntExpr S e).map fun v => ([sextGuard b v], v)
    else (eraseIntExpr S (.castOp .intCleanup b e)).map fun v => ([], v)
  | .var x => (eraseIntExpr S (.var x)).map fun v => ([], v)
  | _ => none

/-! ## Inline assembly of the fragment

`eraseYul` erases an inline assembly block (`Stmt.yul refs body`) of straight-line Yul: `let`,
assignments to Yul variables and to the block's locals, `sstore`, `mstore` of a word at `0x00`
or `0x20`, and nested blocks, over literals, Yul variables, the block's locals and literals, the
word operations of `BinOp` and `UnOp`, `sload`, `caller`, `mload` of a word the block stored at
`0x00` or `0x20`, and `keccak256(0x00, 0x40)` of both, which is `WExpr.hash` (a mapping's
slot). The block's Yul variables are locals of the scope it pushes, under `Yul.varKey`, as
SolidCore holds them. It refuses the rest of the Yul fragment (`if`, `switch`, `for`, `mod`,
`calldataload`, slot references), which SolidCore's semantics runs. Each step takes one unit of
the fuel SolidCore's `yulExecList` takes for it, so an erased block never runs out of fuel. -/

/-- The scratch words an erased block wrote: at `0x00` and at `0x20`. -/
structure YMem where
  m0 : Option WExpr := none
  m1 : Option WExpr := none
  deriving DecidableEq, Repr

/-- The Yul word operations of `BinOp`. -/
def yulBinOf : YOp → Option BinOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | .lt => some .lt
  | .gt => some .gt
  | .eq => some .eq
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | .shl => some .shl
  | .shr => some .shr
  | .byte => some .byte
  | .mod => some .mod
  | _ => none

/-- The Yul word operations of `UnOp`. -/
def yulUnOf : YOp → Option UnOp
  | .iszero => some .iszero
  | .not => some .not
  | _ => none

/-- The slot of the state variable `x`, when it is a storage field of a word's slot. -/
def yulSlotOf? (fields : List StorageField) (x : String) : Option Nat :=
  match fields.find? (fun f => f.name == x) with
  | some f => if f.slot < wordSize then some f.slot else none
  | none => none

/-- The word of the block's `i`-th reference: a local's (a word, a signed word's two's complement
or a `bytes32`, which Yul reads as they are; a local of any other tag, such as a storage pointer,
is not a word here), a literal's, or a state variable's slot. -/
def yulRefWord (fields : List StorageField) (refs : List Expr) (S : SymState) (i : Nat) :
    Option WExpr :=
  match refs[i]? with
  | some (.var y) =>
    match S.tags.get y with
    | .word | .int | .bytes32 => Scopes.get? S.scopes y
    | _ => none
  | some (.word n) => some (.lit n)
  | some (.storageSlot x) => (yulSlotOf? fields x).map .lit
  | _ => none

/-- A binary word operation's erasure, its operands erased by `rec`. -/
def yulBinErase (rec : YExpr → Option WExpr) (op : YOp) : List YExpr → Option WExpr
  | [a, b] => do
    let o ← yulBinOf op
    let va ← rec a
    let vb ← rec b
    some (.bin o va vb)
  | _ => none

/-- A unary word operation's erasure, its operand erased by `rec`. -/
def yulUnErase (rec : YExpr → Option WExpr) (op : YOp) : List YExpr → Option WExpr
  | [a] => do
    let o ← yulUnOf op
    let va ← rec a
    some (.un o va)
  | _ => none

/-- `mload` of a word the block stored at `0x00` or `0x20`. -/
def yulMloadErase (M : YMem) : List YExpr → Option WExpr
  | [.lit o] => if o = 0 then M.m0 else if o = 32 then M.m1 else none
  | _ => none

/-- `keccak256(0x00, 0x40)` of the two words the block stored. -/
def yulKeccakErase (M : YMem) : List YExpr → Option WExpr
  | [.lit o, .lit l] =>
    if o = 0 ∧ l = 64 then do
      let a ← M.m0
      let b ← M.m1
      some (.hash a b)
    else none
  | _ => none

/-- `caller()`. -/
def yulCallerErase (S : SymState) : List YExpr → Option WExpr
  | [] => some S.caller
  | _ => none

/-- `sload(k)`: the word the writes leave in the slot. -/
def yulSloadErase (S : SymState) (rec : YExpr → Option WExpr) : List YExpr → Option WExpr
  | [a] => (rec a).map S.writes.read
  | _ => none

/-- The erasure of a call of a builtin, its arguments erased by `rec`. -/
def eraseYulCall (S : SymState) (M : YMem) (rec : YExpr → Option WExpr) :
    YOp → List YExpr → Option WExpr
  | .mload, args => yulMloadErase M args
  | .keccak256, args => yulKeccakErase M args
  | .caller, args => yulCallerErase S args
  | .sload, args => yulSloadErase S rec args
  | .iszero, args => yulUnErase rec .iszero args
  | .not, args => yulUnErase rec .not args
  | .sstore, _ | .mstore, _ | .calldataload, _ => none
  | op, args => yulBinErase rec op args

/-- The erasure of a Yul expression of the fragment with fuel `k`. -/
def eraseYulExpr (fields : List StorageField) (refs : List Expr) (S : SymState) (M : YMem) :
    Nat → YExpr → Option WExpr
  | 0, _ => none
  | _ + 1, .lit n => some (.lit n)
  | _ + 1, .var x => S.word? (SolidCore.Solidity.Yul.varKey x)
  | _ + 1, .ext i => yulRefWord fields refs S i
  | k + 1, .call op args => eraseYulCall S M (eraseYulExpr fields refs S M k) op args

/-- The state after declaring the Yul variable `x` with the word `v`, when its name is a word's. -/
def yulDeclare (S : SymState) (x : String) (v : WExpr) : Option SymState :=
  if S.tags.get (SolidCore.Solidity.Yul.varKey x) = .word then
    some { S with scopes := S.scopes.declare (SolidCore.Solidity.Yul.varKey x) v }
  else none

/-- The local an assignment's target writes: a Yul variable's, or the referenced local. -/
def yulTargetName (refs : List Expr) : YTarget → Option String
  | .var x => some (SolidCore.Solidity.Yul.varKey x)
  | .ext i =>
    match refs[i]? with
    | some (.var y) => some y
    | _ => none

/-- `sstore(k, v)` and `mstore(o, v)` at `0x00` or `0x20`, their operands erased by `rec`. -/
def eraseYulEffect (S : SymState) (M : YMem) (rec : YExpr → Option WExpr) :
    YExpr → Option (SymState × YMem)
  | .call .sstore [k, v] => do
    let vk ← rec k
    let vv ← rec v
    some ({ S with writes := S.writes.set vk vv }, M)
  | .call .mstore [.lit o, v] => do
    let vv ← rec v
    if o = 0 then some (S, { M with m0 := some vv })
    else if o = 32 then some (S, { M with m1 := some vv })
    else none
  | _ => none

mutual

/-- The erasure of a Yul statement of the fragment with fuel `n`, as SolidCore's `yulExec`. -/
def eraseYulStmt (fields : List StorageField) (refs : List Expr) :
    Nat → YStmt → SymState × YMem → Option (SymState × YMem)
  | 0, _, _ => none
  | _ + 1, .letVar x none, (S, M) => do
    let S' ← yulDeclare S x (.lit 0)
    some (S', M)
  | n + 1, .letVar x (some e), (S, M) => do
    let v ← eraseYulExpr fields refs S M n e
    let S' ← yulDeclare S x v
    some (S', M)
  | n + 1, .assign t e, (S, M) => do
    let v ← eraseYulExpr fields refs S M n e
    let y ← yulTargetName refs t
    let L ← S.setW y v
    some ({ S with scopes := L }, M)
  | n + 1, .expr e, (S, M) => eraseYulEffect S M (eraseYulExpr fields refs S M n) e
  | n + 1, .block body, SM => eraseYulList fields refs n body SM
  | _ + 1, .ifStmt _ _, _ | _ + 1, .switch _ _ _, _ | _ + 1, .forLoop _ _ _ _, _
  | _ + 1, .brk, _ | _ + 1, .cont, _ => none

/-- The erasure of Yul statements in order, as SolidCore's `yulExecList`. -/
def eraseYulList (fields : List StorageField) (refs : List Expr) :
    Nat → List YStmt → SymState × YMem → Option (SymState × YMem)
  | _, [], SM => some SM
  | 0, _ :: _, _ => none
  | n + 1, s :: rest, SM => do
    let SM' ← eraseYulStmt fields refs n s SM
    eraseYulList fields refs n rest SM'

end

/-- Whether every reference of a block is a local, a literal or a state variable's slot, which
the erasure reads. -/
def yulRefsOk (fields : List StorageField) (refs : List Expr) : Bool :=
  refs.all fun e => match e with
    | .var _ | .word _ => true
    | .storageSlot x => (yulSlotOf? fields x).isSome
    | _ => false

/-- The erasure of an inline assembly block of the fragment with fuel `n`: the state after it,
its Yul variables' scope popped. -/
def eraseYul (fields : List StorageField) (n : Nat) (refs : List Expr) (body : List YStmt)
    (S : SymState) : Option SymState :=
  if yulRefsOk fields refs then do
    let (S', _) ← eraseYulList fields refs n body (S.push, {})
    some S'.pop
  else none

/-- Interpret a branch only when every test it actually takes folds to a
literal word. Test the reduced word, not the unreduced natural number. -/
def Br.selected : Br → Option Leaf
  | .leaf l => some l
  | .ite c t e => do
    let n ← c.norm.lit?
    if n % wordSize = 0 then e.selected else t.selected

theorem Br.eval_selected (ρ : Val) {l : Leaf} : ∀ b : Br, b.selected = some l → b.eval ρ = l
  | .leaf a => fun h => Option.some.inj h
  | .ite c t e => by
    intro h
    simp only [Br.selected, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, hit⟩ := h
    rw [Br.eval, ← WExpr.eval_norm, WExpr.eq_of_lit? hn, WExpr.eval]
    split at hit
    · rw [ite_eq_left ‹_›]
      exact Br.eval_selected ρ e hit
    · rw [ite_eq_right ‹_›]
      exact Br.eval_selected ρ t hit

/-- Probe with distinct end markers. A failed arithmetic check returns a
panic, not either marker. Unknown choices retain both original arms. -/
def knownCond (fields : List StorageField) (S : SymState) (c : Expr) : Option Bool := do
  let b ← condBr fields S c (.leaf (.normal S)) (.leaf (.reverted .empty))
  match ← b.selected with
  | .normal _ => some true
  | .reverted .empty => some false
  | _ => none

/-- When a call has a known base case, erasing both arms would keep
expanding the recursive arm even after reaching that case. Only drop an
arm when the condition and the checks on its path fold to a decision. -/
def eraseChoice (fields : List StorageField) (S : SymState) (c : Expr)
    (t e : Stmt) (erase : Stmt → SymState → Option Br) : Option Br :=
  match knownCond fields S c with
  | some take => erase (if take then t else e) S
  | none => do
    let bt ← erase t S
    let be ← erase e S
    condBr fields S c bt be

/-- The cleanup range guard of a checked increment/decrement: none for an uncleaned 256-bit
target, or `cleanupGuard b w` for a `uint b` cleanup. -/
def incDecCleanup (cleanup? : Option ValueCleanup) (w : WExpr) : Option (List WExpr) :=
  match cleanup? with
  | none => some []
  | some (.uint b) => cleanupGuard b w
  | _ => none

/-- Erase a checked `++` / `--` (prefix or postfix, optional `uint b` cleanup) on a word local,
a `uint` storage field, or a `uint256` mapping entry. Returns `(guards, resultWord, nextState)`. -/
def eraseIncDec (E : EraseEnv) (S : SymState) (op : BinaryOp) (ret : Bool)
    (cleanup? : Option ValueCleanup) (target : Expr) : Option (List WExpr × WExpr × SymState) := do
  let o ← binOf op
  match target with
  | .var x => do
    let cur ← S.word? x
    let w := WExpr.bin o cur (.lit 1)
    let cg ← incDecCleanup cleanup? w
    let L ← S.setW x w
    some ((overflow o cur (.lit 1)).toList ++ cg, if ret then cur else w, { S with scopes := L })
  | .storageRead .header x [] => do
    let (k, off, bytes) ← fieldOf? E.fields x
    let cur := readField (S.writes.read (.lit k)) off bytes
    let w := WExpr.bin o cur (.lit 1)
    let cg ← incDecCleanup cleanup? w
    some ((overflow o cur (.lit 1)).toList ++ cg, if ret then cur else w,
      { S with writes := S.writes.set (.lit k) (writeFieldK E.facts k (S.writes.read (.lit k)) w off bytes) })
  | .storageRead .element x [idx] => do
    let k ← mapOf? E.fields x
    let (gi, key) ← eraseExpr E.fields S idx
    let cur := S.writes.read (mkHash key (.lit k))
    let w := WExpr.bin o cur (.lit 1)
    let cg ← incDecCleanup cleanup? w
    some (gi ++ (overflow o cur (.lit 1)).toList ++ cg, if ret then cur else w,
      { S with writes := S.writes.set (mkHash key (.lit k)) w })
  | _ => none

/-- The erasure of a statement of the fragment with fuel `n`, the fuel SolidCore runs it with:
skips, blocks (a scope each), assignments to locals and to storage fields, compound assignments
to storage fields (`v += x`, `w ^= x`: the operation's overflow check, then the cleanup's range
check), increments and decrements of locals/storage fields/mappings (`v++`, `--v`),
expression statements of an expression of the fragment (`y;`: its overflow checks, then
the state unchanged), returns, `if`, panics and SafeMath's `unchecked` blocks
(`eraseUnchecked`). -/
def eraseStmt (E : EraseEnv) : Nat → Stmt → SymState → Option Br
  | 0, _, _ => none
  | n + 1, s, S =>
    match s with
    | .skip => some (.leaf (.normal S))
    | .block ss => do
      let b ← eraseSeq (eraseStmt E n) ss S.push
      some (b.mapS SymState.pop)
    | .assign (.var x) e =>
      if S.tags.get x = .int then do
        let (gs, v) ← eraseIntCleaned S e
        let L ← Scopes.set S.scopes x v
        some (guards gs (.leaf (.normal { S with scopes := L })))
      -- a `bytes32` the fragment computes (`eraseB32`) to a `bytes32` local
      else if S.tags.get x = .bytes32 then
        match eraseB32 E.fields S e with
        | some h => do
          let L ← Scopes.set S.scopes x h
          some (.leaf (.normal { S with scopes := L }))
        -- a hash whose struct argument writes a memory array's word (`encTupEff?`)
        | none => do
          let (id, ws, h) ← encTupEff? E.fields S e
          let L ← Scopes.set S.scopes x h
          some (.leaf (.normal { S with scopes := L, mem := (id, ws) :: S.mem }))
      else
        match e with
        | .incDec op ret cleanup? target => do
          let (gs, v, S1) ← eraseIncDec E S op ret cleanup? target
          let L ← S1.setW x v
          some (guards gs (.leaf (.normal { S1 with scopes := L })))
        | _ => do
          let (gs, v) ← eraseExpr E.fields S e
          let L ← S.setW x v
          some (guards gs (.leaf (.normal { S with scopes := L })))
    | .assign (.storage x) e =>
      match storeFieldOf? E.fields x with
      -- an unsigned word field or an `address` field: the word into its bytes
      | some (k, off, bytes) =>
        match e with
        | .incDec op ret cleanup? target => do
          let (gs, v, S1) ← eraseIncDec E S op ret cleanup? target
          some (guards gs (.leaf (.normal
            { S1 with writes := S1.writes.set (.lit k) (writeFieldK E.facts k (S1.writes.read (.lit k)) v off bytes) })))
        | _ => do
          let (gs, v) ← eraseExpr E.fields S e
          some (guards gs (.leaf (.normal
            { S with writes := S.writes.set (.lit k) (writeFieldK E.facts k (S.writes.read (.lit k)) v off bytes) })))
      -- a `bool` field: a word the facts bound by 1 into its byte
      | none => do
        let (k, off) ← boolFieldOf? E.fields x
        let (gs, v) ← eraseExpr E.fields S e
        if bound E.facts v ≤ 1 then
          some (guards gs (.leaf (.normal
            { S with writes := S.writes.set (.lit k) (writeFieldK E.facts k (S.writes.read (.lit k)) v off 1) })))
        else none
    | .exprStmt (.assignment op? cleanup? (.storageRead .header x []) rhs) => do
      let (k, off, bytes) ← fieldOf? E.fields x
      let (gs, v) ← eraseExpr E.fields S rhs
      match op?, cleanup? with
      | none, none =>
        some (guards gs (.leaf (.normal
          { S with writes := S.writes.set (.lit k) (writeFieldK E.facts k (S.writes.read (.lit k)) v off bytes) })))
      | some op, some (.uint b) => do
        let o ← binOf op
        let w := WExpr.bin o (readField (S.writes.read (.lit k)) off bytes) v
        let cg ← cleanupGuard b w
        some (guards (gs ++ (overflow o (readField (S.writes.read (.lit k)) off bytes) v).toList ++ cg)
          (.leaf (.normal
            { S with writes := S.writes.set (.lit k) (writeFieldK E.facts k (S.writes.read (.lit k)) w off bytes) })))
      | _, _ => none
    | .exprStmt (.assignment (some op) (some (.uint b)) (.storageRead .element x [idx]) rhs) => do
      let k ← mapOf? E.fields x
      let (gs, v) ← eraseExpr E.fields S rhs
      let (gi, key) ← eraseExpr E.fields S idx
      let o ← binOf op
      let w := WExpr.bin o (S.writes.read (mkHash key (.lit k))) v
      let cg ← cleanupGuard b w
      some (guards (gs ++ gi ++ (overflow o (S.writes.read (mkHash key (.lit k))) v).toList ++ cg)
        (.leaf (.normal { S with writes := S.writes.set (mkHash key (.lit k)) w })))
    | .exprStmt (.incDec op ret cleanup? target) => do
      let (gs, _, S') ← eraseIncDec E S op ret cleanup? target
      some (guards gs (.leaf (.normal S')))
    | .exprStmt e => do
      let (gs, _) ← eraseExpr E.fields S e
      some (guards gs (.leaf (.normal S)))
    | .varDecl ty x init =>
      if wordTy ty ∧ S.tags.get x = .word then
        match init with
        | none => some (.leaf (.normal { S with scopes := S.scopes.declare x (.lit 0) }))
        | some e =>
          match e with
          | .incDec op ret cleanup? target => do
            let (gs, v, S1) ← eraseIncDec E S op ret cleanup? target
            some (guards gs (.leaf (.normal { S1 with scopes := S1.scopes.declare x v })))
          | _ => do
            let (gs, v) ← eraseExpr E.fields S e
            some (guards gs (.leaf (.normal { S with scopes := S.scopes.declare x v })))
      else
        match ty with
        | .int256 =>
          if Scopes.get? S.scopes x = none then
            match init with
            | none => some (.leaf (.normal
                { S with scopes := S.scopes.declare x (.lit 0), tags := (x, .int) :: S.tags }))
            | some e => do
              let (gs, v) ← eraseIntG S e
              some (guards gs (.leaf (.normal { S with scopes := S.scopes.declare x v, tags := (x, .int) :: S.tags })))
          else none
        | .bool =>
          if S.tags.get x = .word then
            match init with
            | none => some (.leaf (.normal { S with scopes := S.scopes.declare x (.lit 0) }))
            | some e => do
              let (gs, v) ← eraseExpr E.fields S e
              if boolish v || litBool v || decide (bound E.facts v ≤ 1) then
                some (guards gs (.leaf (.normal { S with scopes := S.scopes.declare x v })))
              else none
          else none
        -- `bytes32 h = e` of a `bytes32` the fragment computes (`eraseB32`): a new `bytes32` local
        | _ =>
          if b32Ty ty ∧ Scopes.get? S.scopes x = none then
            match init with
            | none => some (.leaf (.normal
                { S with scopes := S.scopes.declare x (.lit 0), tags := (x, .bytes32) :: S.tags }))
            | some e => do
              let h ← eraseB32 E.fields S e
              some (.leaf (.normal
                { S with scopes := S.scopes.declare x h, tags := (x, .bytes32) :: S.tags }))
          else none
    | .returnValues es =>
      match encRet? E.fields S es with
      | some h => some (.leaf (.returned S [h] [.bytes32]))
      | none =>
      match es with
      | [.incDec op ret cleanup? target] => do
        let (gs, v, S1) ← eraseIncDec E S op ret cleanup? target
        some (guards gs (.leaf (.returned S1 [v] [])))
      | _ =>
      match eraseExprs E.fields S es with
      | some (gs, vs) => some (guards gs (.leaf (.returned S vs [])))
      | none => do
        let (gs, vs) ← eraseIntGs S es
        some (guards gs (.leaf (.returned S vs (vs.map fun _ => .int))))
    | .ifElse c t e => eraseChoice E.fields S c t e (eraseStmt E n)
    | .panic code => some (.leaf (.reverted (.panic code)))
    | .requireStmt c r => condBr E.fields S c (.leaf (.normal S)) (.leaf (.reverted (failOf r)))
    | .assertStmt c => condBr E.fields S c (.leaf (.normal S)) (.leaf (.reverted (.panic 0x01)))
    | .revertError r => some (.leaf (.reverted (failOf r)))
    | .assign (.storageIndex x i) e => do
      let (gs, v) ← eraseExpr E.fields S e
      let (gi, key) ← eraseExpr E.fields S i
      match mapOf? E.fields x with
      | some k =>
        some (guards (gs ++ gi) (.leaf (.normal { S with writes := S.writes.set (mkHash key (.lit k)) v })))
      | none =>
        match boolMapOf? E.fields x with
        | some k =>
          if bound E.facts v ≤ 1 then
            some (guards (gs ++ gi)
              (.leaf (.normal { S with writes := S.writes.set (mkHash key (.lit k)) v })))
          else none
        -- `a[j] = e` of a fixed-size array of words at a constant index below its length: the
        -- word to the slot `slot + j`
        | none => do
          let (k, n) ← arrOf? E.fields x
          let j ← litOf? key
          if gi = [] ∧ j < n then
            some (guards (gs ++ gi) (.leaf (.normal { S with writes := S.writes.set (.lit (k + j)) v })))
          else none
    | .assign (.index (.storageIndex x i1) i2) e => do
      let k ← map2Of? E.fields x
      let (gs, v) ← eraseExpr E.fields S e
      let (g1, k1) ← eraseExpr E.fields S i1
      let (g2, k2) ← eraseExpr E.fields S i2
      some (guards (gs ++ g1 ++ g2)
        (.leaf (.normal { S with writes := S.writes.set (mkHash k2 (mkHash k1 (.lit k))) v })))
    | .internalCall targets callee args => do
      let fn ← E.tbl.lookup? callee
      if fn.params.all wordDecl && fn.returns.all wordDecl && args.length = fn.params.length then
        let (gs, vs) ← eraseExprs E.fields S args
        let b ← eraseStmt E n fn.body { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller, mem := S.mem, next := S.next }
        let b' ← b.bindLeaf (callLeaf fn targets S)
        some (guards gs b')
      else if fn.params.all intDecl && fn.returns.all intDecl && args.length = fn.params.length then do
        let vs ← args.mapM (eraseIntExpr S)
        let b ← eraseStmt E n fn.body
          { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller,
            tags := intTags fn, mem := S.mem, next := S.next }
        b.bindLeaf (callLeafI fn targets S)
      else if memCallOk fn args then do
        let (gs, vs) ← eraseArgsM E.fields S fn.params args
        let b ← eraseStmt E n fn.body
          { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller,
            tags := memTags fn, mem := S.mem, next := S.next }
        let b' ← b.bindLeaf (callLeaf fn targets S)
        some (guards gs b')
      else if refCallOk fn args then do
        let (gs, vs) ← eraseExprs E.fields S args
        if wbArgsOk E.facts fn.params vs then do
          let b ← eraseStmt E n fn.body
            { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller,
              tags := refTags fn, mem := S.mem, next := S.next }
          let b' ← b.bindLeaf (callLeafR fn targets S)
          some (guards gs b')
        else none
      else eraseCallB E (eraseStmt E n) S fn targets args
    | .captureReturn names body => do
      let b ← eraseStmt E n body S
      b.bindLeaf (captureLeaf names)
    | .emitEvent name es => do
      let decl ← E.events.find? (fun d => d.name == name)
      let t ← decl.topic?
      let sched := emitSchedule (emitFlags (some decl) es) es.length
      let (gs, svs) ← eraseExprs E.fields S (sched.filterMap (fun i => es[i]?))
      let ws := unschedule sched svs es.length
      if evOk E.facts decl.fields ws then
        some (guards gs (.leaf (.normal { S with logs := S.logs ++
          [⟨.lit t :: evTopics decl.fields ws, (evData decl.fields ws).flatMap wordOBytes⟩] })))
      else none
    | .unchecked body =>
      if 2 ≤ n then
        (((eraseUnchecked S body).orElse fun _ => eraseUncheckedI S body).orElse fun _ =>
          eraseUncheckedW E S body).orElse fun _ =>
          match n, body with
          | k + 3, .block [.block ss] => eraseUCall (eraseStmt E k) S ss
          | _, _ => none
      else none
    -- `T[n] memory a;` of words: a new local referring to a new memory object of `n` zero words at
    -- the next memory id
    | .memoryVarDecl ty x none => do
      let nw ← fixedWords? ty
      let k ← S.next
      if Scopes.get? S.scopes x = none ∧ k < wordSize then
        some (.leaf (.normal
          { S with scopes := S.scopes.declare x (.lit k), tags := (x, .mref) :: S.tags,
                   mem := (k, List.replicate nw (.lit 0)) :: S.mem, next := some (k + 1) }))
      else none
    -- `T[n] memory b = a` of a memory array `a`: a new local referring to the same object
    | .memoryVarDecl ty x (some (.var a)) =>
      -- `S memory b = a` of a calldata struct `a` of one word: a new local referring to a new
      -- memory object, its copy, which the erasure does not track (no word of it is read)
      if S.tags.get a = .tup1 then do
        let _ ← Scopes.get? S.scopes a
        let k ← S.next
        if tup1Ty ty ∧ Scopes.get? S.scopes x = none ∧ k < wordSize ∧ S.mem.lookup k = none then
          some (.leaf (.normal
            { S with scopes := S.scopes.declare x (.lit k), tags := (x, .mref) :: S.tags,
                     next := some (k + 1) }))
        else none
      else do
      let _ ← fixedWords? ty
      let id ← S.mref? a
      if Scopes.get? S.scopes x = none then
        some (.leaf (.normal
          { S with scopes := S.scopes.declare x (.lit id), tags := (x, .mref) :: S.tags }))
      else none
    -- a memory array parameter's localization, of a local that already refers to a memory object:
    -- nothing
    | .memoryLocalize _ x => if (S.mref? x).isSome then some (.leaf (.normal S)) else none
    -- `a.pop()` of a dynamic array of words: Panic(0x31) on an empty array; otherwise the last
    -- element's slot cleared, then the length one less, in SolidCore's order
    | .storageArrayPop x => do
      let k ← dynOf? E.fields x
      let len := S.writes.read (.lit k)
      let nl := WExpr.bin .sub len (.lit 1)
      some (.ite (.bin .eq len (.lit 0)) (.leaf (.reverted (.panic 0x31)))
        (.leaf (.normal { S with writes :=
          ((S.writes.set (.bin .add nl (.lit (dynamicArrayDataSlot k))) (.lit 0)).set (.lit k) nl) })))
    -- `T storage p = a`: a new local no scope holds yet, a pointer to the whole state variable `a`
    | .storageAlias p t =>
      if Scopes.get? S.scopes p = none then
        some (.leaf (.normal
          { S with scopes := S.scopes.declare p (.lit 0), tags := (p, .sref t) :: S.tags }))
      -- the uninitialized storage return target over a pointer to a struct in an outer scope: a
      -- pointer of the same tag whose word is 0
      else
        match S.tags.get p with
        | .sptr _ =>
          if t = uninitializedStorageReturnTarget then
            some (.leaf (.normal { S with scopes := S.scopes.declare p (.lit 0) }))
          else none
        | _ => none
    -- `T storage p = q` of a pointer `q` to a whole state variable: the same pointer
    | .storageAliasFrom p q =>
      match S.ref? q with
      | some t =>
        if Scopes.get? S.scopes p = none then
          some (.leaf (.normal
            { S with scopes := S.scopes.declare p (.lit 0), tags := (p, .sref t) :: S.tags }))
        else none
      -- of a pointer `q` to a struct: the same pointer, as a new local or over a pointer of the same
      -- tag in an outer scope
      | none => do
        let (n, m) ← S.ptr? q
        if Scopes.get? S.scopes p = none then
          some (.leaf (.normal
            { S with scopes := S.scopes.declare p (.lit m), tags := (p, .sptr n) :: S.tags }))
        else if S.tags.get p = .sptr n then
          some (.leaf (.normal { S with scopes := S.scopes.declare p (.lit m) }))
        else none
    -- `p = q` of a pointer `q` to a struct: `p` points where `q` does
    | .storageAliasAssignFrom p q => do
      let (n, m) ← S.ptr? q
      let S' ← setPtr S p n m
      some (.leaf (.normal S'))
    -- `p = m[k]` of a mapping to structs of whole-word fields at a literal key: `p` points to the
    -- struct at the entry's literal slot
    | .storageAliasAssignPath p x [key] => do
      let (k, n) ← mapSOf? E.fields x
      let (gs, kv) ← eraseExpr E.fields S key
      let s ← litOf? (mkHash kv (.lit k))
      if gs = [] ∧ s % wordSize ≠ 0 then do
        let S' ← setPtr S p n (s % wordSize)
        some (.leaf (.normal S'))
      else none
    -- `p = a` of a pointer `p` the scopes hold once: `p` points to the whole state variable `a`
    | .storageAliasAssign p t =>
      if (S.ref? p).isSome ∧ Scopes.occ S.scopes p = 1 then
        some (.leaf (.normal { S with tags := (p, .sref t) :: S.tags }))
      else none
    -- `p[j] = e` through a pointer to a fixed-size array of words, at a constant index below its
    -- length: the word to the slot `slot + j`, as `a[j] = e` writes it
    | .assign (.index (.var p) i) e =>
      match S.ref? p with
      | some t => do
        let (k, len) ← arrOf? E.fields t
        let (gs, v) ← eraseExpr E.fields S e
        let (gi, key) ← eraseExpr E.fields S i
        let j ← litOf? key
        if gi = [] ∧ j < len then
          some (guards (gs ++ gi) (.leaf (.normal { S with writes := S.writes.set (.lit (k + j)) v })))
        else none
      | none =>
        match S.ptr? p with
        -- `p.f = e` through a pointer to a struct of whole-word fields: the word to the field's slot
        | some (n, m) => do
          let (gs, v) ← eraseExpr E.fields S e
          let (gi, key) ← eraseExpr E.fields S i
          let j ← litOf? key
          let off ← ptrField? n j
          if gi = [] ∧ j < wordSize then
            some (guards (gs ++ gi)
              (.leaf (.normal { S with writes := S.writes.set (.lit ((m + off) % wordSize)) v })))
          else none
        -- `a[j] = e` of a memory array of words at a literal index below its length: the word into
        -- its object
        | none => do
          let id ← S.mref? p
          let ws ← S.mem.lookup id
          let j ← wordLit? i
          let (gs, v) ← eraseExpr E.fields S e
          if rhsPlain e ∧ j < ws.length ∧ j < wordSize then
            some (guards gs (.leaf (.normal { S with mem := (id, ws.set j v) :: S.mem })))
          else none
    | .yul refs body => (eraseYul E.fields n refs body S).map fun S' => .leaf (.normal S')
    | .revert name es => eraseRevert E S name es
    | _ => none


/-! ## The relation between SolidCore's runtime and a symbolic state -/

/-- A scope of a function's locals, as SolidCore holds it. -/
def frameOf (ρ : Val) (L : Locals) : Frame := L.map fun p => (p.1, Value.word (p.2.eval ρ))

/-- A scope of a function's locals, as SolidCore holds it, each local by its tag: a word, a signed
word or a `bytes32`. -/
def frameOfT (ρ : Val) (T : Tags) (L : Locals) : Frame :=
  L.map fun p => (p.1, (T.get p.1).val (p.2.eval ρ))

@[simp] theorem frameOfT_nil (ρ : Val) : frameOfT ρ [] = frameOf ρ := rfl

/-- SolidCore's returned values of the words `ws`, each by its tag (a word past the tags). -/
def retVals (ρ : Val) : List Tag → List WExpr → List Value
  | t :: ts, w :: ws => t.val (w.eval ρ) :: retVals ρ ts ws
  | [], ws => ws.map fun e => Value.word (e.eval ρ)
  | _ :: _, [] => []

@[simp] theorem retVals_nil_vals (ρ : Val) (ts : List Tag) : retVals ρ ts [] = [] := by
  cases ts <;> rfl

@[simp] theorem retVals_nil (ρ : Val) (ws : List WExpr) :
    retVals ρ [] ws = ws.map fun e => Value.word (e.eval ρ) := by
  cases ws <;> rfl

/-- What an event of SolidCore's state shows as a log: its topics and its data bytes. -/
def logOf (ev : Event) : List Nat × List Nat :=
  (ev.topics.map SolidCore.Solidity.Shared.norm,
    SolidCore.Solidity.Shared.Account.normalizeBytes ev.dataBytes)

/-- What SolidCore's runtime holds of a symbolic state inside a function body: the context's
storage fields and events are the erasure's, arithmetic is checked, the caller is `callerWord`,
the hash is SolidCore's, the locals are the state's scopes, every slot holds the word the writes
leave there, and the events are the state's logs. -/
structure StmtRel (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState) : Prop where
  fields : ctx.storageFields = E.fields
  events : ctx.eventDecls = E.events
  checked : ctx.checked = true
  sender : ctx.sender = S.caller.eval ρ
  hash : ρ.hash = solHash
  ok : ρ.Ok
  frames : rt.locals = S.scopes.map (frameOfT ρ S.tags)
  store : ∀ k, k < wordSize → rt.state.loadSlot k = Writes.store ρ S.writes k
  logs : rt.state.events.map logOf = S.logs.map (Log.eval ρ)
  facts : E.facts.Hold ρ
  mem : ∀ id ws, S.mem.lookup id = some ws → rt.loadMemory? id = some (memArr ρ ws) := by
    intro _ _ h; cases h
  next : ∀ k, S.next = some k → rt.nextMemory = k := by intro _ h; cases h <;> rfl

theorem frame_lookup (ρ : Val) (L : Locals) (x : String) :
    Frame.lookup? (frameOf ρ L) x = (L.get? x).map fun e => Value.word (e.eval ρ) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨y, e⟩ := p
    simp only [frameOf, List.map_cons, Frame.lookup?, Locals.get?] at ih ⊢
    by_cases h : y = x <;> simp [h, ih]

theorem env_lookup (ρ : Val) : ∀ (sc : Scopes) (x : String),
    LocalEnv.lookup? (sc.map (frameOf ρ)) x = (Scopes.get? sc x).map fun e => Value.word (e.eval ρ)
  | [], _ => rfl
  | L :: rest, x => by
    simp only [List.map_cons, LocalEnv.lookup?, frame_lookup, Scopes.get?]
    cases L.get? x with
    | some e => rfl
    | none => exact env_lookup ρ rest x

theorem frame_assign (ρ : Val) (L : Locals) (x : String) (v : WExpr) :
    Frame.assign? (frameOf ρ L) x (Value.word (v.eval ρ)) = (L.set x v).map (frameOf ρ) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨y, e⟩ := p
    by_cases hy : y = x
    · subst hy; simp [frameOf, Frame.assign?, Locals.set]
    · simp only [frameOf, List.map_cons, Frame.assign?, Locals.set, hy, ↓reduceIte] at ih ⊢
      rw [ih]
      cases Locals.set L x v <;> rfl

theorem env_assign (ρ : Val) : ∀ (sc : Scopes) (x : String) (v : WExpr),
    LocalEnv.assign? (sc.map (frameOf ρ)) x (Value.word (v.eval ρ)) =
      (Scopes.set sc x v).map (·.map (frameOf ρ))
  | [], _, _ => rfl
  | L :: rest, x, v => by
    simp only [List.map_cons, LocalEnv.assign?, frame_assign, Scopes.set]
    cases L.set x v with
    | some L' => rfl
    | none =>
      simp only [Option.map_none, env_assign ρ rest x v]
      cases Scopes.set rest x v <;> rfl

theorem env_declare (ρ : Val) (sc : Scopes) (x : String) (v : WExpr) :
    LocalEnv.declare (sc.map (frameOf ρ)) x (Value.word (v.eval ρ)) =
      (sc.declare x v).map (frameOf ρ) := by
  cases sc <;> rfl

theorem frameT_lookup (ρ : Val) (T : Tags) (L : Locals) (x : String) :
    Frame.lookup? (frameOfT ρ T L) x = (L.get? x).map fun e => (T.get x).val (e.eval ρ) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨y, e⟩ := p
    simp only [frameOfT, List.map_cons, Frame.lookup?, Locals.get?] at ih ⊢
    by_cases h : y = x
    · subst h; simp
    · simp [h, ih]

theorem envT_lookup (ρ : Val) (T : Tags) : ∀ (sc : Scopes) (x : String),
    LocalEnv.lookup? (sc.map (frameOfT ρ T)) x = (Scopes.get? sc x).map fun e => (T.get x).val (e.eval ρ)
  | [], _ => rfl
  | L :: rest, x => by
    simp only [List.map_cons, LocalEnv.lookup?, frameT_lookup, Scopes.get?]
    cases L.get? x with
    | some e => rfl
    | none => exact envT_lookup ρ T rest x

/-- A word local's lookup in a typed scope. -/
theorem lookup_word {ρ : Val} {rt : Runtime} {S : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {x : String} {e : WExpr}
    (he : S.word? x = some e) : rt.lookupLocal? x = some (.word (e.eval ρ)) := by
  unfold SymState.word? at he
  split at he
  · rename_i ht
    simp [Runtime.lookupLocal?, hfr, envT_lookup, he, ht]
  · simp at he

/-- A `bytes32` local's lookup in a typed scope. -/
theorem lookup_int {ρ : Val} {rt : Runtime} {S : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {x : String} {e : WExpr}
    (he : S.int? x = some e) : rt.lookupLocal? x = some (.int (e.eval ρ)) := by
  unfold SymState.int? at he
  split at he
  · rename_i ht
    simp [Runtime.lookupLocal?, hfr, envT_lookup, he, ht, Tag.val]
  · simp at he

theorem lookup_b32 {ρ : Val} {rt : Runtime} {S : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {x : String} {e : WExpr}
    (he : S.b32? x = some e) : rt.lookupLocal? x = some (.fixedBytes 32 (e.eval ρ)) := by
  unfold SymState.b32? at he
  split at he
  · rename_i ht
    simp [Runtime.lookupLocal?, hfr, envT_lookup, he, ht, Tag.val]
  · simp at he

/-- A `bytesN` local's lookup in a typed scope: the top `n` bytes of its raw word. -/
theorem lookup_bn {ρ : Val} {rt : Runtime} {S : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {x : String} {n : Nat} {e : WExpr}
    (he : S.bn? x = some (n, e)) :
    rt.lookupLocal? x = some (.fixedBytes n (e.eval ρ / 2 ^ (8 * (32 - n)))) := by
  unfold SymState.bn? at he
  split at he
  · rename_i m ht
    obtain ⟨e', he', hp⟩ := Option.map_eq_some_iff.mp he
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp [Runtime.lookupLocal?, hfr, envT_lookup, he', ht, Tag.val]
  · simp at he

/-- A storage pointer local's lookup in a typed scope. -/
theorem lookup_ref {ρ : Val} {rt : Runtime} {S : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {x t : String}
    (ht : S.ref? x = some t) : rt.lookupLocal? x = some (.storageRef t) := by
  unfold SymState.ref? at ht
  split at ht
  · rename_i t' htag
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp ht
    simp [Runtime.lookupLocal?, hfr, envT_lookup, he, htag, Tag.val]
  · simp at ht

theorem ptr?_spec {S : SymState} {x : String} {n m : Nat} (h : S.ptr? x = some (n, m)) :
    S.tags.get x = .sptr n ∧ m < wordSize ∧ m ≠ 0 ∧
      ∃ m', Scopes.get? S.scopes x = some (.lit m') ∧ m' % wordSize = m := by
  unfold SymState.ptr? at h
  split at h
  · rename_i n' htag
    split at h
    · rename_i m' hg
      split at h
      · rename_i hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨htag, Nat.mod_lt _ (by decide), hm, m', hg, rfl⟩
      · simp at h
    · simp at h
  · simp at h

/-- A struct pointer local's lookup in a typed scope. -/
theorem lookup_ptr {ρ : Val} {rt : Runtime} {S : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {x : String} {n m : Nat}
    (h : S.ptr? x = some (n, m)) : rt.lookupLocal? x = some (.storageSlotRef m (ptrLayout n)) := by
  obtain ⟨htag, -, hne, m', hg, rfl⟩ := ptr?_spec h
  simp [Runtime.lookupLocal?, hfr, envT_lookup, hg, htag, Tag.val, WExpr.eval, hne]

/-- A memory reference local's lookup in a typed scope. -/
theorem lookup_mref {ρ : Val} {rt : Runtime} {S : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {x : String} {id : Nat}
    (h : S.mref? x = some id) : rt.lookupLocal? x = some (.memoryRef id) := by
  unfold SymState.mref? at h
  split at h
  · rename_i htag
    split at h
    · rename_i id' hg
      split at h
      · rename_i hlt
        simp only [Option.some.injEq] at h
        subst h
        simp [Runtime.lookupLocal?, hfr, envT_lookup, hg, htag, Tag.val, WExpr.eval, Nat.mod_eq_of_lt hlt]
      · simp at h
    · simp at h
  · simp at h

theorem frameT_assign (ρ : Val) (T : Tags) (L : Locals) (x : String) (v : WExpr)
    (hx : T.get x = .word) :
    Frame.assign? (frameOfT ρ T L) x (Value.word (v.eval ρ)) = (L.set x v).map (frameOfT ρ T) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨y, e⟩ := p
    by_cases hy : y = x
    · subst hy; simp [frameOfT, Frame.assign?, Locals.set, hx]
    · simp only [frameOfT, List.map_cons, Frame.assign?, Locals.set, hy, ↓reduceIte] at ih ⊢
      rw [ih]
      cases Locals.set L x v <;> rfl

theorem envT_assign (ρ : Val) (T : Tags) (x : String) (v : WExpr) (hx : T.get x = .word) :
    ∀ (sc : Scopes), LocalEnv.assign? (sc.map (frameOfT ρ T)) x (Value.word (v.eval ρ)) =
      (Scopes.set sc x v).map (·.map (frameOfT ρ T))
  | [] => rfl
  | L :: rest => by
    simp only [List.map_cons, LocalEnv.assign?, frameT_assign ρ T L x v hx, Scopes.set]
    cases L.set x v with
    | some L' => rfl
    | none =>
      simp only [Option.map_none, envT_assign ρ T x v hx rest]
      cases Scopes.set rest x v <;> rfl

theorem envT_declare (ρ : Val) (T : Tags) (sc : Scopes) (x : String) (v : WExpr)
    (hx : T.get x = .word) :
    LocalEnv.declare (sc.map (frameOfT ρ T)) x (Value.word (v.eval ρ)) =
      (sc.declare x v).map (frameOfT ρ T) := by
  cases sc <;> simp [LocalEnv.declare, Scopes.declare, frameOfT, hx]

theorem SymState.setW_spec {S : SymState} {x : String} {v : WExpr} {L : Scopes}
    (h : S.setW x v = some L) : S.tags.get x = .word ∧ Scopes.set S.scopes x v = some L := by
  unfold SymState.setW at h
  split at h
  · exact ⟨by assumption, h⟩
  · simp at h

theorem SymState.setManyW_spec {S : SymState} {xs : List String} {es : List WExpr} {L : Scopes}
    (h : S.setManyW xs es = some L) :
    (∀ x ∈ xs, S.tags.get x = .word) ∧ Scopes.setMany S.scopes xs es = some L := by
  unfold SymState.setManyW at h
  split at h
  · rename_i ha
    refine ⟨fun x hx => ?_, h⟩
    have := List.all_eq_true.mp ha x hx
    simpa using this
  · simp at h

theorem Locals.get?_of_set {L L' : Locals} {x : String} {v : WExpr} (h : L.set x v = some L') :
    ∃ e, L.get? x = some e := by
  induction L generalizing L' with
  | nil => simp [Locals.set] at h
  | cons p L ih =>
    obtain ⟨y, e⟩ := p
    simp only [Locals.set] at h
    by_cases hy : y = x
    · exact ⟨e, by simp [Locals.get?, hy]⟩
    · simp only [hy, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨L'', h'', rfl⟩ := h
      obtain ⟨e', he'⟩ := ih h''
      exact ⟨e', by simp [Locals.get?, hy, he']⟩

theorem Scopes.get?_of_set : ∀ {sc sc' : Scopes} {x : String} {v : WExpr}, Scopes.set sc x v = some sc' →
    ∃ e, Scopes.get? sc x = some e
  | [], _, _, _, h => by simp [Scopes.set] at h
  | L :: rest, sc', x, v, h => by
    simp only [Scopes.set] at h
    cases hL : L.set x v with
    | some L' =>
      obtain ⟨e, he⟩ := Locals.get?_of_set hL
      exact ⟨e, by simp [Scopes.get?, he]⟩
    | none =>
      simp only [hL, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      obtain ⟨e, he⟩ := Scopes.get?_of_set hr
      have : L.get? x = none := by
        cases hg : L.get? x with
        | none => rfl
        | some e' =>
          exfalso
          clear hr he
          induction L with
          | nil => simp [Locals.get?] at hg
          | cons p L ih =>
            obtain ⟨y, e''⟩ := p
            simp only [Locals.get?, Locals.set] at hg hL
            by_cases hy : y = x
            · simp [hy] at hL
            · simp only [hy, ↓reduceIte, Option.map_eq_none_iff] at hg hL
              exact ih hL hg
      exact ⟨e, by simp [Scopes.get?, this, he]⟩

theorem StmtRel.expr {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (h : StmtRel ρ E ctx rt S) : ExprRel ρ E.fields ctx rt S where
  fields := h.fields
  checked := h.checked
  sender := h.sender
  hash := h.hash
  ok := h.ok
  locals x e he := lookup_word h.frames he
  store := h.store
  refs x t ht := lookup_ref h.frames ht
  ptrs x n m hp := lookup_ptr h.frames hp
  mrefs x id hm := lookup_mref h.frames hm
  mem := h.mem
  b32s x e he := lookup_b32 h.frames he
  ints x e he := lookup_int h.frames he
  bns x n e he := lookup_bn h.frames he
  next := h.next

theorem loadSlot_storeSlot (st : State) (k w q : Nat) (hk : k < wordSize) (hw : w < wordSize)
    (hq : q < wordSize) : (st.storeSlot k w).loadSlot q = if q = k then w else st.loadSlot q := by
  simp only [State.storeSlot, State.loadSlot, StorageMap.lookup?, StorageMap.insertLoop,
    norm_lt hk, norm_lt hw, norm_lt hq, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
    beq_iff_eq]
  by_cases h : q = k
  · simp [h]
  · have : ¬ k = q := fun e => h e.symm
    simp [h, this]

/-- Writing the word `v` to the slot `k` names keeps the relation, with the writes set. -/
theorem StmtRel.write {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) (k v : WExpr) :
    StmtRel ρ E ctx { rt with state := rt.state.storeSlot (k.eval ρ) (v.eval ρ) }
      { S with writes := S.writes.set k v } :=
  { fields := hrel.fields, events := hrel.events, checked := hrel.checked, sender := hrel.sender
    hash := hrel.hash, ok := hrel.ok, frames := hrel.frames
    store := fun q hq => by
      rw [loadSlot_storeSlot _ _ _ _ (k.eval_lt ρ) (v.eval_lt ρ) hq, Writes.store_set,
        hrel.store q hq, Nat.mod_eq_of_lt hq]
      by_cases h : q = k.eval ρ
      · simp [h]
      · simp [h, Ne.symm h]
    logs := by simp [State.storeSlot, hrel.logs]
    facts := hrel.facts
    mem := hrel.mem
    next := hrel.next }

/-- Forgetting the next memory id keeps the relation. -/
theorem StmtRel.forgetNext {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (h : StmtRel ρ E ctx rt S) : StmtRel ρ E ctx rt { S with next := none } :=
  { h with next := fun _ hk => by cases hk }

/-- Writing a field keeps the relation, with the field's slot set to `writeField`. -/
theorem StmtRel.writeField {ρ : Val} {E : EraseEnv} {ctx : Context}
    {rt : Runtime} {S : SymState} (hrel : StmtRel ρ E ctx rt S) {x : String}
    {f : StorageField} (hfx : FieldOk ctx x f) (w : WExpr) :
    StmtRel ρ E ctx
      { rt with state := (rt.state.storeSlot f.slot
        ((writeField (S.writes.read (.lit f.slot)) w f.packedOffset f.packedBytes).eval ρ)) }
      { S with writes := (S.writes.set (.lit f.slot)
        (writeField (S.writes.read (.lit f.slot)) w f.packedOffset f.packedBytes)) } := by
  have h := hrel.write (.lit f.slot) (Generic.writeField (S.writes.read (.lit f.slot)) w f.packedOffset f.packedBytes)
  simp only [WExpr.eval, Nat.mod_eq_of_lt hfx.slot] at h
  exact h

theorem Tags.get_cons (x y : String) (t : Tag) (T : Tags) :
    Tags.get ((x, t) :: T) y = if y = x then t else T.get y := by
  simp only [Tags.get, List.lookup]
  by_cases h : y = x
  · simp [h]
  · have : (y == x) = false := by simp [h]
    simp [this, h]

theorem Locals.fresh {L : Locals} {x : String} (h : L.get? x = none) : ∀ p ∈ L, p.1 ≠ x := by
  induction L with
  | nil => simp
  | cons q L ih =>
    obtain ⟨y, e⟩ := q
    simp only [Locals.get?] at h
    split at h
    · simp at h
    · rename_i hy
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hy
      · exact ih h p hp

theorem Scopes.fresh : ∀ {sc : Scopes} {x : String}, Scopes.get? sc x = none → ∀ L ∈ sc, ∀ p ∈ L, p.1 ≠ x
  | [], _, _ => by simp
  | L :: rest, x, h => by
    simp only [Scopes.get?] at h
    cases hL : L.get? x with
    | some e => simp [hL] at h
    | none =>
      simp only [hL] at h
      intro M hM
      rcases List.mem_cons.mp hM with rfl | hM
      · exact Locals.fresh hL
      · exact Scopes.fresh h M hM

theorem frameOfT_cons_fresh (ρ : Val) (T : Tags) (x : String) (t : Tag) :
    ∀ (L : Locals), (∀ p ∈ L, p.1 ≠ x) → frameOfT ρ ((x, t) :: T) L = frameOfT ρ T L
  | [], _ => rfl
  | p :: L, h => by
    have h1 := h p List.mem_cons_self
    have ih := frameOfT_cons_fresh ρ T x t L (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [frameOfT, List.map_cons, Tags.get_cons, h1, ↓reduceIte] at ih ⊢
    rw [ih]

/-- Declaring a local no scope holds yet, with a new tag, keeps the relation of every other local. -/
theorem envT_declare_fresh (ρ : Val) (T : Tags) (sc : Scopes) (x : String) (t : Tag) (v : WExpr)
    (h : Scopes.get? sc x = none) :
    LocalEnv.declare (sc.map (frameOfT ρ T)) x (t.val (v.eval ρ)) =
      (sc.declare x v).map (frameOfT ρ ((x, t) :: T)) := by
  have hf := Scopes.fresh h
  have hmap : ∀ (M : Scopes), (∀ L ∈ M, ∀ p ∈ L, p.1 ≠ x) →
      M.map (frameOfT ρ ((x, t) :: T)) = M.map (frameOfT ρ T) := by
    intro M hM
    apply List.map_congr_left
    intro L hL
    exact frameOfT_cons_fresh ρ T x t L (hM L hL)
  cases sc with
  | nil => simp [LocalEnv.declare, Scopes.declare, frameOfT, Tags.get_cons]
  | cons L rest =>
    have hL := frameOfT_cons_fresh ρ T x t L (hf L List.mem_cons_self)
    have hhead : frameOfT ρ ((x, t) :: T) ((x, v) :: L) = (x, t.val (v.eval ρ)) :: frameOfT ρ T L := by
      rw [← hL]; simp [frameOfT, Tags.get_cons]
    simp only [List.map_cons, LocalEnv.declare, Scopes.declare, hhead,
      hmap rest (fun M hM => hf M (List.mem_cons_of_mem _ hM))]

theorem countP_fresh {L : Locals} {x : String} (h : L.countP (fun p => p.1 == x) = 0) :
    ∀ p ∈ L, p.1 ≠ x := by
  intro p hp hpx
  have := List.countP_eq_zero.mp h p hp
  simp [hpx] at this

theorem frame_assign_absent (v : Value) : ∀ (F : Frame) (x : String), (∀ q ∈ F, q.1 ≠ x) →
    Frame.assign? F x v = none
  | [], _, _ => rfl
  | (y, w) :: F, x, h => by
    have hy : y ≠ x := h (y, w) List.mem_cons_self
    simp only [Frame.assign?, hy, ↓reduceIte,
      frame_assign_absent v F x (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- Re-pointing the one local named `x` of a scope to the whole state variable `t`: the scope
with `x` tagged as that pointer. -/
theorem frameOfT_assign_retag (ρ : Val) (T : Tags) (x t : String) :
    ∀ (L : Locals), L.countP (fun p => p.1 == x) = 1 →
      Frame.assign? (frameOfT ρ T L) x (.storageRef t) = some (frameOfT ρ ((x, .sref t) :: T) L)
  | [], h => by simp at h
  | (y, e) :: L, h => by
    by_cases hy : y = x
    · subst hy
      have h0 : L.countP (fun p => p.1 == y) = 0 := by
        simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte] at h; omega
      have hL := frameOfT_cons_fresh ρ T y (.sref t) L (countP_fresh h0)
      simp only [frameOfT, List.map_cons, Frame.assign?, ↓reduceIte, Tags.get_cons, Tag.val,
        Option.some.injEq, List.cons.injEq, true_and] at hL ⊢
      exact hL.symm
    · have h1 : L.countP (fun p => p.1 == x) = 1 := by
        have : (y == x) = false := by simp [hy]
        simpa [List.countP_cons, this] using h
      have ih := frameOfT_assign_retag ρ T x t L h1
      simp only [frameOfT, List.map_cons, Frame.assign?, hy, ↓reduceIte] at ih ⊢
      rw [ih]
      simp [Tags.get_cons, hy]

theorem occ_zero_fresh : ∀ {sc : Scopes} {x : String}, Scopes.occ sc x = 0 →
    ∀ L ∈ sc, ∀ p ∈ L, p.1 ≠ x
  | [], _, _ => by simp
  | L :: rest, x, h => by
    have hsum : L.countP (fun p => p.1 == x) + Scopes.occ rest x = 0 := by
      simpa [Scopes.occ] using h
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact countP_fresh (by omega)
    · exact occ_zero_fresh (by omega) M hM

/-- Re-pointing the one local named `x` of the scopes to the whole state variable `t`. -/
theorem envT_assign_retag (ρ : Val) (T : Tags) (x t : String) :
    ∀ (sc : Scopes), Scopes.occ sc x = 1 →
      LocalEnv.assign? (sc.map (frameOfT ρ T)) x (.storageRef t) =
        some (sc.map (frameOfT ρ ((x, .sref t) :: T)))
  | [], h => by simp [Scopes.occ] at h
  | L :: rest, h => by
    have hsum : L.countP (fun p => p.1 == x) + Scopes.occ rest x = 1 := by
      simpa [Scopes.occ] using h
    by_cases hL : L.countP (fun p => p.1 == x) = 0
    · have hfr := countP_fresh hL
      have hrest : Scopes.occ rest x = 1 := by omega
      have hnone : Frame.assign? (frameOfT ρ T L) x (.storageRef t) = none := by
        apply frame_assign_absent
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact hfr p hp
      simp only [List.map_cons, LocalEnv.assign?, hnone, envT_assign_retag ρ T x t rest hrest,
        frameOfT_cons_fresh ρ T x (.sref t) L hfr]
    · have h1 : L.countP (fun p => p.1 == x) = 1 := by omega
      have h0 : Scopes.occ rest x = 0 := by omega
      have hfr := occ_zero_fresh h0
      have hmap : rest.map (frameOfT ρ ((x, .sref t) :: T)) = rest.map (frameOfT ρ T) := by
        apply List.map_congr_left
        intro M hM
        exact frameOfT_cons_fresh ρ T x (.sref t) M (hfr M hM)
      simp only [List.map_cons, LocalEnv.assign?, frameOfT_assign_retag ρ T x t L h1, hmap]

/-- Declaring a local again, with the tag its name already has. -/
theorem envT_declareT (ρ : Val) (T : Tags) (sc : Scopes) (x : String) (v : WExpr) :
    LocalEnv.declare (sc.map (frameOfT ρ T)) x ((T.get x).val (v.eval ρ)) =
      (sc.declare x v).map (frameOfT ρ T) := by
  cases sc <;> simp [LocalEnv.declare, Scopes.declare, frameOfT]

theorem frameT_assignG (ρ : Val) (T : Tags) (L : Locals) (x : String) (v : WExpr) :
    Frame.assign? (frameOfT ρ T L) x ((T.get x).val (v.eval ρ)) = (L.set x v).map (frameOfT ρ T) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨y, e⟩ := p
    by_cases hy : y = x
    · subst hy; simp [frameOfT, Frame.assign?, Locals.set]
    · simp only [frameOfT, List.map_cons, Frame.assign?, Locals.set, hy, ↓reduceIte] at ih ⊢
      rw [ih]
      cases Locals.set L x v <;> rfl

/-- Assigning a local the value of its own tag at a new word. -/
theorem envT_assignG (ρ : Val) (T : Tags) (x : String) (v : WExpr) :
    ∀ (sc : Scopes), LocalEnv.assign? (sc.map (frameOfT ρ T)) x ((T.get x).val (v.eval ρ)) =
      (Scopes.set sc x v).map (·.map (frameOfT ρ T))
  | [] => rfl
  | L :: rest => by
    simp only [List.map_cons, LocalEnv.assign?, frameT_assignG ρ T L x v, Scopes.set]
    cases L.set x v with
    | some L' => rfl
    | none =>
      simp only [Option.map_none, envT_assignG ρ T x v rest]
      cases Scopes.set rest x v <;> rfl

theorem Locals.set_fresh {x : String} {v : WExpr} : ∀ {L : Locals}, (∀ p ∈ L, p.1 ≠ x) →
    L.set x v = none
  | [], _ => rfl
  | (y, e) :: L, h => by
    have hy : y ≠ x := h (y, e) List.mem_cons_self
    simp [Locals.set, hy, Locals.set_fresh (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem Locals.set_exists {x : String} {v : WExpr} : ∀ {L : Locals},
    L.countP (fun p => p.1 == x) ≠ 0 → ∃ L', L.set x v = some L'
  | [], h => by simp at h
  | (y, e) :: L, h => by
    by_cases hy : y = x
    · exact ⟨(y, v) :: L, by simp [Locals.set, hy]⟩
    · have hb : (y == x) = false := by simp [hy]
      have h' : L.countP (fun p => p.1 == x) ≠ 0 := by simpa [List.countP_cons, hb] using h
      obtain ⟨L', hL'⟩ := Locals.set_exists (v := v) h'
      exact ⟨(y, e) :: L', by simp [Locals.set, hy, hL']⟩

/-- Assigning the one local named `x` of a scope a value of a new tag. -/
theorem frameOfT_set_retag (ρ : Val) (T : Tags) (x : String) (t : Tag) (v : WExpr) :
    ∀ (L L' : Locals), L.countP (fun p => p.1 == x) = 1 → L.set x v = some L' →
      Frame.assign? (frameOfT ρ T L) x (t.val (v.eval ρ)) = some (frameOfT ρ ((x, t) :: T) L')
  | [], _, h, _ => by simp at h
  | (y, e) :: L, L', h, hs => by
    by_cases hy : y = x
    · subst hy
      simp only [Locals.set, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      have h0 : L.countP (fun p => p.1 == y) = 0 := by
        simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte] at h; omega
      have hL := frameOfT_cons_fresh ρ T y t L (countP_fresh h0)
      simp only [frameOfT, List.map_cons, Frame.assign?, ↓reduceIte, Tags.get_cons,
        Option.some.injEq, List.cons.injEq, true_and] at hL ⊢
      exact hL.symm
    · have hb : (y == x) = false := by simp [hy]
      have h1 : L.countP (fun p => p.1 == x) = 1 := by simpa [List.countP_cons, hb] using h
      simp only [Locals.set, hy, ↓reduceIte] at hs
      obtain ⟨L'', hs', rfl⟩ := Option.map_eq_some_iff.mp hs
      have ih := frameOfT_set_retag ρ T x t v L L'' h1 hs'
      simp only [frameOfT, List.map_cons, Frame.assign?, hy, ↓reduceIte] at ih ⊢
      rw [ih]
      simp [Tags.get_cons, hy]

/-- Assigning the one local named `x` of the scopes a value of a new tag. -/
theorem envT_set_retag (ρ : Val) (T : Tags) (x : String) (t : Tag) (v : WExpr) :
    ∀ (sc sc' : Scopes), Scopes.occ sc x = 1 → Scopes.set sc x v = some sc' →
      LocalEnv.assign? (sc.map (frameOfT ρ T)) x (t.val (v.eval ρ)) =
        some (sc'.map (frameOfT ρ ((x, t) :: T)))
  | [], _, h, _ => by simp [Scopes.occ] at h
  | L :: rest, sc', h, hs => by
    have hsum : L.countP (fun p => p.1 == x) + Scopes.occ rest x = 1 := by
      simpa [Scopes.occ] using h
    by_cases hL : L.countP (fun p => p.1 == x) = 0
    · have hfr := countP_fresh hL
      have hrest : Scopes.occ rest x = 1 := by omega
      simp only [Scopes.set, Locals.set_fresh hfr] at hs
      obtain ⟨sc'', hs', rfl⟩ := Option.map_eq_some_iff.mp hs
      have hnone : Frame.assign? (frameOfT ρ T L) x (t.val (v.eval ρ)) = none := by
        apply frame_assign_absent
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact hfr p hp
      simp only [List.map_cons, LocalEnv.assign?, hnone, envT_set_retag ρ T x t v rest sc'' hrest hs',
        frameOfT_cons_fresh ρ T x t L hfr]
    · have h1 : L.countP (fun p => p.1 == x) = 1 := by omega
      have h0 : Scopes.occ rest x = 0 := by omega
      have hfr := occ_zero_fresh h0
      obtain ⟨L', hL'⟩ := Locals.set_exists (v := v) (show L.countP (fun p => p.1 == x) ≠ 0 by omega)
      simp only [Scopes.set, hL', Option.some.injEq] at hs
      subst hs
      have hmap : rest.map (frameOfT ρ ((x, t) :: T)) = rest.map (frameOfT ρ T) := by
        apply List.map_congr_left
        intro M hM
        exact frameOfT_cons_fresh ρ T x t M (hfr M hM)
      simp only [List.map_cons, LocalEnv.assign?, frameOfT_set_retag ρ T x t v L L' h1 hL', hmap]

theorem fixedWords?_spec {ty : Ty} {n : Nat} (h : fixedWords? ty = some n) :
    ty = .fixedArray n .uint256 := by
  unfold fixedWords? at h
  split at h <;> simp_all

theorem coerceList_zeros : ∀ n : Nat, Ty.coerceValueList? .uint256 (List.replicate n (.word 0)) =
    some (List.replicate n (.word 0))
  | 0 => rfl
  | n + 1 => by
    simp [List.replicate_succ, Ty.coerceValueList?, Ty.coerceValue?, coerceList_zeros n, bind,
      Option.bind]

theorem storedValues_words (rt : Runtime) : ∀ (vs : List Nat),
    rt.memoryStoredValues (vs.map Value.word) = (rt, vs.map Value.word)
  | [] => by simp [Runtime.memoryStoredValues]
  | v :: vs => by
    simp [Runtime.memoryStoredValues, Value.isMemoryObject, storedValues_words rt vs]

theorem storedValue_arr (ρ : Val) (rt : Runtime) (ws : List WExpr) :
    rt.memoryStoredValue (memArr ρ ws) = (rt, memArr ρ ws) := by
  have h := storedValues_words rt (ws.map (·.eval ρ))
  simp only [List.map_map, Function.comp_def] at h
  simp only [Runtime.memoryStoredValue, memArr, h]

theorem memArr_zeros (ρ : Val) (n : Nat) :
    memArr ρ (List.replicate n (.lit 0)) = .fixedArray (List.replicate n (.word 0)) := by
  simp [memArr, WExpr.eval, List.map_replicate]

/-- The memory relation after SolidCore stores the object of the words `ws0` at id `k`. -/
theorem memRel_insert {ρ : Val} {rt : Runtime} {S : SymState}
    (hmem : ∀ id ws, S.mem.lookup id = some ws → rt.loadMemory? id = some (memArr ρ ws))
    (k : Nat) (ws0 : List WExpr) :
    ∀ id ws, ((k, ws0) :: S.mem).lookup id = some ws →
      MemoryMap.lookup? (MemoryMap.insertLoop rt.memory k (memArr ρ ws0)) id = some (memArr ρ ws) := by
  intro id ws h
  by_cases hk : id = k
  · subst hk
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
    subst h
    simp [MemoryMap.lookup?, MemoryMap.insertLoop]
  · have hb : (id == k) = false := by simp [hk]
    have h' : S.mem.lookup id = some ws := by simpa [List.lookup, hb] using h
    have := hmem id ws h'
    simp only [Runtime.loadMemory?, MemoryMap.lookup?] at this
    simp [MemoryMap.lookup?, MemoryMap.insertLoop, Std.HashMap.get?_eq_getElem?,
      Std.HashMap.getElem?_insert, Ne.symm hk] at this ⊢
    exact this

/-- The memory relation after SolidCore stores an object the state does not track at an id it holds
no object at. -/
theorem memRel_insert_other {ρ : Val} {rt : Runtime} {S : SymState}
    (hmem : ∀ id ws, S.mem.lookup id = some ws → rt.loadMemory? id = some (memArr ρ ws))
    {k : Nat} (hk : S.mem.lookup k = none) (v : Value) :
    ∀ id ws, S.mem.lookup id = some ws →
      MemoryMap.lookup? (MemoryMap.insertLoop rt.memory k v) id = some (memArr ρ ws) := by
  intro id ws h
  have hne : id ≠ k := by
    intro he
    subst he
    rw [hk] at h
    cases h
  have := hmem id ws h
  simp only [Runtime.loadMemory?, MemoryMap.lookup?] at this
  simp [MemoryMap.lookup?, MemoryMap.insertLoop, Std.HashMap.get?_eq_getElem?,
    Std.HashMap.getElem?_insert, Ne.symm hne] at this ⊢
  exact this

theorem listUpdateAt?_map {α β : Type} (f : α → β) (v : α) : ∀ (l : List α) (j : Nat), j < l.length →
    listUpdateAt? (l.map f) j (f v) = some ((l.set j v).map f)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    simp [listUpdateAt?, listUpdateAt?_map f v l j h]

/-- A memory reference local's id, as SolidCore looks it up. -/
theorem mref?_lt {S : SymState} {x : String} {id : Nat} (h : S.mref? x = some id) : id < wordSize := by
  unfold SymState.mref? at h
  split at h
  · split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; assumption
      · simp at h
    · simp at h
  · simp at h

/-- SolidCore evaluates a right side the erasure writes into memory as the erased word. -/
theorem eval_memPreserving (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime)
    (S : SymState) (hrel : ExprRel ρ fields ctx rt S) {e : Expr} {gs : List WExpr} {v : WExpr}
    (he : eraseExpr fields S e = some (gs, v)) (hp : rhsPlain e = true) :
    Expr.evalMemoryRefPreserving ctx rt e = exprResult ρ gs v rt := by
  have ih := eval_erase ρ fields ctx rt S hrel e gs v (Expr.orderFuel e + 1) he (Nat.lt_succ_self _)
  unfold Expr.evalMemoryRefPreserving Expr.memoryRefOrValue
  cases e with
  | var x =>
    have hx : S.word? x = some v ∧ gs = [] := by
      simp only [eraseExpr, Option.map_eq_some_iff] at he
      obtain ⟨e', h1, h2⟩ := he
      simp only [Prod.mk.injEq] at h2
      exact ⟨h2.2 ▸ h1, h2.1.symm⟩
    obtain ⟨hw, rfl⟩ := hx
    have hl := hrel.locals x v hw
    rw [Expr.memoryRefOrValueFuel]
    simp only [Runtime.lookupMemoryRef?, hl, ih]
    simp [exprResult, pure, EvmCompiler.Simulation.Interaction.pure, bind,
      EvmCompiler.Simulation.Interaction.bind]
  | index b i => simp [rhsPlain] at hp
  | ternary c a b => simp [rhsPlain] at hp
  | _ =>
    rw [Expr.memoryRefOrValueFuel]
    rotate_left
    all_goals (try (intro _ _ _ h; exact Expr.noConfusion h))
    all_goals (try (intro _ _ h; exact Expr.noConfusion h))
    all_goals (try (intro _ h; exact Expr.noConfusion h))
    simp only [ih, bind_exprResult]
    unfold exprResult
    split <;> rfl

theorem signed_range (u : EvmYul.UInt256) :
    -(Int.ofNat (2 ^ (256 - 1))) ≤ EvmYul.UInt256.fromSigned u ∧
      EvmYul.UInt256.fromSigned u ≤ Int.ofNat (2 ^ (256 - 1) - 1) := by
  unfold EvmYul.UInt256.fromSigned
  have hu : u.val.val < 2 ^ 256 := u.val.isLt
  split
  · rename_i h
    have h' : u.val.val < 2 ^ 255 := h
    constructor <;> push_cast <;> omega
  · rename_i h
    have h' : 2 ^ 255 ≤ u.val.val := by
      have : ¬ u.val.val < 2 ^ 255 := h
      omega
    have hx : Nat.xor (EvmYul.UInt256.size - 1) u.val.val < 2 ^ 255 := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      show Nat.testBit ((2 ^ 256 - 1) ^^^ u.val.val) i = false
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      by_cases h256 : i < 256
      · have hi' : i = 255 := by omega
        subst hi'
        have : u.val.val.testBit 255 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have h1 : u.val.val / 2 ^ 255 = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          have h2 : u.val.val / 2 ^ 255 % 2 = 1 := by rw [h1]
          simpa using h2
        simp [this]
      · have : u.val.val.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h256, this]
    constructor <;> push_cast <;> omega

/-- SolidCore's 256-bit signed cleanup keeps a signed word. -/
theorem intCleanup_256 (c : Bool) (w : Nat) (hw : w < wordSize) :
    intCleanup? c 256 (.int w) = .ok (.int w) := by
  have hn : SolidCore.Solidity.Shared.norm w = w := norm_lt hw
  have hr := signed_range (SolidCore.Solidity.Shared.toEvmWord w)
  have h1 : ¬ (SolidCore.Solidity.Shared.signedValue w < -Int.ofNat (2 ^ (256 - 1))) := by
    unfold SolidCore.Solidity.Shared.signedValue; omega
  have h2 : ¬ (Int.ofNat (2 ^ (256 - 1) - 1) < SolidCore.Solidity.Shared.signedValue w) := by
    unfold SolidCore.Solidity.Shared.signedValue; omega
  simp only [intCleanup?, Value.forceAbiLazy, Value.asStorageWord?, hn, bind, Except.bind, pure,
    Except.pure, show (0 < 256 && 256 ≤ 256) = true from rfl, ↓reduceIte, decide_eq_true_eq, h1, h2,
    decide_false, Bool.or_false, Bool.and_false, Bool.false_eq_true]
  try simp only [intCast?, Value.forceAbiLazy, Value.asStorageWord?, hn, bind, Except.bind, pure,
    Except.pure, show (0 < 256 && 256 ≤ 256) = true from rfl, ↓reduceIte, Nat.mod_eq_of_lt hw]
  split
  · have key : ∀ m : Nat, m = 2 ^ 256 →
        SolidCore.Solidity.Shared.norm
          (m - 2 ^ 256 + w) = w := by
      intro m hm; subst hm; rw [Nat.sub_self, Nat.zero_add, hn]
    exact congrArg (fun v => (Except.ok (Value.int v) : Except RevertData Value)) (key _ (by rfl))
  · rfl

/-- SolidCore's cast of a signed word to `b` bits, `0 < b < 256`: its sign extension. -/
theorem intCast_lt (w b : Nat) (hw : w < wordSize) (hb : 0 < b ∧ b < 256) :
    intCast? b (.int w) = .ok (.int (sextNat b w)) := by
  have hn : SolidCore.Solidity.Shared.norm w = w := norm_lt hw
  have hb' : (0 < b && b ≤ 256) = true := by simp; omega
  obtain ⟨hP, hPW, -, hh⟩ := pow_facts hb
  have hy := Nat.mod_lt w (Nat.two_pow_pos b)
  simp only [intCast?, Value.forceAbiLazy, Value.asStorageWord?, hn, hb', ↓reduceIte, bind,
    Except.bind, pure, Except.pure]
  unfold sextNat
  have hWM : SolidCore.Solidity.Source.wordModulus = wordSize := rfl
  have hWM' : SolidCore.Solidity.Shared.wordModulus = wordSize := rfl
  simp only [hWM, hWM']
  generalize 2 ^ (b - 1) = h at *
  generalize 2 ^ b = P at *
  split
  · have h1 : wordSize - P + w % P < wordSize := by
      have := Nat.add_lt_add_left hy (wordSize - P)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hPW)] at this
    rw [norm_lt h1, Nat.add_comm]
  · rw [norm_lt (Nat.lt_trans hy hPW)]

theorem intCast_256 (w : Nat) (hw : w < wordSize) : intCast? 256 (.int w) = .ok (.int w) := by
  have hn : SolidCore.Solidity.Shared.norm w = w := norm_lt hw
  have hWM : SolidCore.Solidity.Source.wordModulus = wordSize := rfl
  simp only [intCast?, Value.forceAbiLazy, Value.asStorageWord?, hn, bind, Except.bind, pure,
    Except.pure, show (0 < 256 && 256 ≤ 256) = true from rfl, ↓reduceIte, hWM,
    Nat.mod_eq_of_lt (show w < 2 ^ 256 from hw)]
  split
  · rw [show wordSize - 2 ^ 256 + w = w by simp [wordSize], hn]
  · rfl

theorem sextNat_range {b : Nat} (hb : 0 < b ∧ b < 256) (w : Nat) :
    sextNat b w < 2 ^ (b - 1) ∨ wordSize - 2 ^ (b - 1) ≤ sextNat b w := by
  obtain ⟨hP, hPW, -, -⟩ := pow_facts hb
  have hy := Nat.mod_lt w (Nat.two_pow_pos b)
  unfold sextNat
  generalize 2 ^ (b - 1) = h at *
  generalize 2 ^ b = P at *
  split <;> omega

theorem sextNat_idem {b : Nat} (hb : 0 < b ∧ b < 256) (w : Nat) :
    sextNat b (sextNat b w) = sextNat b w :=
  (sextNat_eq_iff hb (sextNat_lt hb w)).mpr (sextNat_range hb w)

theorem isSextOf_spec {b : Nat} {v : WExpr} (h : isSextOf b v = true) : ∃ x, v = sextW b x := by
  unfold isSextOf at h
  split at h
  · rename_i x hh m hh'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨x, rfl⟩
  · simp at h

theorem eval_sextCast (ρ : Val) {b : Nat} (hb : 0 < b ∧ b < 256) (v : WExpr) :
    (sextCast b v).eval ρ = sextNat b (v.eval ρ) := by
  unfold sextCast
  split
  · rename_i h
    obtain ⟨x, rfl⟩ := isSextOf_spec h
    rw [eval_sextW ρ hb, sextNat_idem hb]
  · exact eval_sextW ρ hb v

theorem eval_wordAtom {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) :
    ∀ (e : Expr) (v : WExpr) (fuel : Nat), wordAtom S e = some v → Expr.orderFuel e < fuel →
      Expr.evalFuel fuel ctx rt e = .done (.ok (.word (v.eval ρ), rt)) := by
  intro e v fuel h hf
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  cases e with
  | word w =>
    simp only [wordAtom, Option.some.injEq] at h
    subst h
    simp [Expr.evalFuel, WExpr.eval, normWord, SolidCore.Solidity.Shared.norm, modulus_eq]
    rfl
  | var x =>
    simp only [wordAtom] at h
    split at h
    · rename_i ht
      have hl : rt.lookupLocal? x = some (.word (v.eval ρ)) := by
        simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, h, ht, Tag.val]
      simp [Expr.evalFuel, Runtime.lookupStorageBase?, hl, Runtime.derefMemoryValue]
      rfl
    · simp at h
  | castOp k b e =>
    cases k
    case uintCleanup =>
      by_cases hb : b = 256
      · subst hb
        simp only [wordAtom] at h
        have ih := eval_wordAtom hrel e v n h (by simp [Expr.orderFuel] at hf; omega)
        simp only [Expr.evalFuel, ih]
        simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
          MonadLift.monadLift, hrel.checked, uintCleanup_256 _ (v.eval_lt ρ), SolI.ofExcept]
        rfl
      · simp [wordAtom, hb] at h
    all_goals simp [wordAtom] at h
  | _ => simp [wordAtom] at h

theorem intCast_word_eq_int (b w : Nat) : intCast? b (.word w) = intCast? b (.int w) := by
  simp [intCast?, Value.forceAbiLazy, Value.asStorageWord?, bind, Except.bind]

/-- A signed expression of the fragment evaluates to its word, held as a signed word, and never
reverts. -/
theorem eval_int {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) :
    ∀ (e : Expr) (v : WExpr) (fuel : Nat), eraseIntExpr S e = some v → Expr.orderFuel e < fuel →
      Expr.evalFuel fuel ctx rt e = .done (.ok (.int (v.eval ρ), rt)) := by
  intro e v fuel h hf
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  cases e with
  | intWord w =>
    simp only [eraseIntExpr, Option.some.injEq] at h
    subst h
    simp [Expr.evalFuel, WExpr.eval, normWord, SolidCore.Solidity.Shared.norm, modulus_eq]
    rfl
  | var x =>
    simp only [eraseIntExpr] at h
    split at h
    · rename_i ht
      have hl : rt.lookupLocal? x = some (.int (v.eval ρ)) := by
        simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, h, ht, Tag.val]
      simp [Expr.evalFuel, Runtime.lookupStorageBase?, hl, Runtime.derefMemoryValue]
      rfl
    · simp at h
  | castOp k b e =>
    cases k
    case intCleanup =>
      by_cases hb : b = 256
      · subst hb
        simp only [eraseIntExpr] at h
        have ih := eval_int hrel e v n h (by simp [Expr.orderFuel] at hf; omega)
        simp only [Expr.evalFuel, ih]
        simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
          MonadLift.monadLift, intCleanup_256 _ _ (v.eval_lt ρ), SolI.ofExcept]
        rfl
      · simp [eraseIntExpr, hb] at h
    case intCast =>
      cases hi : eraseIntExpr S e with
      | some v0 =>
        simp only [eraseIntExpr, hi, Option.bind_eq_bind, Option.bind_some] at h
        have hv0 := v0.eval_lt ρ
        have ih := eval_int hrel e v0 n hi (by simp [Expr.orderFuel] at hf; omega)
        by_cases hb : b = 256
        · subst hb
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Expr.evalFuel, ih]
          simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
            MonadLift.monadLift, intCast_256 _ hv0, SolI.ofExcept]
          rfl
        · by_cases hb2 : 0 < b ∧ b < 256
          · simp only [hb, hb2, and_self, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [Expr.evalFuel, ih]
            simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
              MonadLift.monadLift, intCast_lt _ _ hv0 hb2, SolI.ofExcept, eval_sextCast ρ hb2]
            rfl
          · simp [hb, hb2] at h
      | none =>
        simp only [eraseIntExpr, hi, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨v0, h0, h⟩ := h
        have hv0 := v0.eval_lt ρ
        have ih := eval_wordAtom hrel e v0 n h0 (by simp [Expr.orderFuel] at hf; omega)
        by_cases hb : b = 256
        · subst hb
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Expr.evalFuel, ih]
          simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
            MonadLift.monadLift, intCast_word_eq_int, intCast_256 _ hv0, SolI.ofExcept]
          rfl
        · by_cases hb2 : 0 < b ∧ b < 256
          · simp only [hb, hb2, and_self, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [Expr.evalFuel, ih]
            simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
              MonadLift.monadLift, intCast_word_eq_int, intCast_lt _ _ hv0 hb2, SolI.ofExcept,
              eval_sextCast ρ hb2]
            rfl
          · simp [hb, hb2] at h
    all_goals simp [eraseIntExpr] at h
  | binary op l r =>
    have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
    have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
    cases op
    case div | mod =>
      simp only [eraseIntExpr] at h
      obtain ⟨a, b, w, hl, hr, happ, hw, rfl⟩ := intFold_spec h
      have ihl := eval_int hrel l (.lit a) n hl hfl
      have ihr := eval_int hrel r (.lit b) n hr hfr
      simp only [WExpr.eval] at ihl ihr
      simp only [Expr.evalFuel, ihr, ihl, hrel.checked]
      simp [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
        SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure, happ, WExpr.eval,
        Nat.mod_eq_of_lt hw, ihl, ihr]
    all_goals simp [eraseIntExpr] at h
  | _ => simp [eraseIntExpr] at h

theorem xor_ones (a : Nat) (ha : a < 2 ^ 256) : Nat.xor (2 ^ 256 - 1) a = 2 ^ 256 - 1 - a := by
  have h1 : (BitVec.allOnes 256 ^^^ BitVec.ofNat 256 a).toNat = Nat.xor (2 ^ 256 - 1) a := by
    simp [BitVec.toNat_xor]; omega
  rw [← h1, BitVec.allOnes_xor, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

/-- SolidCore's signed value of a word: itself below `2 ^ 255`, else less `2 ^ 256`. -/
theorem signedValue_eq (w : Nat) (hw : w < wordSize) :
    SolidCore.Solidity.Shared.signedValue w =
      if w < 2 ^ 255 then (w : Int) else (w : Int) - 2 ^ 256 := by
  have hn : SolidCore.Solidity.Shared.norm w = w := norm_lt hw
  have hv : (EvmYul.UInt256.ofNat w).val.val = w := by
    rw [show (EvmYul.UInt256.ofNat w).val.val = (EvmYul.UInt256.ofNat w).toNat from rfl,
      toNat_ofNat_u256, Nat.mod_eq_of_lt hw]
  unfold SolidCore.Solidity.Shared.signedValue SolidCore.Solidity.Shared.toEvmWord
    EvmYul.UInt256.fromSigned
  rw [hn]
  simp only [EvmYul.UInt256.toNat, hv]
  split
  · rfl
  · rw [show EvmYul.UInt256.size - 1 = 2 ^ 256 - 1 from rfl, xor_ones w hw]
    have : w ≤ 2 ^ 256 - 1 := Nat.le_sub_one_of_lt hw
    push_cast [Nat.cast_sub this, Nat.cast_sub (show 1 ≤ 2 ^ 256 by decide)]
    omega

/-- SolidCore's checked cleanup of a signed word to `b` bits, `0 < b < 256`, keeps a word that is
its own sign extension and panics with `0x11` on any other. -/
theorem intCleanup_lt (w b : Nat) (hw : w < wordSize) (hb : 0 < b ∧ b < 256) :
    intCleanup? true b (.int w) = if sextNat b w = w then .ok (.int w) else .error (.panic 0x11) := by
  have hn : SolidCore.Solidity.Shared.norm w = w := norm_lt hw
  have hb' : (0 < b && b ≤ 256) = true := by simp; omega
  obtain ⟨hP, hPW, -, hh⟩ := pow_facts hb
  have hP255 : 2 ^ b ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
  have hiff := sextNat_eq_iff hb hw
  have hy := Nat.mod_lt w (Nat.two_pow_pos b)
  have hcast : intCast? b (.int w) = .ok (.int (sextNat b w)) := by
    simp only [intCast?, Value.forceAbiLazy, Value.asStorageWord?, hn, hb', ↓reduceIte, bind,
      Except.bind, pure, Except.pure]
    unfold sextNat
    have hWM : SolidCore.Solidity.Source.wordModulus = wordSize := rfl
    have hWM' : SolidCore.Solidity.Shared.wordModulus = wordSize := rfl
    simp only [hWM, hWM']
    generalize 2 ^ (b - 1) = h at *
    generalize 2 ^ b = P at *
    split
    · have h1 : wordSize - P + w % P < wordSize := by
        have := Nat.add_lt_add_left hy (wordSize - P)
        rwa [Nat.sub_add_cancel (Nat.le_of_lt hPW)] at this
      rw [norm_lt h1, Nat.add_comm]
    · rw [norm_lt (Nat.lt_trans hy hPW)]
  simp only [intCleanup?, Value.forceAbiLazy, Value.asStorageWord?, hn, hb', ↓reduceIte, bind,
    Except.bind, Bool.true_and, signedValue_eq w hw]
  rw [hcast]
  have hW : wordSize = 2 ^ 256 := rfl
  rw [hW] at hiff hw
  generalize 2 ^ (b - 1) = h at *
  simp only [Int.ofNat_eq_coe]
  by_cases hs : sextNat b w = w
  · have hr := hiff.mp hs
    rw [if_pos hs, hs, if_neg]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt]
    split <;> constructor <;> omega
  · have hr : ¬ (w < h ∨ 2 ^ 256 - h ≤ w) := fun h' => hs (hiff.mpr h')
    rw [if_neg hs, if_pos]
    · rfl
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    generalize 2 ^ b = P at *
    simp only [Nat.reducePow, Int.reducePow] at hr hw hP255 ⊢
    split
    · right; omega
    · left; omega

theorem signedToWord_ofNat (n : Nat) (h : n < wordSize) :
    SolidCore.Solidity.Shared.signedToWord (n : Int) = n := by
  simp only [SolidCore.Solidity.Shared.signedToWord, SolidCore.Solidity.Shared.ofEvmWord,
    EvmYul.UInt256.toSigned]
  show SolidCore.Solidity.Shared.norm (EvmYul.UInt256.ofNat n).toNat = n
  rw [toNat_ofNat_u256, Nat.mod_eq_of_lt h, norm_lt h]

theorem signedToWord_neg (n : Nat) (h : n < wordSize) :
    SolidCore.Solidity.Shared.signedToWord (Int.negSucc n) = wordSize - 1 - n := by
  simp only [SolidCore.Solidity.Shared.signedToWord, SolidCore.Solidity.Shared.ofEvmWord,
    EvmYul.UInt256.toSigned]
  have h1 : EvmYul.UInt256.size - 1 - n < wordSize := by
    rw [show EvmYul.UInt256.size = wordSize from rfl]; omega
  rw [toNat_ofNat_u256, Nat.mod_eq_of_lt h1, norm_lt h1]; rfl

theorem signedToWord_int (v : Int) (h1 : -2 ^ 256 < v) (h2 : v < 2 ^ 256) :
    ((SolidCore.Solidity.Shared.signedToWord v : Nat) : Int) = (v + 2 ^ 256) % 2 ^ 256 := by
  cases v with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast] at h1 h2 ⊢
    rw [signedToWord_ofNat n (by simp only [wordSize]; omega)]
    omega
  | negSucc n =>
    rw [signedToWord_neg n (by simp only [wordSize]; simp only [Int.negSucc_eq] at h1; omega)]
    simp only [Int.negSucc_eq, wordSize] at h1 h2 ⊢
    omega

theorem checkedSignedAdd_eq (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    checkedSignedAdd true a b =
      if ((2 ^ 255 ≤ a ↔ 2 ^ 255 ≤ b) ∧ (2 ^ 255 ≤ (a + b) % wordSize ↔ ¬ 2 ^ 255 ≤ a))
      then .error RevertData.overflow else .ok ((a + b) % wordSize) := by
  simp only [checkedSignedAdd, checkedSignedWord, signedInt256InRange, signedIntMin, signedIntMax,
    SolidCore.Solidity.Shared.halfWordModulus, signedValue_eq a ha, signedValue_eq b hb, Bool.true_and,
    Int.ofNat_eq_natCast]
  have hW : wordSize = 2 ^ 256 := rfl
  rw [hW] at ha hb ⊢
  by_cases h1 : 2 ^ 255 ≤ a <;> by_cases h2 : 2 ^ 255 ≤ b <;>
    by_cases h3 : 2 ^ 255 ≤ (a + b) % 2 ^ 256 <;>
    simp only [h1, h2, h3, Nat.not_le.mp, show ¬ (a < 2 ^ 255) ↔ 2 ^ 255 ≤ a from Nat.not_lt,
      iff_self, true_iff, iff_true, not_true_eq_false, not_false_eq_true, and_true, true_and,
      false_iff, iff_false, and_false, false_and, ↓reduceIte, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] <;>
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (congr 1; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
         rw [signedToWord_int _ (by push_cast at *; omega) (by push_cast at *; omega)]; push_cast; omega)


theorem apply_sadd (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply true .add (.int a) (.int b) =
      if ((2 ^ 255 ≤ a ↔ 2 ^ 255 ≤ b) ∧ (2 ^ 255 ≤ (a + b) % wordSize ↔ ¬ 2 ^ 255 ≤ a))
      then .error (.panic 0x11) else .ok (.int ((a + b) % wordSize)) := by
  simp only [BinaryOp.apply, Value.forceAbiLazy, bind, Except.bind, BinaryOp.applySignedWord,
    checkedSignedAdd_eq a b ha hb]
  by_cases hR : ((2 ^ 255 ≤ a ↔ 2 ^ 255 ≤ b) ∧ (2 ^ 255 ≤ (a + b) % wordSize ↔ ¬ 2 ^ 255 ≤ a))
  · rw [if_pos hR, if_pos hR]; rfl
  · rw [if_neg hR, if_neg hR]; rfl

theorem eraseIntCleaned_codes {S : SymState} {e : Expr} {gs : List WExpr} {v : WExpr} (ρ : Val)
    (h : eraseIntCleaned S e = some (gs, v)) : failCode ρ gs = 0x11 := by
  unfold eraseIntCleaned at h
  split at h
  · split at h
    · obtain ⟨v', -, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [failCode_single]
      split <;> rfl
    · obtain ⟨v', -, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
  · obtain ⟨v', -, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl
  · simp at h

/-- The values of a list of signed expressions, left to right, each by `step`. -/
theorem eval_intList (ρ : Val) (S : SymState) (rt : Runtime)
    (F : Nat → Runtime → List Expr → SolI (List Value × Runtime))
    (step : Expr → SolI (Value × Runtime))
    (hF : ∀ n e es, F (n + 1) rt (e :: es) = (do
      let (v, rt1) ← step e
      let (vs, rt2) ← F n rt1 es
      pure (v :: vs, rt2)))
    (hnil : ∀ n, F (n + 1) rt [] = pure ([], rt))
    (hstep : ∀ e v, eraseIntExpr S e = some v → step e = .done (.ok (.int (v.eval ρ), rt))) :
    ∀ (es : List Expr) (vs : List WExpr) (fuel : Nat), es.mapM (eraseIntExpr S) = some vs →
      Expr.listEvalFuel es ≤ fuel →
      F fuel rt es = .done (.ok (vs.map (fun e => Value.int (e.eval ρ)), rt)) := by
  intro es
  induction es with
  | nil =>
    intro vs fuel h hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact hnil n
  | cons e es ih =>
    intro vs fuel h hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, he, vs', hes, rfl⟩ := h
    simp only [Expr.listEvalFuel] at hf
    have hpos : 1 ≤ Expr.listEvalFuel es := by cases es <;> simp [Expr.listEvalFuel]
    rw [hF, hstep e v he]
    simp only [bind_done_ok']
    rw [ih vs' n hes (by omega)]
    simp only [bind_done_ok']
    rfl

theorem retVals_ints (ρ : Val) : ∀ (vs : List WExpr),
    retVals ρ (vs.map fun _ => Tag.int) vs = vs.map fun e => Value.int (e.eval ρ)
  | [] => rfl
  | v :: vs => by
    show Tag.int.val (v.eval ρ) :: retVals ρ (vs.map fun _ => Tag.int) vs = _
    rw [retVals_ints ρ vs]; rfl

/-- SolidCore evaluates a returned signed expression to its word, past its overflow check. -/
theorem eval_intG {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) :
    ∀ (e : Expr) (gs : List WExpr) (v : WExpr) (fuel : Nat), eraseIntG S e = some (gs, v) →
      Expr.orderFuel e < fuel →
      Expr.evalFuel fuel ctx rt e =
        if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic 0x11)))
        else .done (.ok (.int (v.eval ρ), rt)) := by
  intro e gs v fuel h hf
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  unfold eraseIntG at h
  split at h
  · rename_i e'
    have ih := eval_intG hrel e' gs v n h (by simp [Expr.orderFuel] at hf; omega)
    simp only [Expr.evalFuel, ih]
    by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
    · simp only [hg, ↓reduceIte]; rfl
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
        MonadLift.monadLift, intCleanup_256 _ _ (v.eval_lt ρ), SolI.ofExcept]
      rfl
  · rename_i b e' _
    split at h
    · rename_i hb
      obtain ⟨v', hv', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have ih := eval_int hrel e' v' n hv' (by simp [Expr.orderFuel] at hf; omega)
      simp only [Expr.evalFuel, ih, hrel.checked]
      simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
        MonadLift.monadLift, intCleanup_lt _ _ (v'.eval_lt ρ) hb, SolI.ofExcept]
      have hg := eval_sextGuard ρ hb v'
      by_cases hs : sextNat b (v'.eval ρ) = v'.eval ρ
      · have h0 : (sextGuard b v').eval ρ = 0 := hg.mpr hs
        simp [hs, h0] <;> rfl
      · have h0 : ¬ (sextGuard b v').eval ρ = 0 := fun h' => hs (hg.mp h')
        simp [hs, h0] <;> rfl
    · simp at h
  · rename_i l r
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨vl, hl, vr, hr, rfl, rfl⟩ := h
    have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
    have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
    have ihl := eval_int hrel l vl n hl hfl
    have ihr := eval_int hrel r vr n hr hfr
    have hal := vl.eval_lt ρ
    have har := vr.eval_lt ρ
    have hg := eval_saddGuard ρ vl vr
    simp only [Expr.evalFuel, ihr, ihl, hrel.checked]
    by_cases hc : ((2 ^ 255 ≤ vl.eval ρ ↔ 2 ^ 255 ≤ vr.eval ρ) ∧
        (2 ^ 255 ≤ (vl.eval ρ + vr.eval ρ) % wordSize ↔ ¬ 2 ^ 255 ≤ vl.eval ρ))
    · have h0 : (saddGuard vl vr).eval ρ ≠ 0 := hg.mpr hc
      simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
        SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure, ihl, apply_sadd _ _ hal har]
      simp only [if_pos hc]
      simp [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
        SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure, apply_sadd _ _ hal har, hc, h0,
        ihl, ihr]
      all_goals rfl
    · have h0 : (saddGuard vl vr).eval ρ = 0 := by
        by_contra hne; exact hc (hg.mp hne)
      simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
        SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure, ihl, apply_sadd _ _ hal har]
      simp only [if_neg hc]
      simp [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
        SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure, apply_sadd _ _ hal har, hc, h0,
        ihl, ihr, WExpr.eval, BinOp.eval, Nat.mod_mod]
      all_goals rfl
  · obtain ⟨v', hv', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    exact eval_int hrel e v' (n + 1) hv' hf

theorem eraseIntG_codes (S : SymState) (e : Expr) :
    ∀ {g : List WExpr} {v : WExpr}, eraseIntG S e = some (g, v) → ∀ x ∈ g, codeOf x = 0x11 := by
  fun_induction eraseIntG S e with
  | case1 e' ih => exact ih
  | case2 =>
    intro g v he
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx; rfl
  | case3 => intro g v he; simp at he
  | case4 =>
    intro g v he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨_, _, _, _, rfl, rfl⟩ := he
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx; rfl
  | case5 =>
    intro g v he
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp

theorem eraseIntGs_codes {S : SymState} : ∀ {es : List Expr} {gs vs : List WExpr},
    eraseIntGs S es = some (gs, vs) → ∀ g ∈ gs, codeOf g = 0x11 := by
  intro es
  induction es with
  | nil => intro gs vs h; simp only [eraseIntGs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cons e es ih =>
    intro gs vs h
    simp only [eraseIntGs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨g, v⟩, he, ⟨gs', vs'⟩, hes, rfl, rfl⟩ := h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact eraseIntG_codes S e he x hx
    · exact ih hes x hx

/-- A left-to-right list of returned signed expressions gives their words, past their checks. -/
theorem eval_intGList (ρ : Val) (S : SymState) (rt : Runtime)
    (F : Nat → Runtime → List Expr → SolI (List Value × Runtime))
    (step : Expr → SolI (Value × Runtime))
    (hF : ∀ n e es, F (n + 1) rt (e :: es) = (do
      let (v, rt1) ← step e
      let (vs, rt2) ← F n rt1 es
      pure (v :: vs, rt2)))
    (hnil : ∀ n, F (n + 1) rt [] = pure ([], rt))
    (hstep : ∀ e g v, eraseIntG S e = some (g, v) → step e =
      if g.any (fun x => x.eval ρ != 0) then .done (.error (.revert (.panic 0x11)))
      else .done (.ok (.int (v.eval ρ), rt))) :
    ∀ (es : List Expr) (gs vs : List WExpr) (fuel : Nat), eraseIntGs S es = some (gs, vs) →
      Expr.listEvalFuel es ≤ fuel →
      F fuel rt es =
        if gs.any (fun x => x.eval ρ != 0) then .done (.error (.revert (.panic 0x11)))
        else .done (.ok (vs.map (fun e => Value.int (e.eval ρ)), rt)) := by
  intro es
  induction es with
  | nil =>
    intro gs vs fuel h hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
    simp only [eraseIntGs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hnil n
  | cons e es ih =>
    intro gs vs fuel h hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
    simp only [eraseIntGs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨g, v⟩, he, ⟨gs', vs'⟩, hes, rfl, rfl⟩ := h
    simp only [Expr.listEvalFuel] at hf
    have hpos : 1 ≤ Expr.listEvalFuel es := by cases es <;> simp [Expr.listEvalFuel]
    rw [hF, hstep e g v he, List.any_append]
    by_cases h1 : g.any (fun x => x.eval ρ != 0) = true
    · simp [h1]; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      rw [bind_done_ok', ih gs' vs' n hes (by omega)]
      by_cases h2 : gs'.any (fun x => x.eval ρ != 0) = true <;> simp [h2] <;> rfl

theorem eval_returnList_intG (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) {es : List Expr} {gs vs : List WExpr}
    (h : eraseIntGs S es = some (gs, vs)) :
    Expr.evalReturnList ctx rt es =
      if gs.any (fun x => x.eval ρ != 0) then .done (.error (.revert (.panic 0x11)))
      else .done (.ok (vs.map (fun e => Value.int (e.eval ρ)), rt)) :=
  eval_intGList ρ S rt (Expr.evalReturnListFuel · ctx) (Expr.evalReturnValue ctx rt)
    (fun _ _ _ => by simp only [Expr.evalReturnListFuel]) (fun _ => by simp only [Expr.evalReturnListFuel])
    (fun e g v he => by
      unfold Expr.evalReturnValue
      split
      · rename_i x
        have hmem : rt.lookupMemoryRef? x = none := by
          unfold eraseIntG at he
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
          obtain ⟨v', hv', -, -⟩ := he
          simp only [eraseIntExpr] at hv'
          split at hv'
          · rename_i ht
            have hl : rt.lookupLocal? x = some (.int (v'.eval ρ)) := by
              simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, hv', ht, Tag.val]
            simp [Runtime.lookupMemoryRef?, hl]
          · simp at hv'
        simp only [hmem]
        exact eval_intG hrel _ g v _ he (Nat.lt_succ_self _)
      · exact eval_intG hrel _ g v _ he (Nat.lt_succ_self _))
    es gs vs _ h le_rfl

/-- A return of signed expressions of the fragment gives their words, held as signed words. -/
theorem eval_returnList_int (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) {es : List Expr} {vs : List WExpr}
    (h : es.mapM (eraseIntExpr S) = some vs) :
    Expr.evalReturnList ctx rt es = .done (.ok (vs.map (fun e => Value.int (e.eval ρ)), rt)) :=
  eval_intList ρ S rt (Expr.evalReturnListFuel · ctx) (Expr.evalReturnValue ctx rt)
    (fun _ _ _ => by simp only [Expr.evalReturnListFuel]) (fun _ => by simp only [Expr.evalReturnListFuel])
    (fun e v he => by
      unfold Expr.evalReturnValue
      split
      · rename_i x
        have hmem : rt.lookupMemoryRef? x = none := by
          simp only [eraseIntExpr] at he
          split at he
          · rename_i ht
            have hl : rt.lookupLocal? x = some (.int (v.eval ρ)) := by
              simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, he, ht, Tag.val]
            simp [Runtime.lookupMemoryRef?, hl]
          · simp at he
        simp only [hmem]
        exact eval_int hrel _ v _ he (Nat.lt_succ_self _)
      · exact eval_int hrel _ v _ he (Nat.lt_succ_self _))
    es vs _ h le_rfl

/-! ## Simulation -/

/-- What SolidCore's result of a statement holds of the leaf it erases to. -/
def LeafRel (ρ : Val) (E : EraseEnv) (ctx : Context) : Result → Leaf → Prop
  | .normal rt, .normal S => StmtRel ρ E ctx rt S
  | .returned rt vs, .returned S ws ts =>
    StmtRel ρ E ctx rt S ∧ vs = retVals ρ ts ws
  | .reverted _ r, .reverted f => r = f.data
  -- a raised revert's data encode to its bytes, for a contract of the erasure's errors
  | .reverted _ r, .raised out => ctx.errorDecls = E.errors → E.facts.Hold ρ ∧
      ∃ name d ws, E.errors.find? (fun d => d.name == name) = some d ∧
        errArgsOk E.facts d.fields ws = true ∧ d.selector < 2 ^ 32 ∧ out = errBytes d.selector ws ∧
        r = .custom name (ws.map fun e => Value.word (e.eval ρ))
  | _, _ => False

/-- Split on whether the overflow conditions `c` fire: then the statement reverts with
`Panic(0x11)`, as its guarded leaf does; otherwise go on past them. -/
local macro "guard_cases " h:ident " : " c:term : tactic => `(tactic|
  (by_cases $h:ident : $c = true
   focus
     simp only [$h:ident, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.or_assoc, failCode_append,
       List.any_append, failCode_overflow]
     first
       | exact ⟨_, rfl, rfl⟩
       | exact ⟨.reverted _ (.panic _), by split <;> (try split) <;> first | rfl | simp_all, rfl⟩
   simp only [$h:ident, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false,
     Bool.or_assoc, failCode_append, List.any_append]))

theorem caught_exprResult (ρ : Val) (gs : List WExpr) (v : WExpr) (rt : Runtime) :
    (exprResult ρ gs v rt).caught =
      .done (.ok (if gs.any (fun g => g.eval ρ != 0) then .error (.panic (failCode ρ gs))
        else .ok (.word (v.eval ρ), rt))) := by
  unfold exprResult
  split <;> rfl

theorem eval_eq (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : ExprRel ρ fields ctx rt S) {e : Expr} {gs : List WExpr} {v : WExpr}
    (h : eraseExpr fields S e = some (gs, v)) : Expr.eval ctx rt e = exprResult ρ gs v rt :=
  eval_erase ρ fields ctx rt S hrel e gs v _ h (Nat.lt_succ_self _)

theorem Br.bind_eval (ρ : Val) {b b' : Br} {k : SymState → Option Br} (h : b.bind k = some b') :
    match b.eval ρ with
    | .normal S => ∃ c, k S = some c ∧ b'.eval ρ = c.eval ρ
    | l => b'.eval ρ = l := by
  induction b generalizing b' with
  | leaf l =>
    cases l with
    | normal S => exact ⟨b', h, rfl⟩
    | returned S vs ts => simp only [Br.bind, Option.some.injEq] at h; subst h; rfl
    | reverted p => simp only [Br.bind, Option.some.injEq] at h; subst h; rfl
    | raised out => simp only [Br.bind, Option.some.injEq] at h; subst h; rfl
  | ite c t e iht ihe =>
    simp only [Br.bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, e', he, rfl⟩ := h
    simp only [Br.eval]
    by_cases hc : c.eval ρ = 0
    · simp only [hc, ↓reduceIte]; exact ihe he
    · simp only [hc, ↓reduceIte]; exact iht ht

theorem eval_seq_of (ρ : Val) (E : EraseEnv) (ctx : Context) (n : Nat)
    (ih : ∀ s S b, eraseStmt E n s S = some b → ∀ rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.eval n E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ)) :
    ∀ ss S b, eraseSeq (eraseStmt E n) ss S = some b → ∀ rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.evalList n E.tbl ctx rt ss = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ) := by
  intro ss
  induction ss with
  | nil =>
    intro S b h rt hrel
    simp only [eraseSeq, Option.some.injEq] at h
    subst h
    exact ⟨.normal rt, by rw [Stmt.evalList]; rfl, hrel⟩
  | cons s rest ihs =>
    intro S b h rt hrel
    simp only [eraseSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b1, h1, hb⟩ := h
    obtain ⟨r1, hr1, hl1⟩ := ih s S b1 h1 rt hrel
    have hbe := Br.bind_eval ρ hb
    simp only [Stmt.evalList, hr1, bind, EvmCompiler.Simulation.Interaction.bind]
    revert hl1 hbe
    cases b1.eval ρ with
    | normal S1 =>
      intro hl1 hbe
      obtain ⟨c, hc, hce⟩ := hbe
      cases r1 <;> simp only [LeafRel] at hl1
      rename_i rt1
      obtain ⟨r, hr, hl⟩ := ihs S1 c hc rt1 hl1
      exact ⟨r, hr, hce ▸ hl⟩
    | returned S1 vs ts =>
      intro hl1 hbe
      cases r1 <;> simp only [LeafRel] at hl1
      exact ⟨_, rfl, hbe ▸ hl1⟩
    | reverted p =>
      intro hl1 hbe
      cases p <;> cases r1 <;> simp only [LeafRel] at hl1
      all_goals exact ⟨_, rfl, by rw [hbe]; exact hl1⟩
    | raised out =>
      intro hl1 hbe
      cases r1 <;> simp only [LeafRel] at hl1
      exact ⟨_, rfl, by rw [hbe]; exact hl1⟩

theorem StmtRel.popScope {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hr : StmtRel ρ E ctx rt S) : StmtRel ρ E ctx rt.popScope S.pop :=
  { hr with frames := by simp [Runtime.popScope, SymState.pop, hr.frames, List.map_drop] }

theorem LeafRel.popScope {ρ : Val} {E : EraseEnv} {ctx : Context}
    {r : Result} {l : Leaf} (h : LeafRel ρ E ctx r l) :
    LeafRel ρ E ctx (r.mapRuntime Runtime.popScope) (l.mapS SymState.pop) := by
  cases r <;> cases l <;> simp only [LeafRel, Result.mapRuntime, Leaf.mapS] at h ⊢
  · exact h.popScope
  · exact ⟨h.1.popScope, h.2⟩
  all_goals (rename_i p; cases p <;> simp_all [LeafRel])

theorem StmtRel.pushScope {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (h : StmtRel ρ E ctx rt S) : StmtRel ρ E ctx rt.pushScope S.push :=
  { h with frames := by simp [Runtime.pushScope, SymState.push, h.frames, frameOfT] }

theorem caught_done_ok {α : Type} (a : α) :
    SolI.caught (EvmCompiler.Simulation.Interaction.done (.ok a) : SolI α) =
      EvmCompiler.Simulation.Interaction.done (.ok (.ok a)) := rfl

theorem bind_done_ok {α β : Type} (a : α) (k : α → SolI β) :
    ((EvmCompiler.Simulation.Interaction.done (.ok a) : SolI α) >>= k) = k a := rfl

/-- SolidCore stores a word to an unsigned or `address` field as `fieldWrite` of its slot's word. -/
theorem store_storeField {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : StoreFieldOk ctx x f) (hw : rt.state.loadSlot f.slot < wordSize) (v : Nat)
    (hv : v < wordSize) (sx : Bool) :
    rt.storeStorageFieldWithDeepClear ctx x (.word v) sx =
      .ok { rt with state := (rt.state.storeSlot f.slot
        (fieldWrite (rt.state.loadSlot f.slot) v f.packedOffset f.packedBytes)) } := by
  have := hf.bytes
  have := hf.fits
  rcases hf.layout with hl | hl <;>
  · simp [Runtime.storeStorageFieldWithDeepClear, hf.find, hl, Runtime.storageMaterializedValue,
      Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, Runtime.storeStorageField,
      coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_lt hv,
      State.storeFieldWord, StorageField.isPacked, SolidCore.Solidity.Source.wordBytes,
      State.storeFieldSlot, hf.transient, bind, Except.bind, pure, Except.pure, State.loadFieldSlot,
      fieldWrite, wordReplaceBitRange, StorageField.packedBitWidth, StorageField.packedBitOffset,
      norm_lt hw]
    by_cases h : f.packedOffset = 0 ∧ f.packedBytes = 32
    · simp [h]
    · have hob8 : f.packedOffset * 8 + f.packedBytes * 8 ≤ 256 := by omega
      rw [if_pos (by omega), if_neg h, if_neg (by omega),
        replace_eq hw v _ _ hob8, norm_lt (replace_lt hw v _ _ hob8)]

theorem store_field {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : FieldOk ctx x f) (hw : rt.state.loadSlot f.slot < wordSize) (v : Nat)
    (hv : v < wordSize) (sx : Bool) :
    rt.storeStorageFieldWithDeepClear ctx x (.word v) sx =
      .ok { rt with state := (rt.state.storeSlot f.slot
        (fieldWrite (rt.state.loadSlot f.slot) v f.packedOffset f.packedBytes)) } := by
  have := hf.bytes
  have := hf.fits
  simp [Runtime.storeStorageFieldWithDeepClear, hf.find, hf.layout, Runtime.storageMaterializedValue,
    Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, Runtime.storeStorageField,
    coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_lt hv,
    State.storeFieldWord, StorageField.isPacked, SolidCore.Solidity.Source.wordBytes,
    State.storeFieldSlot, hf.transient, bind, Except.bind, pure, Except.pure, State.loadFieldSlot,
    fieldWrite, wordReplaceBitRange, StorageField.packedBitWidth, StorageField.packedBitOffset,
    norm_lt hw]
  by_cases h : f.packedOffset = 0 ∧ f.packedBytes = 32
  · simp [h]
  · have hob8 : f.packedOffset * 8 + f.packedBytes * 8 ≤ 256 := by omega
    rw [if_pos (by omega), if_neg h, if_neg (by omega),
      replace_eq hw v _ _ hob8, norm_lt (replace_lt hw v _ _ hob8)]

theorem store_boolField {ctx : Context} {rt : Runtime} {x : String} {f : StorageField}
    (hf : BoolFieldOk ctx x f) (hw : rt.state.loadSlot f.slot < wordSize) (v : Nat)
    (hv : v ≤ 1) (sx : Bool) :
    rt.storeStorageFieldWithDeepClear ctx x (.word v) sx =
      .ok { rt with state := (rt.state.storeSlot f.slot
        (fieldWrite (rt.state.loadSlot f.slot) v f.packedOffset 1)) } := by
  have := hf.fits
  have hob8 : f.packedOffset * 8 + 1 * 8 ≤ 256 := by omega
  have hv' : v < wordSize := Nat.lt_of_le_of_lt hv (by decide)
  have hwe : (wordEq v 0 = true ∨ wordEq v 1 = true) := by
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide
  simp [Runtime.storeStorageFieldWithDeepClear, hf.find, hf.layout, Runtime.storageMaterializedValue,
    Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, Runtime.storeStorageField,
    coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_lt hv',
    State.storeFieldWord, StorageField.isPacked, SolidCore.Solidity.Source.wordBytes,
    State.storeFieldSlot, hf.transient, bind, Except.bind, State.loadFieldSlot,
    fieldWrite, wordReplaceBitRange, StorageField.packedBitWidth, StorageField.packedBitOffset,
    norm_lt hw, hf.bytes, hwe]
  have h1 := replace_eq hw v _ _ hob8
  have h2 := replace_lt hw v _ _ hob8
  simp only [Nat.one_mul, show (2:Nat) ^ 8 = 256 from rfl] at h1 h2
  rw [h1, norm_lt h2]

/-- Writing the word `w` to the literal slot `k` keeps the relation. -/
theorem StmtRel.writeLit {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {k : Nat} (hk : k < wordSize) (w : WExpr) :
    StmtRel ρ E ctx { rt with state := rt.state.storeSlot k (w.eval ρ) }
      { S with writes := S.writes.set (.lit k) w } := by
  have h := hrel.write (.lit k) w
  simp only [WExpr.eval, Nat.mod_eq_of_lt hk] at h
  exact h

/-- Writing `writeFieldK` to the literal slot `k` keeps the relation with the storage that
holds `writeField` there. -/
theorem StmtRel.writeLitK {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {k : Nat} (hk : k < wordSize) (old w : WExpr) (off bytes : Nat) :
    StmtRel ρ E ctx { rt with state := rt.state.storeSlot k ((Generic.writeField old w off bytes).eval ρ) }
      { S with writes := S.writes.set (.lit k) (Generic.writeFieldK E.facts k old w off bytes) } := by
  have h := hrel.writeLit hk (Generic.writeFieldK E.facts k old w off bytes)
  rwa [writeFieldK_eval hrel.facts] at h

/-- `StmtRel.writeField` with the slot set to `writeFieldK`. -/
theorem StmtRel.writeFieldK {ρ : Val} {E : EraseEnv} {ctx : Context}
    {rt : Runtime} {S : SymState} (hrel : StmtRel ρ E ctx rt S) {x : String}
    {f : StorageField} (hfx : FieldOk ctx x f) (w : WExpr) :
    StmtRel ρ E ctx
      { rt with state := (rt.state.storeSlot f.slot
        ((Generic.writeField (S.writes.read (.lit f.slot)) w f.packedOffset f.packedBytes).eval ρ)) }
      { S with writes := (S.writes.set (.lit f.slot)
        (Generic.writeFieldK E.facts f.slot (S.writes.read (.lit f.slot)) w f.packedOffset
          f.packedBytes)) } :=
  hrel.writeLitK hfx.slot _ w _ _

/-- A `bool` field writes its `writeField` of the slot's symbolic word, of a word at most 1. -/
theorem StmtRel.bool_w {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {f : StorageField} (hfx : BoolFieldOk ctx x f)
    (w : WExpr) (hw : w.eval ρ ≤ 1) (sx : Bool) :
    rt.storeStorageFieldWithDeepClear ctx x (.word (w.eval ρ)) sx =
      .ok { rt with state := (rt.state.storeSlot f.slot
        ((Generic.writeField (S.writes.read (.lit f.slot)) w f.packedOffset 1).eval ρ)) } := by
  have hsl : rt.state.loadSlot f.slot = (S.writes.read (.lit f.slot)).eval ρ :=
    slot_read hrel.expr hfx.slot
  have hslw : rt.state.loadSlot f.slot < wordSize := hsl ▸ WExpr.eval_lt _ _
  have := hfx.fits
  simp only [store_boolField hfx hslw _ hw, writeField_eval ρ _ _ (by omega) (by decide), hsl]

/-- A word field reads its `readField` and writes its `writeField` of the slot's symbolic word. -/
theorem StmtRel.field_rw {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {f : StorageField} (hfx : FieldOk ctx x f) :
    ResolvedLValue.read ctx rt (.storageField x) =
        .ok (.word ((readField (S.writes.read (.lit f.slot)) f.packedOffset f.packedBytes).eval ρ)) ∧
      ∀ (w : WExpr) (sx : Bool), rt.storeStorageFieldWithDeepClear ctx x (.word (w.eval ρ)) sx =
        .ok { rt with state := (rt.state.storeSlot f.slot
          ((Generic.writeField (S.writes.read (.lit f.slot)) w f.packedOffset f.packedBytes).eval ρ)) } := by
  have hsl : rt.state.loadSlot f.slot = (S.writes.read (.lit f.slot)).eval ρ :=
    slot_read hrel.expr hfx.slot
  have hslw : rt.state.loadSlot f.slot < wordSize := hsl ▸ WExpr.eval_lt _ _
  refine ⟨?_, fun w sx => ?_⟩
  · simp [ResolvedLValue.read, ResolvedLValue.readRaw, load_field hfx hslw, hsl,
      Runtime.derefMemoryValue, bind, Except.bind, readField_eval ρ _ hfx.fits hfx.bytes]
  · simp only [store_field hfx hslw _ (w.eval_lt ρ), writeField_eval ρ _ _ hfx.fits hfx.bytes, hsl]

/-- A field the fragment writes a word to stores its `writeField` of the slot's symbolic word. -/
theorem StmtRel.storeField_w {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {f : StorageField} (hfx : StoreFieldOk ctx x f)
    (w : WExpr) (sx : Bool) : rt.storeStorageFieldWithDeepClear ctx x (.word (w.eval ρ)) sx =
        .ok { rt with state := (rt.state.storeSlot f.slot
          ((Generic.writeField (S.writes.read (.lit f.slot)) w f.packedOffset f.packedBytes).eval ρ)) } := by
  have hsl : rt.state.loadSlot f.slot = (S.writes.read (.lit f.slot)).eval ρ :=
    slot_read hrel.expr hfx.slot
  have hslw : rt.state.loadSlot f.slot < wordSize := hsl ▸ WExpr.eval_lt _ _
  simp only [store_storeField hfx hslw _ (w.eval_lt ρ), writeField_eval ρ _ _ hfx.fits hfx.bytes, hsl]

/-- The overflow check of a checked binary operation of the fragment on two words. -/
theorem apply_erased (ρ : Val) {op : BinaryOp} {o : BinOp} (ho : binOf op = some o) (l r : WExpr) :
    BinaryOp.apply true op (.word (l.eval ρ)) (.word (r.eval ρ)) =
      if (overflow o l r).toList.any (fun g => g.eval ρ != 0) then .error (.panic 0x11)
      else .ok (.word ((WExpr.bin o l r).eval ρ)) := by
  have hl := l.eval_lt ρ
  have hr := r.eval_lt ρ
  cases op <;> simp only [binOf, reduceCtorEq, Option.some.injEq] at ho <;> subst ho
  · rw [apply_add _ _ hl hr]
    simp only [overflow, Option.toList_some, List.any_cons, List.any_nil, Bool.or_false, guard_add]
    by_cases h : wordSize ≤ l.eval ρ + r.eval ρ <;> simp [h, WExpr.eval, BinOp.eval, Nat.mod_mod]
  · rw [apply_sub _ _ hl hr]
    simp only [overflow, Option.toList_some, List.any_cons, List.any_nil, Bool.or_false, guard_sub]
    by_cases h : l.eval ρ < r.eval ρ <;> simp [h, WExpr.eval, BinOp.eval, Nat.mod_mod]
  · rw [apply_mul _ _ hl hr]
    simp only [overflow, Option.toList_some, List.any_cons, List.any_nil, Bool.or_false, guard_mul]
    by_cases h : wordSize ≤ l.eval ρ * r.eval ρ <;> simp [h, WExpr.eval, BinOp.eval, Nat.mod_mod]
  all_goals simp only [apply_bitAnd _ _ hl hr, apply_bitOr _ _ hl hr, apply_bitXor _ _ hl hr,
    apply_lt _ _ hl hr, apply_gt _ _ hl hr, apply_eq _ _ hl hr, overflow, Option.toList_none,
    List.any_nil, Bool.false_eq_true, ↓reduceIte, WExpr.eval, BinOp.eval]
  all_goals split_ifs <;> rfl

theorem failCode_cleanup (ρ : Val) {b : Nat} {w : WExpr} {cg : List WExpr}
    (h : cleanupGuard b w = some cg) : failCode ρ cg = 0x11 := by
  unfold cleanupGuard at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp
    · simp at h

theorem cleanupGuard_spec (ρ : Val) {b : Nat} {w : WExpr} {cg : List WExpr}
    (h : cleanupGuard b w = some cg) :
    0 < b ∧ b ≤ 256 ∧ cg.any (fun g => g.eval ρ != 0) = !decide (w.eval ρ < 2 ^ b) := by
  have hw := w.eval_lt ρ
  unfold cleanupGuard at h
  split at h
  · rename_i hb
    subst hb
    simp only [Option.some.injEq] at h
    subst h
    simp [hw]
  · split at h
    · rename_i _ hb
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨hb.1, by omega, ?_⟩
      have hpos := Nat.two_pow_pos b
      have hm : (2 ^ b - 1) % wordSize = 2 ^ b - 1 :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hpos (by decide))
          (Nat.pow_le_pow_right (by decide) (by omega)))
      by_cases hc : w.eval ρ < 2 ^ b
      · have : ¬ 2 ^ b - 1 < w.eval ρ := by omega
        simp [WExpr.eval, BinOp.eval, hm, this, hc]
      · have : 2 ^ b - 1 < w.eval ρ := by omega
        simp [WExpr.eval, BinOp.eval, hm, this, hc]
    · simp at h

/-- A left-to-right evaluator of expressions of the fragment, whose step gives each expression's
erased word without touching the runtime, gives the list's words after their overflow conditions.
`Expr.evalListFuel`, `Expr.evalReturnListFuel` and `Expr.evalRefArgListFuel` are such
evaluators. -/
theorem eval_wordList (ρ : Val) (fields : List StorageField) (S : SymState) (rt : Runtime)
    (F : Nat → Runtime → List Expr → SolI (List Value × Runtime))
    (step : Nat → Expr → SolI (Value × Runtime))
    (hF : ∀ n e es, F (n + 1) rt (e :: es) = (do
      let (v, rt1) ← step n e
      let (vs, rt2) ← F n rt1 es
      pure (v :: vs, rt2)))
    (hnil : ∀ n, F (n + 1) rt [] = pure ([], rt))
    (hstep : ∀ n e g v, eraseExpr fields S e = some (g, v) → e.orderFuel < n →
      step n e = exprResult ρ g v rt) :
    ∀ (es : List Expr) (gs vs : List WExpr) (fuel : Nat), eraseExprs fields S es = some (gs, vs) →
      Expr.listEvalFuel es ≤ fuel →
      F fuel rt es =
        if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gs))))
        else .done (.ok (vs.map (fun e => Value.word (e.eval ρ)), rt)) := by
  intro es
  induction es with
  | nil =>
    intro gs vs fuel h hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
    simp only [eraseExprs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hnil n
  | cons e es ih =>
    intro gs vs fuel h hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
    simp only [eraseExprs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨g, v⟩, he, ⟨gs', vs'⟩, hes, rfl, rfl⟩ := h
    simp only [Expr.listEvalFuel] at hf
    have hpos : 1 ≤ Expr.listEvalFuel es := by cases es <;> simp [Expr.listEvalFuel]
    rw [hF, hstep n e g v he (by omega), bind_exprResult, List.any_append]
    by_cases h1 : g.any (fun g => g.eval ρ != 0) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_or, failCode_append]
      rw [ih gs' vs' n hes (by omega)]
      by_cases h2 : gs'.any (fun g => g.eval ρ != 0) = true <;> simp [h2] <;> rfl

/-- A local of the fragment holds a word: it is neither a memory reference nor a storage base. -/
theorem var_refs {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : ExprRel ρ fields ctx rt S) {x : String} {g : List WExpr} {v : WExpr}
    (he : eraseExpr fields S (.var x) = some (g, v)) :
    rt.lookupMemoryRef? x = none ∧ rt.lookupStorageBase? x = none := by
  simp only [eraseExpr, Option.map_eq_some_iff] at he
  obtain ⟨ex, hex, -⟩ := he
  have hl := hrel.locals x ex hex
  exact ⟨by simp [Runtime.lookupMemoryRef?, hl], by simp [Runtime.lookupStorageBase?, hl]⟩

theorem eval_returnList (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime)
    (S : SymState) (hrel : ExprRel ρ fields ctx rt S) {es : List Expr} {gs vs : List WExpr}
    (h : eraseExprs fields S es = some (gs, vs)) :
    Expr.evalReturnList ctx rt es =
      if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gs))))
      else .done (.ok (vs.map (fun e => Value.word (e.eval ρ)), rt)) :=
  eval_wordList ρ fields S rt (Expr.evalReturnListFuel · ctx) (fun _ => Expr.evalReturnValue ctx rt)
    (fun _ _ _ => by simp only [Expr.evalReturnListFuel]) (fun _ => by simp only [Expr.evalReturnListFuel])
    (fun _ e g v he _ => by
      unfold Expr.evalReturnValue
      split
      · simp only [(var_refs hrel he).1]; exact eval_eq ρ fields ctx rt S hrel he
      · exact eval_eq ρ fields ctx rt S hrel he)
    es gs vs _ h le_rfl


theorem storeSlot_mod (st : State) (k w : Nat) : st.storeSlot (k % wordSize) w = st.storeSlot k w := by
  simp only [State.storeSlot, StorageMap.insertLoop, norm_mod, Nat.mod_mod]

/-- SolidCore writes the entry of a mapping at a key word to the slot `solHash key slot`. -/
theorem storeIndex_map {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {k : Nat}
    (hk : mapOf? E.fields x = some k) {w v : Nat} (hw : w < wordSize) (hv : v < wordSize) :
    rt.storeStorageIndexWithDeepClear ctx x (.word w) (.word v) =
      .ok { rt with state := rt.state.storeSlot (solHash w k) v } := by
  obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
  rcases hf.layout with hl | hl <;>
  simp [Runtime.storeStorageIndexWithDeepClear, hf.find, hl, mappingStorageSlotForKey,
    coerceMappingKeyWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_lt hw,
    norm_lt hv, bind, Except.bind, State.storeStorageLayoutAtWithDeepClear,
    State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt, coerceStorageWordAs,
    Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel,
    StorageLayout.clearDepth, mappingStorageSlot_eq, pure, Except.pure]

/-- A compound assignment `target op= rhs` with a `uint b` cleanup, whose target resolves to `lv`
after the overflow conditions `gi` and holds the word `cur`: the right side's overflow
conditions, the target's, the operation's and the cleanup's range check, then the write of the
new word, which `wr` and `S'` relate. -/
theorem eval_compound (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat) {op : BinaryOp} {b : Nat} {target rhs : Expr}
    {gs gi cg : List WExpr} {v cur : WExpr} {o : BinOp} {lv : ResolvedLValue}
    {wr : WExpr → Runtime} {S' : WExpr → SymState}
    (hv : eraseExpr E.fields S rhs = some (gs, v))
    (hres : ∀ F, target.orderFuel < F → Expr.resolveLValueFuel F ctx rt target =
      if gi.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gi))))
      else .done (.ok (lv, rt)))
    (ho : binOf op = some o) (hcg : cleanupGuard b (.bin o cur v) = some cg)
    (hrd : lv.read ctx rt = .ok (.word (cur.eval ρ)))
    (hwr : ∀ w : WExpr, lv.write ctx rt (.word (w.eval ρ)) = .ok (wr w))
    (hrelw : ∀ w, StmtRel ρ E ctx (wr w) (S' w)) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt
        (.exprStmt (.assignment (some op) (some (.uint b)) target rhs)) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((guards (gs ++ gi ++ (overflow o cur v).toList ++ cg)
        (.leaf (.normal (S' (.bin o cur v))))).eval ρ) := by
  obtain ⟨hb0, hb, hcgv⟩ := cleanupGuard_spec ρ hcg
  have hcl : ValueCleanup.apply true (.uint b) (.word ((WExpr.bin o cur v).eval ρ)) =
      if (WExpr.bin o cur v).eval ρ < 2 ^ b then .ok (.word ((WExpr.bin o cur v).eval ρ))
      else .error (.panic 0x11) := uintCleanup_lt _ _ (WExpr.eval_lt ρ _) hb0 hb
  rw [Stmt.eval]
  simp only [Expr.eval, Expr.orderFuel]
  rw [Expr.evalFuel, eval_erase ρ E.fields ctx rt S hrel.expr rhs gs v _ hv (by omega),
    bind_exprResult, guards_eval]
  simp only [any_append]
  guard_cases hg : gs.any (fun g => g.eval ρ != 0)
  rw [hres _ (by omega)]
  guard_cases hgi : gi.any (fun g => g.eval ρ != 0)
  simp only [bind_done_ok, pure, EvmCompiler.Simulation.Interaction.pure, liftM, monadLift,
    MonadLift.monadLift, SolI.ofExcept, hrd, hrel.checked, apply_erased ρ ho, hcgv]
  guard_cases ho' : (overflow o cur v).toList.any (fun g => g.eval ρ != 0)
  simp only [bind_done_ok]
  cases op
  all_goals first | (simp [binOf] at ho; done) | skip
  all_goals
  dsimp only
  rw [hcl]
  by_cases hc : (WExpr.bin o cur v).eval ρ < 2 ^ b
  · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_done_ok, hwr]
    exact ⟨_, rfl, hrelw _⟩
  · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl, by simp only [failCode_cleanup ρ hcg]; rfl⟩

/-- A compound assignment to a mapping's entry, `m[i] op= rhs` with a `uint b` cleanup: the
right side's and the key's overflow conditions, the operation's, the cleanup's range check, then
the write of the entry's slot word. -/
theorem eval_mapAssign (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat) {op : BinaryOp} {b : Nat} {x : String} {i rhs : Expr}
    {k : Nat} {gs gi : List WExpr} {v key : WExpr} {o : BinOp} {cg : List WExpr}
    (hk : mapOf? E.fields x = some k) (hv : eraseExpr E.fields S rhs = some (gs, v))
    (hi : eraseExpr E.fields S i = some (gi, key)) (ho : binOf op = some o)
    (hcg : cleanupGuard b (.bin o (S.writes.read (mkHash key (.lit k))) v) = some cg) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt
        (.exprStmt (.assignment (some op) (some (.uint b)) (.storageRead .element x [i]) rhs)) =
        .done (.ok r) ∧
      LeafRel ρ E ctx r ((guards (gs ++ gi ++ (overflow o (S.writes.read (mkHash key (.lit k))) v).toList ++ cg)
        (.leaf (.normal { S with writes := (S.writes.set (mkHash key (.lit k))
          (.bin o (S.writes.read (mkHash key (.lit k))) v)) }))).eval ρ) := by
  obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
  have hsl : (mkHash key (.lit f.slot)).eval ρ = solHash (key.eval ρ) f.slot % wordSize := by
    simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot]
  refine eval_compound ρ E ctx rt S hrel n (lv := .storageIndex x (.word (key.eval ρ)))
    (wr := fun w => { rt with state := rt.state.storeSlot ((mkHash key (.lit f.slot)).eval ρ) (w.eval ρ) })
    (S' := fun w => { S with writes := S.writes.set (mkHash key (.lit f.slot)) w })
    hv (fun F hF => ?_) ho hcg ?_ (fun w => ?_) (fun w => hrel.write _ w)
  · obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
    simp only [Expr.orderFuel, Expr.listEvalFuel] at hF
    rw [Expr.resolveLValueFuel]
    simp only []
    rw [eval_erase ρ E.fields ctx rt S hrel.expr i gi key _ hi (by omega), bind_exprResult]
    rfl
  · simp [ResolvedLValue.read, ResolvedLValue.readRaw, loadIndex_map hrel.expr hk (key.eval_lt ρ),
      Writes.eval_read hrel.ok, hsl, Runtime.derefMemoryValue, bind, Except.bind]
  · simp only [ResolvedLValue.write, storeIndex_map hrel hk (key.eval_lt ρ) (w.eval_lt ρ), hsl,
      storeSlot_mod]

/-- A plain write of a `bool` word to a mapping to `bool`'s entry stores the word in the entry's
slot. -/
theorem storeIndex_boolMap {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {k : Nat}
    (hk : boolMapOf? E.fields x = some k) {w v : Nat} (hw : w < wordSize) (hv : v ≤ 1) :
    rt.storeStorageIndexWithDeepClear ctx x (.word w) (.word v) =
      .ok { rt with state := rt.state.storeSlot (solHash w k) v } := by
  obtain ⟨f, hf, rfl⟩ := boolMapOf?_spec hrel.fields hk
  have hv' : v = 0 ∨ v = 1 := by omega
  rcases hf.layout with hl | hl <;> rcases hv' with rfl | rfl <;>
  simp [Runtime.storeStorageIndexWithDeepClear, hf.find, hl, mappingStorageSlotForKey,
    coerceMappingKeyWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_lt hw,
    bind, Except.bind, State.storeStorageLayoutAtWithDeepClear,
    State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt, coerceStorageWordAs,
    Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel,
    StorageLayout.clearDepth, mappingStorageSlot_eq, pure, Except.pure, wordEq,
    SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hw]

/-- SolidCore writes the element of a fixed-size array of words at a constant index below its
length to the slot `slot + index`. -/
theorem storeIndex_arr {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {k n : Nat}
    (hk : arrOf? E.fields x = some (k, n)) {j v : Nat} (hj : j < n) (hv : v < wordSize) :
    rt.storeStorageIndexWithDeepClear ctx x (.word j) (.word v) =
      .ok { rt with state := rt.state.storeSlot (k + j) v } := by
  obtain ⟨f, hf, rfl⟩ := arrOf?_spec hrel.fields hk
  have hfit : f.slot + n ≤ wordSize := hf.fits
  have hsum : f.slot + j < wordSize := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit
  have hjw : j < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_left j f.slot) hsum
  have hn : ¬ n ≤ j := Nat.not_le_of_lt hj
  rcases hf.layout with hlay | hlay
  · simp [Runtime.storeStorageIndexWithDeepClear, hf.find, hlay, Value.expectWord, norm_lt hjw,
      hn, arrSlot hf hj, bind, Except.bind, State.storeStorageLayoutAtWithDeepClear,
      State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt, coerceStorageWordAs,
      Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel,
      StorageLayout.clearDepth, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_lt hv]
  · simp only [Runtime.storeStorageIndexWithDeepClear, hf.find, hlay, ptrLayout, Value.expectWord,
      norm_lt hjw, bind, Except.bind]
    rw [structSlot hf hj]
    simp [State.storeStorageLayoutAtWithDeepClear, State.storeStorageLayoutAtWithDeepClearFuelMode,
      State.storeStorageLayoutAt, StorageLayout.clearDepth, wordField, wordReplaceBitRange,
      coerceStorageWordAs, Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep,
      Runtime.derefMemoryValueWithFuel, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?,
      SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hv, bind, Except.bind, pure,
      Except.pure]

/-- A plain write of a word to a nested mapping's entry stores the word in the entry's slot. -/
theorem storePath_map2 {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {k : Nat}
    (hk : map2Of? E.fields x = some k) {w1 w2 v : Nat} (h1 : w1 < wordSize) (h2 : w2 < wordSize)
    (hv : v < wordSize) :
    rt.storeStoragePathWithDeepClear ctx x [.word w1, .word w2] (.word v) =
      .ok { rt with state := rt.state.storeSlot (solHash w2 (solHash w1 k)) v } := by
  obtain ⟨f, hf, rfl⟩ := map2Of?_spec hrel.fields hk
  rw [Runtime.storeStoragePathWithDeepClear, Runtime.storeStorageBasePathWithDeepClear]
  simp only [Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, bind, Except.bind, pure, Except.pure]
  rw [resolve_map2 hf h1 h2]
  simp [State.storeStorageLayoutAtWithDeepClear, State.storeStorageLayoutAtWithDeepClearFuelMode,
    State.storeStorageLayoutAt, coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?,
    Value.asStorageWord?, norm_lt hv, StorageLayout.clearDepth, bind, Except.bind, pure, Except.pure]

/-- A storage-to-storage copy into a mapping's entry (`m[i] = n` with a storage right side) stores
through the entry's storage path, with or without sign extension, the same word
`storeIndex_map` stores. -/
theorem storeBase_map {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {k : Nat}
    (hk : mapOf? E.fields x = some k) {w v : Nat} (hw : w < wordSize) (hv : v < wordSize)
    (se : Bool) :
    rt.storeStorageBasePathWithDeepClear ctx (.field x) [.word w] (.word v) se =
      .ok { rt with state := rt.state.storeSlot (solHash w k) v } := by
  obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
  rw [Runtime.storeStorageBasePathWithDeepClear]
  simp only [Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, bind, Except.bind, pure, Except.pure]
  rw [resolve_map hf hw]
  cases se <;>
  simp [State.storeStorageLayoutAtWithDeepClear, State.storeStorageLayoutAtWithDeepClearFuelMode,
    State.storeStorageLayoutAt, coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?,
    Value.asStorageWord?, norm_lt hv, StorageLayout.clearDepth, bind, Except.bind, pure, Except.pure]

/-- A storage-to-storage copy into a mapping-to-`bool` entry stores through the entry's storage
path the same word `storeIndex_boolMap` stores. -/
theorem storeBase_boolMap {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {k : Nat}
    (hk : boolMapOf? E.fields x = some k) {w v : Nat} (hw : w < wordSize) (hv : v ≤ 1)
    (se : Bool) :
    rt.storeStorageBasePathWithDeepClear ctx (.field x) [.word w] (.word v) se =
      .ok { rt with state := rt.state.storeSlot (solHash w k) v } := by
  obtain ⟨f, hf, rfl⟩ := boolMapOf?_spec hrel.fields hk
  have hv' : v = 0 ∨ v = 1 := by omega
  rw [Runtime.storeStorageBasePathWithDeepClear]
  simp only [Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, bind, Except.bind, pure, Except.pure]
  rw [resolve_boolMap hf hw]
  cases se <;> rcases hv' with rfl | rfl <;>
  simp [State.storeStorageLayoutAtWithDeepClear, State.storeStorageLayoutAtWithDeepClearFuelMode,
    State.storeStorageLayoutAt, coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?,
    Value.asStorageWord?, StorageLayout.clearDepth, bind, Except.bind, pure, Except.pure, wordEq,
    SolidCore.Solidity.Shared.norm, modulus_eq]

/-- The slot of a fixed-size array's element at a constant index below its length, through its
storage path: the array's slot plus the index, past the bounds check. -/
theorem resolve_arr {ctx : Context} {rt : Runtime} {x : String} {f : StorageField} {n : Nat}
    (hf : ArrOk ctx x f n) {j : Nat} (hj : j < n) :
    (rt.resolveStorageBasePath ctx (.field x) [.word j] = .ok (f.slot + j, .scalar .uint256)) ∨
    (rt.resolveStorageBasePath ctx (.field x) [.word j] = .ok (f.slot + j, wordField)) := by
  have hfit : f.slot + n ≤ wordSize := hf.fits
  have hsum : f.slot + j < wordSize := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit
  have hjw : j < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_left j f.slot) hsum
  have hn : ¬ n ≤ j := Nat.not_le_of_lt hj
  rcases hf.layout with hlay | hlay
  · left
    simp [Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hf.find, hlay,
      hf.transient, State.resolveStoragePathSlot, Value.expectWord, norm_lt hjw, hn, arrSlot hf hj,
      bind, Except.bind, pure, Except.pure]
  · right
    have hs : f.slot < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum
    have hfo : StorageLayouts.fieldOffsetAndLayout? j 0 (List.replicate n wordField) =
        some (j, wordField) := by
      have := fieldFrom_wordFields n j 0 hj
      simpa [StorageLayouts.fieldOffsetAndLayout?] using this
    simp [Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hf.find, hlay, ptrLayout,
      hf.transient, State.resolveStoragePathSlot, Value.expectWord, norm_lt hjw,
      structFieldStorageSlot?, hfo, normWord, norm_lt hs, norm_lt hsum, bind, Except.bind,
      pure, Except.pure, Option.bind]

/-- A storage-to-storage copy into a fixed-size array or struct element at a constant index below
its length stores through the element's storage path, with or without sign extension, the same word
`storeIndex_arr` stores. -/
theorem storeBase_arr {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {k n : Nat}
    (hk : arrOf? E.fields x = some (k, n)) {j v : Nat} (hj : j < n) (hv : v < wordSize)
    (se : Bool) :
    rt.storeStorageBasePathWithDeepClear ctx (.field x) [.word j] (.word v) se =
      .ok { rt with state := rt.state.storeSlot (k + j) v } := by
  obtain ⟨f, hf, rfl⟩ := arrOf?_spec hrel.fields hk
  rw [Runtime.storeStorageBasePathWithDeepClear]
  simp only [Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, bind, Except.bind, pure, Except.pure]
  rcases resolve_arr hf hj with hres | hres <;> rw [hres]
  · cases se <;>
    simp [State.storeStorageLayoutAtWithDeepClear, State.storeStorageLayoutAtWithDeepClearFuelMode,
      State.storeStorageLayoutAt, coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?,
      Value.asStorageWord?, norm_lt hv, StorageLayout.clearDepth, bind, Except.bind, pure, Except.pure]
  · cases se <;>
    simp [State.storeStorageLayoutAtWithDeepClear, State.storeStorageLayoutAtWithDeepClearFuelMode,
      State.storeStorageLayoutAt, StorageLayout.clearDepth, wordField, wordReplaceBitRange,
      coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?,
      SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hv, bind, Except.bind, pure,
      Except.pure]

/-- `storePtr` with or without sign extension, as a storage-to-storage copy into a struct
pointer's field stores. -/
theorem storeBase_ptr {ctx : Context} {rt : Runtime} {s n j off v : Nat} (hs : s < wordSize)
    (hj : j < wordSize) (hoff : ptrField? n j = some off) (hv : v < wordSize) (se : Bool) :
    rt.storeStorageBasePathWithDeepClear ctx (.slot s (ptrLayout n)) [.word j] (.word v) se =
      .ok { rt with state := rt.state.storeSlot ((s + off) % wordSize) v } := by
  cases se <;>
  simp [Runtime.storeStorageBasePathWithDeepClear, resolvePtr hs hj hoff,
    Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel,
    State.storeStorageLayoutAtWithDeepClear, State.storeStorageLayoutAtWithDeepClearFuelMode,
    State.storeStorageLayoutAt, StorageLayout.clearDepth, wordField, wordReplaceBitRange,
    coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?,
    SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt hv, bind, Except.bind, pure,
    Except.pure]

/-- `storePath_map2` with or without sign extension, as a storage-to-storage copy into a nested
mapping's entry stores. -/
theorem storeBase_map2 {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {k : Nat}
    (hk : map2Of? E.fields x = some k) {w1 w2 v : Nat} (h1 : w1 < wordSize) (h2 : w2 < wordSize)
    (hv : v < wordSize) (se : Bool) :
    rt.storeStorageBasePathWithDeepClear ctx (.field x) [.word w1, .word w2] (.word v) se =
      .ok { rt with state := rt.state.storeSlot (solHash w2 (solHash w1 k)) v } := by
  obtain ⟨f, hf, rfl⟩ := map2Of?_spec hrel.fields hk
  rw [Runtime.storeStorageBasePathWithDeepClear]
  simp only [Runtime.storageMaterializedValue, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, bind, Except.bind, pure, Except.pure]
  rw [resolve_map2 hf h1 h2]
  cases se <;>
  simp [State.storeStorageLayoutAtWithDeepClear, State.storeStorageLayoutAtWithDeepClearFuelMode,
    State.storeStorageLayoutAt, coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?,
    Value.asStorageWord?, norm_lt hv, StorageLayout.clearDepth, bind, Except.bind, pure, Except.pure]

/-- SolidCore resolves the target `m[i]` to the entry at `i`'s word, after `i`'s overflow
checks. -/
theorem resolve_storageIndex (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime)
    (S : SymState) (hrel : ExprRel ρ fields ctx rt S) (x : String) {i : Expr} {gi : List WExpr}
    {key : WExpr} (hi : eraseExpr fields S i = some (gi, key)) :
    (LValue.resolveWithRuntime (.storageIndex x i) ctx rt).caught =
      .done (.ok (if gi.any (fun g => g.eval ρ != 0) then .error (.panic (failCode ρ gi))
        else .ok (.storageIndex x (.word (key.eval ρ)), rt))) := by
  simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.storageIndex,
    Expr.orderFuel, Expr.listEvalFuel]
  rw [Expr.resolveLValueFuel]
  rw [eval_erase ρ fields ctx rt S hrel i gi key _ hi (by omega)]
  unfold exprResult
  split <;> rfl

/-- SolidCore pops a dynamic array of words: Panic(0x31) when its length word is 0, else it clears
the last element's slot, then stores the length one less. -/
def popLen (L : Nat) : Nat := (L + (wordSize - 1)) % wordSize

def popSlot (k L : Nat) : Nat := (popLen L + dynamicArrayDataSlot k % wordSize) % wordSize

theorem pop_dyn {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {x : String} {k : Nat} (hk : dynOf? E.fields x = some k) :
    rt.storageArrayPop ctx x =
      if rt.state.loadSlot k = 0 then .error (.panic 0x31)
      else .ok { rt with state := State.storeSlot (State.storeSlot rt.state
        (popSlot k (rt.state.loadSlot k)) 0) k (popLen (rt.state.loadSlot k)) } := by
  obtain ⟨f, hD, rfl⟩ := dynOf?_spec hrel.fields hk
  have hw : rt.state.loadSlot f.slot < wordSize := by
    rw [slot_read hrel.expr hD.slot]; exact WExpr.eval_lt _ _
  by_cases h0 : rt.state.loadSlot f.slot = 0
  · simp [Runtime.storageArrayPop, hD.find, hD.layout, h0, wordEq, RevertData.popEmptyArray,
      bind, Except.bind, pure, Except.pure]
  · have hsub := subWord_eq (rt.state.loadSlot f.slot) 1 hw (by decide)
    simp [Runtime.storageArrayPop, hD.find, hD.layout, h0, wordEq, hsub,
      popSlot, popLen, dynamicArrayLayoutStorageSlotAndLayout?, StorageLayout.arrayElementOffsetAndLayout?,
      StorageLayout.slotSpan, State.clearStorageLayoutAtDeep, StorageLayout.clearDepth,
      State.clearStorageLayoutAtFuel, coerceStorageWordAs, Ty.defaultValue, normWord,
      SolidCore.Solidity.Shared.norm, modulus_eq, bind, Except.bind, pure, Except.pure,
      norm_lt hw, Nat.mod_eq_of_lt hw, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?]
    rw [Nat.add_comm (dynamicArrayDataSlot f.slot)]

/-- SolidCore resolves the target `p[i]` through a storage pointer `p` to the whole state variable
`t`, of an index with no overflow checks, to `t`'s entry at the index's word. -/
theorem resolve_ptrIndex (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime)
    (S : SymState) (hrel : ExprRel ρ fields ctx rt S) {p t : String} (ht : S.ref? p = some t)
    {i : Expr} {key : WExpr} (hi : eraseExpr fields S i = some ([], key)) :
    (LValue.resolveWithRuntime (.index (.var p) i) ctx rt).caught =
      .done (.ok (.ok (.storageIndex t (.word (key.eval ρ)), rt))) := by
  have hp := hrel.refs p t ht
  have hbase : rt.lookupStorageBase? p = some (.field t) := by
    simp [Runtime.lookupStorageBase?, hp]
  simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel]
  rw [Expr.resolveLValueFuel, Expr.resolveLValueFuel]
  simp only [hbase, pure, EvmCompiler.Simulation.Interaction.pure, bind_done_ok,
    eval_erase ρ fields ctx rt S hrel i [] key (1 + i.orderFuel + 1) hi (by omega), exprResult,
    List.any_nil, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- SolidCore resolves the target `m[i1][i2]` to the path of the two keys' words, after their
overflow checks. -/
theorem resolve_index2 (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime)
    (S : SymState) (hrel : ExprRel ρ fields ctx rt S) (x : String) {i1 i2 : Expr}
    {g1 g2 : List WExpr} {k1 k2 : WExpr} (h1 : eraseExpr fields S i1 = some (g1, k1))
    (h2 : eraseExpr fields S i2 = some (g2, k2)) :
    (LValue.resolveWithRuntime (.index (.storageIndex x i1) i2) ctx rt).caught =
      .done (.ok (if (g1 ++ g2).any (fun g => g.eval ρ != 0) then .error (.panic (failCode ρ (g1 ++ g2)))
        else .ok (.storagePath x [.word (k1.eval ρ), .word (k2.eval ρ)], rt))) := by
  simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.storageIndex,
    Expr.orderFuel, Expr.listEvalFuel]
  rw [Expr.resolveLValueFuel]
  rw [Expr.resolveLValueFuel]
  rw [eval_erase ρ fields ctx rt S hrel i1 g1 k1 _ h1 (by omega), bind_exprResult]
  by_cases hg1 : g1.any (fun g => g.eval ρ != 0) = true
  · simp only [hg1, any_append, failCode_append, Bool.true_or, ↓reduceIte]
    rfl
  · simp only [hg1, Bool.false_eq_true, ↓reduceIte, bind_done_ok, pure,
      EvmCompiler.Simulation.Interaction.pure]
    rw [eval_erase ρ fields ctx rt S hrel i2 g2 k2 _ h2 (by omega), bind_exprResult]
    by_cases hg2 : g2.any (fun g => g.eval ρ != 0) = true
    · simp only [hg2, hg1, any_append, failCode_append, Bool.or_true, ↓reduceIte, Bool.false_eq_true]
      rfl
    · simp only [hg2, any_append, hg1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem eval_exprList (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime)
    (S : SymState) (hrel : ExprRel ρ fields ctx rt S) {es : List Expr} {gs vs : List WExpr}
    (h : eraseExprs fields S es = some (gs, vs)) :
    Expr.evalList ctx rt es =
      if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gs))))
      else .done (.ok (vs.map (fun e => Value.word (e.eval ρ)), rt)) :=
  eval_wordList ρ fields S rt (Expr.evalListFuel · ctx) (Expr.evalFuel · ctx rt)
    (fun _ _ _ => by simp only [Expr.evalListFuel]) (fun _ => by simp only [Expr.evalListFuel])
    (fun n e g v he hn => eval_erase ρ fields ctx rt S hrel e g v n he hn) es gs vs _ h le_rfl


theorem materialize_words (ctx : Context) (rt : Runtime) (ρ : Val) : ∀ ws : List WExpr,
    rt.materializeForValueUseList ctx (ws.map fun e => Value.word (e.eval ρ)) =
      .ok (ws.map fun e => Value.word (e.eval ρ))
  | [] => rfl
  | w :: ws => by
    simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse,
      Runtime.materializeForValueUseFuel, materialize_words ctx rt ρ ws, bind, Except.bind, pure,
      Except.pure]

/-- SolidCore emits a log of the fragment as the log the erasure appends. -/
theorem emit_words (ρ : Val) (ctx : Context) (rt : Runtime) {name : String} {decl : EventDecl}
    {t : Nat} (hfind : ctx.eventDecl? name = some decl) (ht : decl.topic? = some t)
    {K : Facts} (hK : K.Hold ρ) {ws : List WExpr} (hok : evOk K decl.fields ws = true) :
    ∃ ev rt', rt.emitEvent ctx name (ws.map fun e => Value.word (e.eval ρ)) = .ok rt' ∧
      rt'.state.events = rt.state.events ++ [ev] ∧ rt'.locals = rt.locals ∧
      rt'.memory = rt.memory ∧ rt'.nextMemory = rt.nextMemory ∧
      rt'.state.storage = rt.state.storage ∧
      logOf ev = Log.eval ρ ⟨.lit t :: evTopics decl.fields ws, (evData decl.fields ws).flatMap wordOBytes⟩ := by
  obtain ⟨a, b, henc⟩ := encode_ok ρ hK decl.fields ws hok
  have hdata := encodeValues_ok ρ hK decl.fields ws hok
  have hun : (ws.map fun e => Value.word (e.eval ρ)).map Value.untagFixedBytes =
      ws.map fun e => Value.word (e.eval ρ) := by
    simp [Value.untagFixedBytes]
  simp only [Runtime.emitEvent, hun, hfind, ht, Option.isNone_some, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, EventDecl.encodeFields?, henc, hdata,
    SolidCore.Solidity.Shared.Log.append]
  refine ⟨?ev, ?rt', ?h0, ?ha, ?hb, ?hm, ?hn, ?hc, ?hd⟩
  case h0 => exact rfl
  case ha => exact rfl
  case hb => first | exact rfl | trivial
  case hm => first | exact rfl | trivial
  case hn => first | exact rfl | trivial
  case hc => first | exact rfl | trivial
  simp only [logOf, Log.eval, Option.toList_some, List.cons_append, List.nil_append, List.map_cons,
    WExpr.eval, norm_mod, List.map_map]
  refine Prod.ext ?_ ?_
  · simp only [List.cons.injEq]
    refine ⟨by first | rfl | trivial, ?_⟩
    apply List.map_congr_left
    intro e _
    simp [norm_mod, Nat.mod_eq_of_lt (e.eval_lt ρ)]
  · simp only [SolidCore.Solidity.Shared.Account.normalizeBytes, List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp, SolidCore.Solidity.Shared.Account.byte]
    cases b <;> simp [OByte.eval, Nat.mod_mod]

theorem eraseExprs_length {fields : List StorageField} {S : SymState} :
    ∀ {es : List Expr} {gs vs : List WExpr}, eraseExprs fields S es = some (gs, vs) →
      vs.length = es.length
  | [], gs, vs, h => by
    simp only [eraseExprs, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; rfl
  | e :: es, gs, vs, h => by
    simp only [eraseExprs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨g, v⟩, -, ⟨gs', vs'⟩, hes, h⟩ := h
    simp only [Prod.mk.injEq] at h
    rw [← h.2, List.length_cons, List.length_cons, eraseExprs_length hes]

theorem assignLocal_word {ρ : Val} {T : Tags} {rt : Runtime} {sc sc' : Scopes} {x : String} {v : WExpr}
    (hfr : rt.locals = sc.map (frameOfT ρ T)) (hx : T.get x = .word) (h : Scopes.set sc x v = some sc') :
    rt.assignLocal? x (.word (v.eval ρ)) = some { rt with locals := sc'.map (frameOfT ρ T) } := by
  obtain ⟨old, hold⟩ := Scopes.get?_of_set h
  have hl : rt.lookupLocal? x = some (.word (old.eval ρ)) := by
    simp [Runtime.lookupLocal?, hfr, envT_lookup, hold, hx]
  simp [Runtime.assignLocal?, hl, Value.coerceLike?, hfr, envT_assign ρ T x v hx sc, h]

theorem assignMany_words {ρ : Val} {T : Tags} : ∀ (xs : List String) (ws : List WExpr) (rt : Runtime)
    (sc sc' : Scopes), rt.locals = sc.map (frameOfT ρ T) → (∀ x ∈ xs, T.get x = .word) →
    Scopes.setMany sc xs ws = some sc' →
    rt.assignNamedValues? xs (ws.map fun e => .word (e.eval ρ)) =
        some { rt with locals := sc'.map (frameOfT ρ T) } ∧
      rt.assignNamedValuesRef? xs (ws.map fun e => .word (e.eval ρ)) =
        some { rt with locals := sc'.map (frameOfT ρ T) }
  | [], [], rt, sc, sc', hfr, _, h => by
    simp only [Scopes.setMany, Option.some.injEq] at h
    subst h
    rw [← hfr]
    exact ⟨rfl, rfl⟩
  | x :: xs, w :: ws, rt, sc, sc', hfr, ht, h => by
    simp only [Scopes.setMany, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sc1, h1, h2⟩ := h
    have ha := assignLocal_word hfr (ht x List.mem_cons_self) h1
    obtain ⟨ih1, ih2⟩ := assignMany_words xs ws { rt with locals := sc1.map (frameOfT ρ T) } sc1 sc' rfl
      (fun y hy => ht y (List.mem_cons_of_mem _ hy)) h2
    simp only [List.map_cons, Runtime.assignNamedValues?, Runtime.assignNamedValuesRef?,
      Runtime.assignLocalRefAware?, ha]
    exact ⟨ih1, ih2⟩
  | [], _ :: _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => by simp [Scopes.setMany] at h

theorem eval_refArgs (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime)
    (S : SymState) (hrel : ExprRel ρ fields ctx rt S) {es : List Expr} {gs vs : List WExpr}
    (h : eraseExprs fields S es = some (gs, vs)) :
    Expr.evalRefArgList ctx rt es =
      if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gs))))
      else .done (.ok (vs.map (fun e => Value.word (e.eval ρ)), rt)) :=
  eval_wordList ρ fields S rt (Expr.evalRefArgListFuel · ctx) (fun _ => Expr.evalRefArg ctx rt)
    (fun _ _ _ => by simp only [Expr.evalRefArgListFuel]) (fun _ => by simp only [Expr.evalRefArgListFuel])
    (fun _ e g v he _ => by
      unfold Expr.evalRefArg
      split
      · simp only [(var_refs hrel he).1, (var_refs hrel he).2]; exact eval_eq ρ fields ctx rt S hrel he
      · exact eval_eq ρ fields ctx rt S hrel he)
    es gs vs _ h le_rfl


theorem wordDecl_spec {b : BindingDecl} (h : wordDecl b = true) (v : Nat) :
    b.ty.coerceValue? (.word v) = some (.word v) ∧ b.defaultBinding = (b.name, .word 0) := by
  simp only [wordDecl, Bool.and_eq_true, Bool.not_eq_true'] at h
  have := wordTy_coerce h.1 v
  refine ⟨this.1, ?_⟩
  simp [BindingDecl.defaultBinding, h.2, (wordTy_coerce h.1 0).2]

theorem bindArgsRef_words (ρ : Val) : ∀ (ps : List BindingDecl) (vs : List WExpr),
    ps.all wordDecl = true → vs.length = ps.length →
    BindingDecl.bindArgsRef? ps (vs.map fun e => .word (e.eval ρ)) =
      some ((ps.zip vs).map fun p => (p.1.name, Value.word (p.2.eval ρ)))
  | [], [], _, _ => rfl
  | p :: ps, v :: vs, hp, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    have ih := bindArgsRef_words ρ ps vs hp.2 (by simpa using hl)
    simp [BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
      (wordDecl_spec hp.1 _).1, ih, bind, Option.bind]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem initialFrame_words (ρ : Val) (fn : InternalFunction) (vs : List WExpr)
    (hp : fn.params.all wordDecl = true) (hr : fn.returns.all wordDecl = true)
    (hl : vs.length = fn.params.length) :
    fn.initialFrame? (vs.map fun e => .word (e.eval ρ)) = some (frameOf ρ (callFrame fn vs)) := by
  have hd : fn.returnDefaultBindings = fn.returns.map fun r => (r.name, Value.word 0) := by
    simp only [InternalFunction.returnDefaultBindings]
    apply List.map_congr_left
    intro r hrm
    exact (wordDecl_spec (List.all_eq_true.mp hr r hrm) 0).2
  simp only [InternalFunction.initialFrame?, bindArgsRef_words ρ fn.params vs hp hl, hd, callFrame,
    frameOf, List.map_append, List.map_map]
  rfl

theorem wbArgsOk_length {K : Facts} : ∀ {ps : List BindingDecl} {vs : List WExpr},
    wbArgsOk K ps vs = true → vs.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [wbArgsOk, Bool.and_eq_true] at h
    simp [wbArgsOk_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [wbArgsOk] at h

theorem wbArg_coerce {K : Facts} {ρ : Val} (hK : K.Hold ρ) {p : BindingDecl} {v : WExpr}
    (h : wbArgOk K p v = true) : p.ty.coerceValue? (.word (v.eval ρ)) = some (.word (v.eval ρ)) := by
  unfold wbArgOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with h | ⟨⟨hty, -⟩, hb⟩
  · exact (wordDecl_spec h _).1
  · have hle := Nat.le_trans (bound_sound hK v) hb
    revert hty
    cases hpt : p.ty <;> simp only [reduceCtorEq, imp_false, not_true_eq_false, forall_const, IsEmpty.forall_iff]
    all_goals first | (intro h; cases h) | skip
    rcases (by omega : v.eval ρ = 0 ∨ v.eval ρ = 1) with h0 | h0 <;>
      simp [Ty.coerceValue?, wordEq, h0, SolidCore.Solidity.Shared.norm]

theorem bindArgsRef_wb (ρ : Val) {K : Facts} (hK : K.Hold ρ) : ∀ (ps : List BindingDecl) (vs : List WExpr),
    wbArgsOk K ps vs = true →
    BindingDecl.bindArgsRef? ps (vs.map fun e => .word (e.eval ρ)) =
      some ((ps.zip vs).map fun p => (p.1.name, Value.word (p.2.eval ρ)))
  | [], [], _ => rfl
  | p :: ps, v :: vs, h => by
    simp only [wbArgsOk, Bool.and_eq_true] at h
    have ih := bindArgsRef_wb ρ hK ps vs h.2
    simp [BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
      wbArg_coerce hK h.1, ih, bind, Option.bind]
  | [], _ :: _, h | _ :: _, [], h => by simp [wbArgsOk] at h

theorem initialFrame_wb (ρ : Val) {K : Facts} (hK : K.Hold ρ) (fn : InternalFunction) (vs : List WExpr)
    (hp : wbArgsOk K fn.params vs = true) (hr : fn.returns.all wordDecl = true) :
    fn.initialFrame? (vs.map fun e => .word (e.eval ρ)) = some (frameOf ρ (callFrame fn vs)) := by
  have hd : fn.returnDefaultBindings = fn.returns.map fun r => (r.name, Value.word 0) := by
    simp only [InternalFunction.returnDefaultBindings]
    apply List.map_congr_left
    intro r hrm
    exact (wordDecl_spec (List.all_eq_true.mp hr r hrm) 0).2
  simp only [InternalFunction.initialFrame?, bindArgsRef_wb ρ hK fn.params vs hp, hd, callFrame,
    frameOf, List.map_append, List.map_map]
  rfl

theorem deref_word' (rt : Runtime) (v : Nat) : rt.derefMemoryValueDeep (.word v) = .ok (.word v) := by
  simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel]

theorem retWB_default {r : BindingDecl} (h : retWB r = true) : r.defaultBinding = (r.name, .word 0) := by
  unfold retWB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨hty, hs⟩
  · exact (wordDecl_spec h 0).2
  · revert hty
    cases hpt : r.ty <;> simp only [reduceCtorEq, imp_false, not_true_eq_false, forall_const, IsEmpty.forall_iff]
    all_goals first | (intro h; cases h) | skip
    simp [BindingDecl.defaultBinding, hs, hpt, Ty.defaultValue]

theorem initialFrame_wbR (ρ : Val) {K : Facts} (hK : K.Hold ρ) (fn : InternalFunction) (vs : List WExpr)
    (hp : wbArgsOk K fn.params vs = true) (hr : fn.returns.all retWB = true) :
    fn.initialFrame? (vs.map fun e => .word (e.eval ρ)) = some (frameOf ρ (callFrame fn vs)) := by
  have hd : fn.returnDefaultBindings = fn.returns.map fun r => (r.name, Value.word 0) := by
    simp only [InternalFunction.returnDefaultBindings]
    apply List.map_congr_left
    intro r hrm
    exact retWB_default (List.all_eq_true.mp hr r hrm)
  simp only [InternalFunction.initialFrame?, bindArgsRef_wb ρ hK fn.params vs hp, hd, callFrame,
    frameOf, List.map_append, List.map_map]
  rfl

theorem collectRef_wb (ρ : Val) {K : Facts} (hK : K.Hold ρ) (rt : Runtime) (S : SymState)
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) : ∀ (rs : List BindingDecl) (ws : List WExpr),
    wbArgsOk K rs ws = true → rs.mapM (fun r => S.word? r.name) = some ws →
    collectReturnBindingsRef.collect rt rs = .ok (ws.map fun e => .word (e.eval ρ))
  | [], ws, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | r :: rs, ws, hr, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    simp only [wbArgsOk, Bool.and_eq_true] at hr
    have hl : rt.lookupLocal? r.name = some (.word (w.eval ρ)) := lookup_word hfr hw
    simp [collectReturnBindingsRef.collect, hl, deref_word', wbArg_coerce hK hr.1,
      collectRef_wb ρ hK rt S hfr rs ws' hr.2 hws', bind, Except.bind, pure, Except.pure]

theorem coerceRef_wb (ρ : Val) {K : Facts} (hK : K.Hold ρ) (rt : Runtime) :
    ∀ (rs : List BindingDecl) (vs : List WExpr), wbArgsOk K rs vs = true →
    coerceReturnBindingsRef.coerce rt rs (vs.map fun e => .word (e.eval ρ)) =
      .ok (vs.map fun e => .word (e.eval ρ))
  | [], [], _ => rfl
  | r :: rs, v :: vs, hr => by
    simp only [wbArgsOk, Bool.and_eq_true] at hr
    simp [coerceReturnBindingsRef.coerce, deref_word', wbArg_coerce hK hr.1,
      coerceRef_wb ρ hK rt rs vs hr.2, bind, Except.bind, pure, Except.pure]
  | [], _ :: _, h | _ :: _, [], h => by simp [wbArgsOk] at h

theorem collectRef_words (ρ : Val) (rt : Runtime) (S : SymState)
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) : ∀ (rs : List BindingDecl) (ws : List WExpr),
    rs.all wordDecl = true → rs.mapM (fun r => S.word? r.name) = some ws →
    collectReturnBindingsRef.collect rt rs = .ok (ws.map fun e => .word (e.eval ρ))
  | [], ws, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | r :: rs, ws, hr, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hr
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    have hl : rt.lookupLocal? r.name = some (.word (w.eval ρ)) := lookup_word hfr hw
    simp [collectReturnBindingsRef.collect, hl, deref_word', (wordDecl_spec hr.1 _).1,
      collectRef_words ρ rt S hfr rs ws' hr.2 hws', bind, Except.bind, pure, Except.pure]

theorem coerceRef_words (ρ : Val) (rt : Runtime) : ∀ (rs : List BindingDecl) (vs : List WExpr),
    rs.all wordDecl = true → vs.length = rs.length →
    coerceReturnBindingsRef.coerce rt rs (vs.map fun e => .word (e.eval ρ)) =
      .ok (vs.map fun e => .word (e.eval ρ))
  | [], [], _, _ => rfl
  | r :: rs, v :: vs, hr, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hr
    simp [coerceReturnBindingsRef.coerce, deref_word', (wordDecl_spec hr.1 _).1,
      coerceRef_words ρ rt rs vs hr.2 (by simpa using hl), bind, Except.bind, pure, Except.pure]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem callAssign_ok {ρ : Val} {E : EraseEnv} {ctx : Context} {rt rt1 : Runtime} {S S1 : SymState}
    (hrel : StmtRel ρ E ctx rt S) (hrel1 : StmtRel ρ E ctx rt1 S1) {targets : List String}
    {ws : List WExpr} {c : Br} (h : callAssign targets S S1 ws = some c) :
    ∃ r, internalCallAssign { rt1 with locals := rt.locals } targets
        (ws.map fun e => .word (e.eval ρ)) = .done (.ok r) ∧ LeafRel ρ E ctx r (c.eval ρ) := by
  unfold callAssign at h
  split at h
  · rename_i ht
    subst ht
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, { hrel1 with frames := hrel.frames, sender := hrel.sender }⟩
  · rename_i ht
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨sc, hsc, rfl⟩ := h
    obtain ⟨hts, hsc⟩ := SymState.setManyW_spec hsc
    have := (assignMany_words targets ws { rt1 with locals := rt.locals } S.scopes sc hrel.frames hts hsc).2
    have hne : targets.isEmpty = false := by cases targets <;> simp_all
    refine ⟨.normal { rt1 with locals := sc.map (frameOfT ρ S.tags) }, ?_,
      (show StmtRel ρ E ctx { rt1 with locals := sc.map (frameOfT ρ S.tags) }
        { scopes := sc, writes := S1.writes, logs := S1.logs, caller := S.caller, tags := S.tags,
          mem := S1.mem, next := S1.next }
        from { hrel1 with frames := rfl, sender := hrel.sender })⟩
    simp only [internalCallAssign, hne, Bool.false_eq_true, ↓reduceIte, this]
    rfl

theorem finish_call {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {fn : InternalFunction} {targets : List String}
    (hr : fn.returns.all wordDecl = true) :
    ∀ (rc : Result) (l : Leaf) (c : Br), LeafRel ρ E ctx rc l → callLeaf fn targets S l = some c →
      ∃ r, internalCallFinish fn targets rt.locals rc = .done (.ok r) ∧ LeafRel ρ E ctx r (c.eval ρ)
  | .normal rt1, .normal S1, c, h1, h => by
    simp only [LeafRel] at h1
    simp only [callLeaf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ws, hws, h⟩ := h
    simp only [internalCallFinish, collectReturnBindingsRef,
      collectRef_words ρ rt1 S1 h1.frames fn.returns ws hr hws]
    exact callAssign_ok hrel h1 h
  | .returned rt1 vals, .returned S1 vs ts, c, h1, h => by
    simp only [LeafRel] at h1
    obtain ⟨h1, rfl⟩ := h1
    simp only [callLeaf] at h
    split at h
    · simp at h
    rename_i hts
    have hts' : ts = [] := by simpa using hts
    subst hts'
    simp only [retVals_nil]
    split at h
    · rename_i hv
      subst hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨ws, hws, h⟩ := h
      simp only [internalCallFinish, List.map_nil, List.isEmpty_nil, ↓reduceIte, collectReturnBindingsRef,
        collectRef_words ρ rt1 S1 h1.frames fn.returns ws hr hws]
      exact callAssign_ok hrel h1 h
    · rename_i hv
      split at h
      · rename_i hl
        have hne : (vs.map fun e => Value.word (e.eval ρ)).isEmpty = false := by
          cases vs with
          | nil => exact absurd rfl hv
          | cons _ _ => rfl
        simp only [internalCallFinish, hne, Bool.false_eq_true, ↓reduceIte, coerceReturnBindingsRef,
          coerceRef_words ρ rt1 fn.returns vs hr hl]
        exact callAssign_ok hrel h1 h
      · simp at h
  | .reverted rt1 err, .reverted p, c, h1, h => by
    simp only [callLeaf, Option.some.injEq] at h
    subst h
    exact ⟨.reverted rt1 err, rfl, h1⟩
  | .reverted rt1 err, .raised out, c, h1, h => by
    simp only [callLeaf, Option.some.injEq] at h
    subst h
    exact ⟨.reverted rt1 err, rfl, h1⟩
  | .normal _, .returned _ _ _, _, h1, _ | .normal _, .reverted _, _, h1, _
  | .returned _ _, .normal _, _, h1, _ | .returned _ _, .reverted _, _, h1, _
  | .reverted _ _, .normal _, _, h1, _ | .reverted _ _, .returned _ _ _, _, h1, _
  | .normal _, .raised _, _, h1, _ | .returned _ _, .raised _, _, h1, _
  | .broke _, _, _, h1, _ | .continued _, _, _, h1, _ | .selfdestructed _, _, _, h1, _ => by
    first | (cases h1) | (rename_i l; cases l <;> cases h1) | skip

/-- `finish_call` of a callee of word and `bool` returns (`callLeafB`). -/
theorem finish_callB {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {fn : InternalFunction} {targets : List String} :
    ∀ (rc : Result) (l : Leaf) (c : Br), LeafRel ρ E ctx rc l →
      callLeafB E.facts fn targets S l = some c →
      ∃ r, internalCallFinish fn targets rt.locals rc = .done (.ok r) ∧ LeafRel ρ E ctx r (c.eval ρ)
  | .normal rt1, .normal S1, c, h1, h => by
    simp only [LeafRel] at h1
    unfold callLeafB at h
    split at h
    case isFalse => simp at h
    rename_i hok
    simp only [callLeaf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ws, hws, h⟩ := h
    simp only [retWordsOk, hws] at hok
    simp only [internalCallFinish, collectReturnBindingsRef,
      collectRef_wb ρ hrel.facts rt1 S1 h1.frames fn.returns ws hok hws]
    exact callAssign_ok hrel h1 h
  | .returned rt1 vals, .returned S1 vs ts, c, h1, h => by
    simp only [LeafRel] at h1
    obtain ⟨h1, rfl⟩ := h1
    unfold callLeafB at h
    split at h
    case isFalse => simp at h
    rename_i hok
    simp only [callLeaf] at h
    split at h
    · simp at h
    rename_i hts
    have hts' : ts = [] := by simpa using hts
    subst hts'
    simp only [retVals_nil]
    split at h
    · rename_i hv
      subst hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨ws, hws, h⟩ := h
      simp only [retWordsOk, ↓reduceIte, hws] at hok
      simp only [internalCallFinish, List.map_nil, List.isEmpty_nil, ↓reduceIte, collectReturnBindingsRef,
        collectRef_wb ρ hrel.facts rt1 S1 h1.frames fn.returns ws hok hws]
      exact callAssign_ok hrel h1 h
    · rename_i hv
      split at h
      · rename_i hl
        simp only [retWordsOk, hv, ↓reduceIte] at hok
        have hne : (vs.map fun e => Value.word (e.eval ρ)).isEmpty = false := by
          cases vs with
          | nil => exact absurd rfl hv
          | cons _ _ => rfl
        simp only [internalCallFinish, hne, Bool.false_eq_true, ↓reduceIte, coerceReturnBindingsRef,
          coerceRef_wb ρ hrel.facts rt1 fn.returns vs hok]
        exact callAssign_ok hrel h1 h
      · simp at h
  | .reverted rt1 err, .reverted p, c, h1, h => by
    simp only [callLeafB, retWordsOk, ↓reduceIte, callLeaf, Option.some.injEq] at h
    subst h
    exact ⟨.reverted rt1 err, rfl, h1⟩
  | .reverted rt1 err, .raised out, c, h1, h => by
    simp only [callLeafB, retWordsOk, ↓reduceIte, callLeaf, Option.some.injEq] at h
    subst h
    exact ⟨.reverted rt1 err, rfl, h1⟩
  | .normal _, .returned _ _ _, _, h1, _ | .normal _, .reverted _, _, h1, _
  | .returned _ _, .normal _, _, h1, _ | .returned _ _, .reverted _, _, h1, _
  | .reverted _ _, .normal _, _, h1, _ | .reverted _ _, .returned _ _ _, _, h1, _
  | .normal _, .raised _, _, h1, _ | .returned _ _, .raised _, _, h1, _
  | .broke _, _, _, h1, _ | .continued _, _, _, h1, _ | .selfdestructed _, _, _, h1, _ => by
    first | (cases h1) | (rename_i l; cases l <;> cases h1) | skip

theorem capture_ok {ρ : Val} {E : EraseEnv} {ctx : Context} (names : List String) :
    ∀ (rc : Result) (l : Leaf) (c : Br), LeafRel ρ E ctx rc l → captureLeaf names l = some c →
      ∃ r, (match rc with
        | Result.returned runtime' values =>
          if values.isEmpty || names.isEmpty then (pure (Result.normal runtime') : SolI Result)
          else
            match runtime'.assignNamedValues? names values with
            | some updated => pure (Result.normal updated)
            | none => pure (Result.reverted runtime' RevertData.typeMismatch)
        | result => pure result) = .done (.ok r) ∧ LeafRel ρ E ctx r (c.eval ρ)
  | .returned rt1 vals, .returned S1 vs ts, c, h1, h => by
    simp only [LeafRel] at h1
    obtain ⟨h1, rfl⟩ := h1
    simp only [captureLeaf] at h
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h
      subst h
      have : ((retVals ρ ts vs).isEmpty || names.isEmpty) = true := by
        rcases hv with rfl | rfl
        · cases ts <;> simp [retVals]
        · simp
      simp only [this, ↓reduceIte]
      exact ⟨_, rfl, h1⟩
    · rename_i hv
      split at h
      · simp at h
      rename_i hts
      have hts' : ts = [] := by simpa using hts
      subst hts'
      simp only [retVals_nil]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨sc, hsc, rfl⟩ := h
      obtain ⟨hts, hsc⟩ := SymState.setManyW_spec hsc
      have : ((vs.map fun e => Value.word (e.eval ρ)).isEmpty || names.isEmpty) = false := by
        cases vs <;> cases names <;> simp_all
      have ha := (assignMany_words names vs rt1 S1.scopes sc h1.frames hts hsc).1
      simp only [this, Bool.false_eq_true, ↓reduceIte, ha]
      exact ⟨_, rfl, { h1 with frames := rfl }⟩
  | .normal rt1, .normal S1, c, h1, h => by
    simp only [captureLeaf, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, h1⟩
  | .reverted rt1 err, .reverted p, c, h1, h => by
    simp only [captureLeaf, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, h1⟩
  | .reverted rt1 err, .raised out, c, h1, h => by
    simp only [captureLeaf, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, h1⟩
  | .normal _, .returned _ _ _, _, h1, _ | .normal _, .reverted _, _, h1, _
  | .returned _ _, .normal _, _, h1, _ | .returned _ _, .reverted _, _, h1, _
  | .reverted _ _, .normal _, _, h1, _ | .reverted _ _, .returned _ _ _, _, h1, _
  | .normal _, .raised _, _, h1, _ | .returned _ _, .raised _, _, h1, _
  | .broke _, _, _, h1, _ | .continued _, _, _, h1, _ | .selfdestructed _, _, _, h1, _ => by
    first | (cases h1) | (rename_i l; cases l <;> cases h1) | skip

theorem uintCleanup_unchecked (w b : Nat) (hw : w < wordSize) (hb0 : 0 < b) (hb : b ≤ 256) :
    uintCleanup? false b (.word w) = .ok (.word (w % 2 ^ b)) := by
  simp [uintCleanup?, Value.forceAbiLazy, Value.asStorageWord?, norm_lt hw, bind, Except.bind, hb0, hb,
    uintCast_word w b hw hb0 hb]

theorem uintCleanup_256_unchecked (w : Nat) (hw : w < wordSize) :
    uintCleanup? false 256 (.word w) = .ok (.word w) := by
  simp [uintCleanup?, Value.forceAbiLazy, Value.asStorageWord?, norm_lt hw, uintCast?, bind,
    Except.bind, Nat.mod_eq_of_lt hw]

theorem apply_add_wrap (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply false .add (.word a) (.word b) = .ok (.word ((a + b) % wordSize)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, norm_lt ha, norm_lt hb,
    bind, Except.bind, Functor.map, Except.map, checkedAdd, addWord_eq]

theorem apply_sub_wrap (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply false .sub (.word a) (.word b) = .ok (.word ((a + (wordSize - b)) % wordSize)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, norm_lt ha, norm_lt hb,
    bind, Except.bind, Functor.map, Except.map, checkedSub, subWord_eq a b ha hb]


theorem ebs_eq (m : Nat) (hm : 0 < m) : ∀ (fuel acc b e : Nat), e < 2 ^ fuel → acc < m → b < m →
    expBySquaring (fun x y => x * y % m) fuel acc b e = acc * b ^ e % m
  | 0, acc, b, e, he, hacc, _ => by
    have : e = 0 := by simpa using he
    subst this
    simp [expBySquaring, Nat.mod_eq_of_lt hacc]
  | fuel + 1, acc, b, e, he, hacc, hb => by
    unfold expBySquaring
    by_cases h0 : e = 0
    · subst h0; simp [Nat.mod_eq_of_lt hacc]
    rw [if_neg h0]
    simp only
    have he' : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at he; omega
    have hacc' : (if e % 2 = 1 then acc * b % m else acc) < m := by
      split
      · exact Nat.mod_lt _ hm
      · exact hacc
    have hb' : (if e / 2 = 0 then b else b * b % m) < m := by
      split
      · exact hb
      · exact Nat.mod_lt _ hm
    rw [ebs_eq m hm fuel _ _ _ he' hacc' hb']
    have hdm := Nat.div_add_mod e 2
    show _ ≡ _ [MOD m]
    by_cases hz : e / 2 = 0
    · have h1 : e = 1 := by omega
      subst h1
      simp only [show (1 : Nat) % 2 = 1 from rfl, ↓reduceIte, show (1 : Nat) / 2 = 0 from rfl,
        Nat.pow_zero, Nat.mul_one, Nat.pow_one]
      exact Nat.mod_modEq _ _
    rw [if_neg hz]
    have h2 : (b * b % m) ^ (e / 2) ≡ b ^ (2 * (e / 2)) [MOD m] := by
      rw [Nat.pow_mul, Nat.pow_two]
      exact (Nat.mod_modEq _ _).pow _
    by_cases hodd : e % 2 = 1
    · rw [if_pos hodd]
      have h3 := (Nat.mod_modEq (acc * b) m).mul h2
      have heq : acc * b * b ^ (2 * (e / 2)) = acc * b ^ e := by
        conv_rhs => rw [← hdm, hodd]
        rw [Nat.pow_succ]; ring
      rw [heq] at h3
      exact h3
    · rw [if_neg hodd]
      have h3 := (Nat.ModEq.refl acc).mul h2
      have heq : acc * b ^ (2 * (e / 2)) = acc * b ^ e := by
        congr 2; omega
      rw [heq] at h3
      exact h3

theorem natPowMod_eq (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    natPowMod a b wordModulus = a ^ b % wordSize := by
  have hW : wordModulus = wordSize := rfl
  unfold natPowMod
  rw [hW, ebs_eq wordSize (by decide) expFuel _ _ _
    (by unfold expFuel; exact Nat.lt_trans hb (by decide)) (by decide) (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt ha, show 1 % wordSize = 1 from rfl, Nat.one_mul]

theorem apply_exp_wrap (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply false .exp (.word a) (.word b) = .ok (.word (a ^ b % wordSize)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, norm_lt ha, norm_lt hb,
    bind, Except.bind, Functor.map, Except.map, checkedExp, normWord,
    SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [show SolidCore.Solidity.Source.wordModulus = wordModulus from rfl, natPowMod_eq a b ha hb, Nat.mod_mod]

theorem apply_mul_wrap (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply false .mul (.word a) (.word b) = .ok (.word ((a * b) % wordSize)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, norm_lt ha, norm_lt hb,
    bind, Except.bind, Functor.map, Except.map, checkedMul, mulWord_eq]

theorem apply_eq_wrap (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply false .eq (.word a) (.word b) = .ok (.word (if a = b then 1 else 0)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, bind, Except.bind, Functor.map, Except.map, boolWord, wordEq,
    norm_lt ha, norm_lt hb]

theorem apply_ge_unchecked (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply false .ge (.word a) (.word b) = .ok (.word (if a < b then 0 else 1)) := by
  by_cases h : a < b <;>
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, bind, Except.bind, Functor.map,
    Except.map, ltWord_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, boolWord, wordTruthy, h,
    SolidCore.Solidity.Shared.norm, modulus_eq]

theorem apply_le_unchecked (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply false .le (.word a) (.word b) = .ok (.word (if b < a then 0 else 1)) := by
  by_cases h : b < a <;>
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, bind, Except.bind, Functor.map,
    Except.map, gtWord_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, boolWord, wordTruthy, h,
    SolidCore.Solidity.Shared.norm, modulus_eq]

theorem apply_ne_unchecked (a b : Nat) (ha : a < wordSize) (hb : b < wordSize) :
    BinaryOp.apply false .ne (.word a) (.word b) = .ok (.word (if a = b then 0 else 1)) := by
  by_cases h : a = b <;>
  simp [BinaryOp.apply, Value.forceAbiLazy, bind, Except.bind, Functor.map, Except.map, boolWord, wordEq,
    norm_lt ha, norm_lt hb, h]

theorem eval_wrapRead (ρ : Val) (ctx : Context) (rt : Runtime) (S : SymState)
    (hchk : ctx.checked = false)
    (hloc : ∀ x e, S.word? x = some e → rt.lookupLocal? x = some (.word (e.eval ρ))) :
    ∀ (e : Expr) (w : WExpr) (fuel : Nat), wrapRead S e = some w → Expr.orderFuel e < fuel →
      Expr.evalFuel fuel ctx rt e = .done (.ok (.word (w.eval ρ), rt)) := by
  intro e w fuel h hf
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  cases e
  case var x =>
    simp only [wrapRead] at h
    have hl := hloc x w h
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hl, Runtime.derefMemoryValue]
    rfl
  case castOp k b e =>
    cases k
    case uintCleanup =>
      by_cases hb : b = 256
      · subst hb
        simp only [wrapRead] at h
        have ih := eval_wrapRead ρ ctx rt S hchk hloc e w n h (by simp [Expr.orderFuel] at hf; omega)
        simp only [Expr.evalFuel, ih, hchk]
        simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
          MonadLift.monadLift, uintCleanup_256_unchecked _ (w.eval_lt ρ), SolI.ofExcept]
        rfl
      · by_cases hb2 : 0 < b ∧ b < 256
        · simp only [wrapRead, hb, hb2, and_self, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨w0, h0, rfl⟩ := h
          have ih := eval_wrapRead ρ ctx rt S hchk hloc e w0 n h0 (by simp [Expr.orderFuel] at hf; omega)
          simp only [Expr.evalFuel, ih, hchk]
          simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
            MonadLift.monadLift, uintCleanup_unchecked _ _ (w0.eval_lt ρ) hb2.1 (by omega), SolI.ofExcept,
            eval_and_pow ρ w0 (show b ≤ 256 by omega)]
          rfl
        · simp [wrapRead, hb, hb2] at h
    case uintCast =>
      by_cases hb : b = 256
      · subst hb
        simp only [wrapRead, ↓reduceIte] at h
        have ih := eval_wrapRead ρ ctx rt S hchk hloc e w n h (by simp [Expr.orderFuel] at hf; omega)
        simp only [Expr.evalFuel, ih]
        simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
          MonadLift.monadLift, uintCast_word _ _ (w.eval_lt ρ) (by decide) (Nat.le_refl _),
          Nat.mod_eq_of_lt (w.eval_lt ρ), SolI.ofExcept]
        rfl
      · simp [wrapRead, hb] at h
    all_goals simp [wrapRead] at h
  case binary op l r =>
    have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
    have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
    have hword : ∀ m, Expr.orderFuel (.word m) < n →
        Expr.evalFuel n ctx rt (.word m) = .done (.ok (.word (m % wordSize), rt)) := by
      intro m hm
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp [Expr.evalFuel, normWord, SolidCore.Solidity.Shared.norm, modulus_eq]
      rfl
    have generic : ∀ o, wrapOf op = some o → ∀ vl vr, wrapRead S l = some vl →
        wrapRead S r = some vr → Expr.evalFuel (n + 1) ctx rt (.binary op l r) =
          .done (.ok (.word ((WExpr.bin o vl vr).eval ρ), rt)) := by
      intro o ho vl vr hl hr
      have ihl := eval_wrapRead ρ ctx rt S hchk hloc l vl n hl hfl
      have ihr := eval_wrapRead ρ ctx rt S hchk hloc r vr n hr hfr
      have hal := vl.eval_lt ρ
      have har := vr.eval_lt ρ
      cases op <;> simp only [wrapOf, reduceCtorEq, Option.some.injEq] at ho <;> subst ho
      all_goals
        simp only [Expr.evalFuel, ihr, ihl, hchk]
        simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
          EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift, ihl, ihr,
          apply_add_wrap _ _ hal har, apply_sub_wrap _ _ hal har, apply_eq_wrap _ _ hal har, SolI.ofExcept]
        simp [WExpr.eval, BinOp.eval, Nat.mod_mod]
        try (split <;> rfl)
    have viaGeneric : (do
        let o ← wrapOf op
        let vl ← wrapRead S l
        let vr ← wrapRead S r
        some (WExpr.bin o vl vr)) = some w →
        Expr.evalFuel (n + 1) ctx rt (.binary op l r) = .done (.ok (.word (w.eval ρ), rt)) := by
      intro hg
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hg
      obtain ⟨o, ho, vl, hl, vr, hr, rfl⟩ := hg
      exact generic o ho vl vr hl hr
    cases op
    case mul =>
      cases l
      case word m =>
        by_cases hm : m = 2
        · subst hm
          simp only [wrapRead, Option.map_eq_some_iff] at h
          obtain ⟨v, hv, rfl⟩ := h
          have ihr := eval_wrapRead ρ ctx rt S hchk hloc r v n hv hfr
          have hv' := v.eval_lt ρ
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [Expr.orderFuel] at hfl; omega⟩
          rw [Expr.evalFuel]
          simp only [ihr, hchk]
          try simp only [Expr.evalFuel]
          simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
            SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure, normWord,
            show SolidCore.Solidity.Shared.norm 2 = 2 from rfl, apply_mul_wrap 2 _ (by decide) hv']
          simp only [WExpr.eval, BinOp.eval, Nat.mod_mod, show (2 : Nat) % wordSize = 2 from rfl]
          all_goals first
            | (rw [show 2 * v.eval ρ = v.eval ρ + v.eval ρ by omega]; try rfl)
            | (intro hc; cases hc)
        · exact viaGeneric (by simpa [wrapRead, hm] using h)
      all_goals exact viaGeneric (by simpa [wrapRead] using h)
    case exp =>
      cases l
      case word m =>
        simp only [wrapRead, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨j, hj, v, hv, rfl⟩ := h
        simp only [powTwoOf?] at hj
        split at hj
        · rename_i hc
          simp only [Option.some.injEq] at hj
          subst hj
          have ihr := eval_wrapRead ρ ctx rt S hchk hloc r v n hv hfr
          have hv' := v.eval_lt ρ
          have hm' : m % wordSize < wordSize := Nat.mod_lt _ (by decide)
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [Expr.orderFuel] at hfl; omega⟩
          have hnm : SolidCore.Solidity.Shared.norm m = m % wordSize := rfl
          rw [Expr.evalFuel]
          simp only [ihr, hchk]
          try simp only [Expr.evalFuel]
          simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
            SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure, normWord, hnm,
            apply_exp_wrap _ _ hm' hv']
          all_goals first
            | (rw [eval_powTwoW ρ ⟨hc.1, hc.2.1⟩ v, hc.2.2]; try rfl)
            | (intro hc; cases hc)
        · simp at hj
      all_goals exact viaGeneric (by simpa [wrapRead] using h)
    all_goals exact viaGeneric (by simpa [wrapRead] using h)
  all_goals simp [wrapRead] at h

/-- A `require` whose condition gives the word `v` goes on when `v` is not zero, and reverts with
its reason otherwise. -/
theorem eval_require {ρ : Val} {E : EraseEnv} {ctx ctx' : Context} {rt rt' : Runtime}
    {S : SymState} (hrel : StmtRel ρ E ctx rt' S) {n : Nat} {tbl : FunctionTable} {c : Expr}
    {rs : Option String} {v : WExpr}
    (hc : (Expr.eval ctx' rt c).caught = .done (.ok (.ok (.word (v.eval ρ), rt')))) :
    ∃ r, Stmt.eval (n + 1) tbl ctx' rt (.requireStmt c rs) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((Br.ite v (.leaf (.normal S)) (.leaf (.reverted (failOf rs)))).eval ρ) := by
  rw [Stmt.eval]
  simp only [hc, bind_done_ok, Value.expectWord, norm_lt (v.eval_lt ρ), Br.eval, wordTruthy]
  by_cases hv : v.eval ρ = 0
  · refine ⟨.reverted rt' (failOf rs).data, ?_, by simp only [hv, ↓reduceIte, LeafRel]⟩
    cases rs <;> simp [hv] <;> rfl
  · refine ⟨.normal rt', ?_, by simp only [hv, ↓reduceIte, LeafRel]; exact hrel⟩
    simp [hv, SolidCore.Solidity.Shared.norm, modulus_eq, Nat.mod_eq_of_lt (v.eval_lt ρ)]
    rfl

theorem eval_uncheckedCond (ρ : Val) (ctx : Context) (rt : Runtime) (S : SymState)
    (hchk : ctx.checked = false) (hframes : rt.locals = S.scopes.map (frameOfT ρ S.tags))
    (hloc : ∀ x e, S.word? x = some e → rt.lookupLocal? x = some (.word (e.eval ρ)))
    {c : Expr} {z : String} {w v : WExpr} {L : Scopes}
    (h : uncheckedCond S c = some (z, w, v)) (hL' : S.setW z w = some L) :
    ∀ fuel, Expr.orderFuel c < fuel →
      Expr.evalFuel fuel ctx rt c = .done (.ok (.word (v.eval ρ), { rt with locals := L.map (frameOfT ρ S.tags) })) := by
  obtain ⟨hz, hL⟩ := SymState.setW_spec hL'
  intro fuel hf
  unfold uncheckedCond at h
  split at h
  case h_2 => simp at h
  rename_i cmp z' rhs c2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨vc, hc, w', hw, v', ho, rfl, rfl, rfl⟩ := h
  obtain ⟨old, hold⟩ := Scopes.get?_of_set hL
  have hx := hloc z' old (by simp [SymState.word?, hz, hold])
  have hbase : rt.lookupStorageBase? z' = none := by simp [Runtime.lookupStorageBase?, hx]
  have hassign : rt.assignLocal? z' (.word (w'.eval ρ)) =
      some { rt with locals := L.map (frameOfT ρ S.tags) } :=
    assignLocal_word hframes hz hL
  simp only [Expr.orderFuel] at hf
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hvc := eval_wrapRead ρ ctx rt S hchk hloc c2 vc (j + 1 + 1 + 1) hc (by omega)
  have hvw := eval_wrapRead ρ ctx rt S hchk hloc rhs w' (j + 1) hw (by omega)
  have hres : Expr.resolveLValueFuel (j + 1) ctx rt (.var z') = .done (.ok (.local z', rt)) := by
    simp [Expr.resolveLValueFuel, hbase, hx]
    rfl
  have hwv := w'.eval_lt ρ
  have hcv := vc.eval_lt ρ
  have hA : Expr.evalFuel (j + 1 + 1) ctx rt (.assignment none none (.var z') rhs) =
      .done (.ok (.word (w'.eval ρ), { rt with locals := L.map (frameOfT ρ S.tags) })) := by
    rw [Expr.evalFuel]
    simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
      EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift, hvw, hres,
      ResolvedLValue.write, hassign, SolI.ofExcept]
  have hC : Expr.evalFuel (j + 1 + 1 + 1) ctx rt
      (.castOp .uintCleanup 256 (.assignment none none (.var z') rhs)) =
      .done (.ok (.word (w'.eval ρ), { rt with locals := L.map (frameOfT ρ S.tags) })) := by
    rw [Expr.evalFuel]
    simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
      EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift, hA, hchk,
      uintCleanup_256_unchecked _ hwv, SolI.ofExcept]
  cases cmp <;> simp [cmpOf] at ho
  all_goals
    subst ho
    rw [Expr.evalFuel] <;> try (intro h; cases h)
    simp only [pure, EvmCompiler.Simulation.Interaction.pure, bind,
      EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift, hvc, hC, hchk,
      SolI.ofExcept, apply_ge_unchecked _ _ hwv hcv, apply_le_unchecked _ _ hwv hcv,
      apply_ne_unchecked _ _ hwv hcv]
    simp only [WExpr.eval, BinOp.eval, UnOp.eval]
    split <;> simp_all

theorem eval_unchecked (ρ : Val) (E : EraseEnv) (ctx : Context) (k : Nat) (body : Stmt)
    (S : SymState) (b : Br) (h : eraseUnchecked S body = some b) (rt : Runtime)
    (hrel : StmtRel ρ E ctx rt S) :
    ∃ r, Stmt.eval (k + 2) E.tbl { ctx with checked := false } rt body = .done (.ok r) ∧
      LeafRel ρ E ctx r (b.eval ρ) := by
  unfold eraseUnchecked at h
  split at h
  case h_4 => simp at h
  case h_2 =>
    rename_i c
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, hv, rfl⟩ := h
    have hrel' := hrel.pushScope
    have hloc : ∀ x e, S.push.word? x = some e → rt.pushScope.lookupLocal? x = some (.word (e.eval ρ)) :=
      fun x e he => hrel'.expr.locals x e he
    have hc : Expr.eval { ctx with checked := false } rt.pushScope c =
        .done (.ok (.word (v.eval ρ), rt.pushScope)) := by
      unfold Expr.eval
      exact eval_wrapRead ρ _ rt.pushScope S.push rfl hloc c v _ hv (Nat.lt_succ_self _)
    by_cases hv0 : v.eval ρ = 0
    · refine ⟨.reverted rt.pushScope.popScope RevertData.assertFailure, ?_, ?_⟩
      · rw [Stmt.eval]
        simp only [Stmt.evalList]
        rw [Stmt.eval]
        simp only [hc, caught_done_ok, bind_done_ok, Value.expectWord, norm_lt (v.eval_lt ρ),
          wordTruthy, hv0]
        rfl
      · rw [Br.eval_mapS]
        simp only [Br.eval, hv0, ↓reduceIte, Leaf.mapS, LeafRel]
        rfl
    · refine ⟨.normal rt.pushScope.popScope, ?_, ?_⟩
      · rw [Stmt.eval]
        simp only [Stmt.evalList]
        rw [Stmt.eval]
        simp only [hc, caught_done_ok, bind_done_ok, Value.expectWord, norm_lt (v.eval_lt ρ),
          wordTruthy, hv0]
        simp [hv0]
        rfl
      · rw [Br.eval_mapS]
        simp only [Br.eval, hv0, ↓reduceIte, Leaf.mapS, LeafRel]
        exact hrel'.popScope
  case h_3 =>
    rename_i e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, hv, rfl⟩ := h
    have hrel' := hrel.pushScope
    have hloc : ∀ x e, S.push.word? x = some e → rt.pushScope.lookupLocal? x = some (.word (e.eval ρ)) :=
      fun x e he => hrel'.expr.locals x e he
    have hstep : Expr.evalReturnValue { ctx with checked := false } rt.pushScope e =
        .done (.ok (.word (v.eval ρ), rt.pushScope)) := by
      unfold Expr.evalReturnValue
      split
      · rename_i x
        have hw : S.push.word? x = some v := by simpa [wrapRead] using hv
        have hl := hloc x v hw
        have hmem : rt.pushScope.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hl]
        simp only [hmem]
        exact eval_wrapRead ρ _ rt.pushScope S.push rfl hloc _ v _ hv (Nat.lt_succ_self _)
      · exact eval_wrapRead ρ _ rt.pushScope S.push rfl hloc _ v _ hv (Nat.lt_succ_self _)
    have hlist : Expr.evalReturnList { ctx with checked := false } rt.pushScope [e] =
        .done (.ok ([.word (v.eval ρ)], rt.pushScope)) := by
      unfold Expr.evalReturnList
      simp only [Expr.listEvalFuel, Expr.evalReturnListFuel, hstep, bind_done_ok']
      rfl
    refine ⟨.returned rt.pushScope.popScope [.word (v.eval ρ)], ?_, ?_⟩
    · rw [Stmt.eval]
      simp only [Stmt.evalList]
      rw [Stmt.eval]
      simp only [hlist]
      rfl
    · simp only [Br.mapS, Br.eval, Leaf.mapS, LeafRel, retVals_nil, List.map_cons, List.map_nil]
      exact ⟨hrel'.popScope, trivial⟩
  rename_i c rs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨z, w, v⟩, hc, L, hL, rfl⟩ := h
  have hrel' := hrel.pushScope
  have hcond : Expr.eval { ctx with checked := false } rt.pushScope c =
      .done (.ok (.word (v.eval ρ), { rt.pushScope with locals := L.map (frameOfT ρ S.tags) })) :=
    eval_uncheckedCond ρ _ rt.pushScope S.push rfl hrel'.frames
      (fun x e he => hrel'.expr.locals x e he) hc hL _ (Nat.lt_succ_self _)
  obtain ⟨r, hr, hl⟩ := eval_require (n := k) (tbl := E.tbl) (rs := rs)
    (show StmtRel ρ E ctx { rt.pushScope with locals := L.map (frameOfT ρ S.tags) } { S.push with scopes := L }
      from { hrel' with frames := rfl }) (by rw [hcond]; rfl)
  refine ⟨r.mapRuntime Runtime.popScope, ?_, ?_⟩
  · rw [Stmt.eval]
    simp only [Stmt.evalList]
    rw [hr, bind_done_ok]
    cases r <;> rfl
  · rw [Br.eval_mapS]
    exact hl.popScope

/-- An assignment is never an expression of the fragment: `eraseStmt` erases the assignments it
knows by their own cases, and its expression statement of an assignment erases to nothing. -/
@[simp] theorem eraseExpr_assignment (fields : List StorageField) (S : SymState) (op? : Option BinaryOp)
    (cleanup? : Option ValueCleanup) (target rhs : Expr) :
    eraseExpr fields S (.assignment op? cleanup? target rhs) = none := by
  simp [eraseExpr]

/-- An expression statement of the fragment (`y;`, an expression whose value is dropped): SolidCore
evaluates the expression and goes on with the runtime it leaves, which the expression's erasure
keeps, or reverts with `Panic(0x11)` when one of its overflow conditions holds. -/
theorem eval_exprStmt (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (n : Nat) (hrel : StmtRel ρ E ctx rt S) {e : Expr} {gs : List WExpr} {v : WExpr}
    (he : eraseExpr E.fields S e = some (gs, v)) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.exprStmt e) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((guards gs (.leaf (.normal S))).eval ρ) := by
  have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
  rw [Stmt.eval]
  simp only [heval, caught_exprResult, guards_eval]
  guard_cases hg : gs.any (fun g => g.eval ρ != 0)
  exact ⟨.normal rt, rfl, hrel⟩

/-- An increment or decrement is never an expression of the fragment: `eraseStmt` erases the
statements of one it knows by their own cases. -/
@[simp] theorem eraseExpr_incDec (fields : List StorageField) (S : SymState) (op : BinaryOp)
    (ret : Bool) (cleanup? : Option ValueCleanup) (target : Expr) :
    eraseExpr fields S (.incDec op ret cleanup? target) = none := by
  simp [eraseExpr]

/-- An increment or decrement statement `target++` (or `--target`, its value dropped) with a
`uint b` cleanup, whose target resolves to `lv` after the overflow conditions `gi` and holds the
word `cur`: the target's overflow conditions, the operation's with the word 1 and the cleanup's
range check, then the write of the new word, which `wr` and `S'` relate. SolidCore reads the
target, adds or subtracts its type's one and writes the cleaned word, as `target op= 1` does. -/
theorem eval_incDec (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat) {op : BinaryOp} {ret : Bool} {b : Nat} {target : Expr}
    {gi cg : List WExpr} {cur : WExpr} {o : BinOp} {lv : ResolvedLValue}
    {wr : WExpr → Runtime} {S' : WExpr → SymState}
    (hres : ∀ F, target.orderFuel < F → Expr.resolveLValueFuel F ctx rt target =
      if gi.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gi))))
      else .done (.ok (lv, rt)))
    (ho : binOf op = some o) (hcg : cleanupGuard b (.bin o cur (.lit 1)) = some cg)
    (hrd : lv.read ctx rt = .ok (.word (cur.eval ρ)))
    (hwr : ∀ w : WExpr, lv.write ctx rt (.word (w.eval ρ)) = .ok (wr w))
    (hrelw : ∀ w, StmtRel ρ E ctx (wr w) (S' w)) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt
        (.exprStmt (.incDec op ret (some (.uint b)) target)) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((guards (gi ++ (overflow o cur (.lit 1)).toList ++ cg)
        (.leaf (.normal (S' (.bin o cur (.lit 1)))))).eval ρ) := by
  obtain ⟨hb0, hb, hcgv⟩ := cleanupGuard_spec ρ hcg
  have hcl : ValueCleanup.apply true (.uint b) (.word ((WExpr.bin o cur (.lit 1)).eval ρ)) =
      if (WExpr.bin o cur (.lit 1)).eval ρ < 2 ^ b then .ok (.word ((WExpr.bin o cur (.lit 1)).eval ρ))
      else .error (.panic 0x11) := uintCleanup_lt _ _ (WExpr.eval_lt ρ _) hb0 hb
  have hone : Value.word 1 = Value.word ((WExpr.lit 1).eval ρ) := by
    simp [WExpr.eval, wordSize]
  have happ := apply_erased ρ ho cur (.lit 1)
  rw [← hone] at happ
  rw [Stmt.eval]
  simp only [Expr.eval, Expr.orderFuel]
  rw [Expr.evalFuel, hres _ (by omega), guards_eval]
  simp only [any_append]
  guard_cases hgi : gi.any (fun g => g.eval ρ != 0)
  rw [bind_done_ok]
  simp only [ResolvedLValue.applyIncDecCleanup, hrel.checked, liftM, monadLift,
    MonadLift.monadLift, SolI.ofExcept, bind, Except.bind]
  rw [hrd]
  dsimp only [Value.oneLike?]
  rw [happ, hcgv]
  guard_cases ho' : (overflow o cur (.lit 1)).toList.any (fun g => g.eval ρ != 0)
  rw [hcl]
  by_cases hc : (WExpr.bin o cur (.lit 1)).eval ρ < 2 ^ b
  · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwr]
    cases ret <;> exact ⟨_, rfl, hrelw _⟩
  · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl, by simp only [failCode_cleanup ρ hcg]; rfl⟩

/-- Core simulation of a checked `++`/`--` expression (prefix or postfix, optional `uint b`
cleanup) on a resolved LValue: matches `eraseIncDec` on locals, storage scalars, and mapping
entries. -/
theorem eval_incDecCore (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) {op : BinaryOp} {ret : Bool} {cleanup? : Option ValueCleanup}
    {target : Expr} {gi cg : List WExpr} {cur : WExpr} {o : BinOp} {lv : ResolvedLValue}
    {wr : WExpr → Runtime} {S' : WExpr → SymState}
    (hres : ∀ F, target.orderFuel < F → Expr.resolveLValueFuel F ctx rt target =
      if gi.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gi))))
      else .done (.ok (lv, rt)))
    (ho : binOf op = some o)
    (hcg : incDecCleanup cleanup? (.bin o cur (.lit 1)) = some cg)
    (hrd : lv.read ctx rt = .ok (.word (cur.eval ρ)))
    (hwr : ∀ w : WExpr, lv.write ctx rt (.word (w.eval ρ)) = .ok (wr w))
    (hrelw : ∀ w, StmtRel ρ E ctx (wr w) (S' w)) :
    let gs := gi ++ (overflow o cur (.lit 1)).toList ++ cg
    let v := if ret then cur else .bin o cur (.lit 1)
    if gs.any (fun g => g.eval ρ != 0) then
      Expr.eval ctx rt (.incDec op ret cleanup? target) =
        .done (.error (.revert (.panic (failCode ρ gs))))
    else
      Expr.eval ctx rt (.incDec op ret cleanup? target) =
        .done (.ok (.word (v.eval ρ), wr (.bin o cur (.lit 1)))) ∧
        StmtRel ρ E ctx (wr (.bin o cur (.lit 1))) (S' (.bin o cur (.lit 1))) := by
  have hone : Value.word 1 = Value.word ((WExpr.lit 1).eval ρ) := by
    simp [WExpr.eval, wordSize]
  have happ := apply_erased ρ ho cur (.lit 1)
  rw [← hone] at happ
  cases cleanup? with
  | none =>
    simp only [incDecCleanup, Option.some.injEq] at hcg
    subst hcg
    dsimp only
    simp only [Expr.eval, Expr.orderFuel, List.append_nil]
    rw [Expr.evalFuel, hres _ (by omega)]
    simp only [any_append]
    by_cases hgi : gi.any (fun g => g.eval ρ != 0) = true
    · simp [hgi, failCode_append, bind, EvmCompiler.Simulation.Interaction.bind]
    · simp only [hgi, Bool.false_eq_true, ↓reduceIte, Bool.false_or,
        bind, EvmCompiler.Simulation.Interaction.bind,
        ResolvedLValue.applyIncDec, hrel.checked, liftM, monadLift, MonadLift.monadLift,
        SolI.ofExcept, Except.bind, hrd]
      dsimp only [Value.oneLike?]
      rw [happ]
      by_cases ho' : (overflow o cur (.lit 1)).toList.any (fun g => g.eval ρ != 0) = true
      · simp [ho', hgi, failCode_append]
      · simp only [ho', Bool.false_eq_true, ↓reduceIte, hwr]
        refine ⟨?_, hrelw _⟩
        cases ret <;> rfl
  | some c =>
    cases c with
    | uint b =>
      simp only [incDecCleanup] at hcg
      obtain ⟨hb0, hb, hcgv⟩ := cleanupGuard_spec ρ hcg
      have hcl : ValueCleanup.apply true (.uint b) (.word ((WExpr.bin o cur (.lit 1)).eval ρ)) =
          if (WExpr.bin o cur (.lit 1)).eval ρ < 2 ^ b then .ok (.word ((WExpr.bin o cur (.lit 1)).eval ρ))
          else .error (.panic 0x11) := uintCleanup_lt _ _ (WExpr.eval_lt ρ _) hb0 hb
      dsimp only
      simp only [Expr.eval, Expr.orderFuel]
      rw [Expr.evalFuel, hres _ (by omega)]
      simp only [any_append]
      by_cases hgi : gi.any (fun g => g.eval ρ != 0) = true
      · simp [hgi, failCode_append, bind, EvmCompiler.Simulation.Interaction.bind]
      · simp only [hgi, Bool.false_eq_true, ↓reduceIte, Bool.false_or,
          bind, EvmCompiler.Simulation.Interaction.bind,
          ResolvedLValue.applyIncDecCleanup, hrel.checked, liftM, monadLift, MonadLift.monadLift,
          SolI.ofExcept, Except.bind, hrd]
        dsimp only [Value.oneLike?]
        rw [happ, hcgv]
        by_cases ho' : (overflow o cur (.lit 1)).toList.any (fun g => g.eval ρ != 0) = true
        · simp [ho', hgi, failCode_append]
        · simp only [ho', Bool.false_eq_true, ↓reduceIte, Bool.false_or, hcl]
          by_cases hc : (WExpr.bin o cur (.lit 1)).eval ρ < 2 ^ b
          · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwr]
            refine ⟨?_, hrelw _⟩
            cases ret <;> rfl
          · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
            simp [failCode_append, hgi, ho', failCode_cleanup ρ hcg]
    | none | int _ | fixedBytes _ => simp [incDecCleanup] at hcg

private theorem locals_set_of_get? : ∀ {L : Locals} {x : String} {v : WExpr},
    Locals.get? L x = some v → ∀ w, ∃ L', Locals.set L x w = some L'
  | [], _, _, h, _ => by simp [Locals.get?] at h
  | (y, e) :: rest, x, v, h, w => by
    simp only [Locals.get?] at h
    by_cases hy : y = x
    · exact ⟨(y, w) :: rest, by simp [Locals.set, hy]⟩
    · simp only [hy, ↓reduceIte] at h
      obtain ⟨L', hL'⟩ := locals_set_of_get? h w
      exact ⟨(y, e) :: L', by simp [Locals.set, hy, hL']⟩

private theorem scopes_set_of_get? : ∀ {sc : Scopes} {x : String} {v : WExpr},
    Scopes.get? sc x = some v → ∀ w, ∃ sc', Scopes.set sc x w = some sc'
  | [], _, _, h, _ => by simp [Scopes.get?] at h
  | L :: rest, x, v, h, w => by
    simp only [Scopes.get?] at h
    cases hg : Locals.get? L x with
    | some e =>
      obtain ⟨L', hL'⟩ := locals_set_of_get? hg w
      exact ⟨L' :: rest, by simp [Scopes.set, hL']⟩
    | none =>
      simp only [hg] at h
      obtain ⟨sc', hsc'⟩ := scopes_set_of_get? h w
      have hnone : Locals.set L x w = none := by
        cases hs : Locals.set L x w with
        | none => rfl
        | some L' =>
          have hget : ∃ e, Locals.get? L x = some e := by
            clear h hsc' hg
            induction L generalizing L' with
            | nil => simp [Locals.set] at hs
            | cons p rs ih =>
              obtain ⟨y, e⟩ := p
              simp only [Locals.set] at hs
              by_cases hy : y = x
              · exact ⟨e, by simp [Locals.get?, hy]⟩
              · simp only [hy, ↓reduceIte, Option.map_eq_some_iff] at hs
                obtain ⟨rs', hrs', _⟩ := hs
                obtain ⟨e0, he0⟩ := ih rs' hrs'
                exact ⟨e0, by simp [Locals.get?, hy, he0]⟩
          obtain ⟨e, he⟩ := hget
          rw [hg] at he; cases he
      exact ⟨L :: sc', by simp [Scopes.set, hnone, hsc']⟩

private theorem locals_get?_of_set_any : ∀ {L L' : Locals} {y x : String} {w v : WExpr},
    Locals.set L y w = some L' → Locals.get? L' x = some v → ∃ v0, Locals.get? L x = some v0
  | [], _, _, _, _, _, hs, _ => by simp [Locals.set] at hs
  | (z, e) :: rest, L', y, x, w, v, hs, hg => by
    simp only [Locals.set] at hs
    by_cases hzy : z = y
    · subst hzy
      simp only [↓reduceIte, Option.some.injEq] at hs
      subst hs
      by_cases hzx : z = x
      · exact ⟨e, by simp [Locals.get?, hzx]⟩
      · simp only [Locals.get?, hzx, ↓reduceIte] at hg ⊢; exact ⟨v, hg⟩
    · simp only [hzy, ↓reduceIte, Option.map_eq_some_iff] at hs
      obtain ⟨r', hr', rfl⟩ := hs
      simp only [Locals.get?] at hg ⊢
      by_cases hzx : z = x
      · exact ⟨e, by simp [hzx]⟩
      · simp only [hzx, ↓reduceIte] at hg ⊢
        exact locals_get?_of_set_any hr' hg

private theorem scopes_get?_of_set_any : ∀ {sc sc' : Scopes} {y x : String} {w v : WExpr},
    Scopes.set sc y w = some sc' → Scopes.get? sc' x = some v → ∃ v0, Scopes.get? sc x = some v0
  | [], _, _, _, _, _, hs, _ => by simp [Scopes.set] at hs
  | L :: rest, sc', y, x, w, v, hs, hg => by
    simp only [Scopes.set] at hs
    cases hLs : Locals.set L y w with
    | some L' =>
      simp only [hLs, Option.some.injEq] at hs
      subst hs
      simp only [Scopes.get?] at hg ⊢
      cases hLg : Locals.get? L' x with
      | some e =>
        obtain ⟨v0, hv0⟩ := locals_get?_of_set_any hLs hLg
        exact ⟨v0, by simp [hv0]⟩
      | none =>
        simp only [hLg] at hg
        cases hL0 : Locals.get? L x with
        | some e0 => exact ⟨e0, rfl⟩
        | none => exact ⟨v, hg⟩
    | none =>
      simp only [hLs, Option.map_eq_some_iff] at hs
      obtain ⟨r', hr', rfl⟩ := hs
      simp only [Scopes.get?] at hg ⊢
      cases hL0 : Locals.get? L x with
      | some e0 => exact ⟨e0, rfl⟩
      | none =>
        simp only [hL0] at hg
        exact scopes_get?_of_set_any hr' hg

theorem eraseIncDec_tags {E : EraseEnv} {S S1 : SymState} {op : BinaryOp} {ret : Bool}
    {cleanup? : Option ValueCleanup} {target : Expr} {gs : List WExpr} {v : WExpr}
    (h : eraseIncDec E S op ret cleanup? target = some (gs, v, S1)) : S1.tags = S.tags := by
  unfold eraseIncDec at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; rfl
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; rfl
  · simp at h

theorem eraseIncDec_hasLocal {E : EraseEnv} {S S1 : SymState} {op : BinaryOp} {ret : Bool}
    {cleanup? : Option ValueCleanup} {target : Expr} {gs : List WExpr} {v : WExpr} {x : String}
    {old : WExpr} (h : eraseIncDec E S op ret cleanup? target = some (gs, v, S1))
    (hold : Scopes.get? S1.scopes x = some old) : ∃ old0, Scopes.get? S.scopes x = some old0 := by
  unfold eraseIncDec at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, L0, hL0, _, _, rfl⟩ := h
    obtain ⟨_, hL0'⟩ := SymState.setW_spec hL0
    exact scopes_get?_of_set_any hL0' hold
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ⟨old, hold⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact ⟨old, hold⟩
  · simp at h

/-- Soundness of `eraseIncDec` for all supported targets (word locals, uint storage fields,
uint256 mapping entries) and cleanups (`none` or `some (.uint b)`). -/
theorem eval_incDecExpr (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) {op : BinaryOp} {ret : Bool} {cleanup? : Option ValueCleanup}
    {target : Expr} {gs : List WExpr} {v : WExpr} {S' : SymState}
    (h : eraseIncDec E S op ret cleanup? target = some (gs, v, S')) :
    if gs.any (fun g => g.eval ρ != 0) then
      Expr.eval ctx rt (.incDec op ret cleanup? target) =
        .done (.error (.revert (.panic (failCode ρ gs))))
    else
      ∃ rt', Expr.eval ctx rt (.incDec op ret cleanup? target) =
        .done (.ok (.word (v.eval ρ), rt')) ∧ StmtRel ρ E ctx rt' S' := by
  unfold eraseIncDec at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨o, ho, h⟩ := h
  split at h
  · rename_i x
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨cur, hcur, cg, hcg, L, hL', rfl, rfl, rfl⟩ := h
    obtain ⟨hxw, hL⟩ := SymState.setW_spec hL'
    have hold : Scopes.get? S.scopes x = some cur := by
      simpa [SymState.word?, hxw] using hcur
    have hx : rt.lookupLocal? x = some (.word (cur.eval ρ)) := hrel.expr.locals x cur hcur
    have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
    have hcore := eval_incDecCore ρ E ctx rt S hrel (op := op) (ret := ret) (cleanup? := cleanup?)
      (target := .var x) (gi := []) (cur := cur) (lv := .local x)
      (wr := fun w => { rt with locals := (match Scopes.set S.scopes x w with | some L' => L' | none => S.scopes).map (frameOfT ρ S.tags) })
      (S' := fun w => { S with scopes := match Scopes.set S.scopes x w with | some L' => L' | none => S.scopes })
      (fun F hF => by
        obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp [Expr.resolveLValueFuel, hbase, hx] <;> rfl)
      ho hcg
      (by simp [ResolvedLValue.read, ResolvedLValue.readRaw, hx, Runtime.derefMemoryValue, bind, Except.bind])
      (fun w => by
        obtain ⟨L1, hL1⟩ := scopes_set_of_get? hold w
        simp [hL1, ResolvedLValue.write, assignLocal_word hrel.frames hxw hL1])
      (fun w => { hrel with frames := rfl })
    dsimp only at hcore
    simp only [List.nil_append, hL] at hcore
    by_cases hg : (((overflow o cur (.lit 1)).toList ++ cg).any fun g => g.eval ρ != 0) = true
    · simp only [hg, ↓reduceIte] at hcore ⊢; exact hcore
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hcore ⊢; exact ⟨_, hcore⟩
  · rename_i x
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨k, off, bytes⟩, hk, cg, hcg, rfl, rfl, rfl⟩ := h
    obtain ⟨f, hfx, rfl, rfl, rfl⟩ := fieldOf?_spec hrel.fields hk
    obtain ⟨hread, hst⟩ := hrel.field_rw hfx
    have hcore := eval_incDecCore ρ E ctx rt S hrel (op := op) (ret := ret) (cleanup? := cleanup?)
      (target := .storageRead .header x []) (gi := [])
      (S' := fun w => { S with
        writes := S.writes.set (.lit f.slot)
          (writeFieldK E.facts f.slot (S.writes.read (.lit f.slot)) w f.packedOffset f.packedBytes) })
      (fun F hF => by
        obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp [Expr.resolveLValueFuel] <;> rfl)
      ho hcg hread (fun w => hst w _) (fun w => hrel.writeFieldK hfx w)
    dsimp only at hcore
    simp only [List.nil_append] at hcore
    by_cases hg : (((overflow o (readField (S.writes.read (.lit f.slot)) f.packedOffset f.packedBytes) (.lit 1)).toList ++ cg).any fun g => g.eval ρ != 0) = true
    · simp only [hg, ↓reduceIte] at hcore ⊢; exact hcore
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hcore ⊢; exact ⟨_, hcore⟩
  · rename_i x idx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨k, hk, ⟨gi, key⟩, hi, cg, hcg, rfl, rfl, rfl⟩ := h
    obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
    have hsl : (mkHash key (.lit f.slot)).eval ρ = solHash (key.eval ρ) f.slot % wordSize := by
      simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot]
    have hcore := eval_incDecCore ρ E ctx rt S hrel (op := op) (ret := ret) (cleanup? := cleanup?)
      (target := .storageRead .element x [idx]) (gi := gi)
      (cur := S.writes.read (mkHash key (.lit f.slot)))
      (lv := .storageIndex x (.word (key.eval ρ)))
      (wr := fun w => { rt with state := rt.state.storeSlot ((mkHash key (.lit f.slot)).eval ρ) (w.eval ρ) })
      (S' := fun w => { S with writes := S.writes.set (mkHash key (.lit f.slot)) w })
      (fun F hF => by
        obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [Expr.orderFuel, Expr.listEvalFuel] at hF
        rw [Expr.resolveLValueFuel]
        simp only []
        rw [eval_erase ρ E.fields ctx rt S hrel.expr idx gi key m hi (by omega)]
        unfold exprResult
        split
        · rfl
        · rfl)
      ho hcg
      (by simp [ResolvedLValue.read, ResolvedLValue.readRaw, loadIndex_map hrel.expr hk (key.eval_lt ρ),
            Writes.eval_read hrel.ok, hsl, Runtime.derefMemoryValue, bind, Except.bind])
      (fun w => by
        simp only [ResolvedLValue.write, storeIndex_map hrel hk (key.eval_lt ρ) (w.eval_lt ρ),
          hsl, storeSlot_mod])
      (fun w => hrel.write _ _)
    dsimp only at hcore
    by_cases hg : ((gi ++ (overflow o (S.writes.read (mkHash key (.lit f.slot))) (.lit 1)).toList ++ cg).any fun g => g.eval ρ != 0) = true
    · simp only [hg, ↓reduceIte] at hcore ⊢; exact hcore
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hcore ⊢; exact ⟨_, hcore⟩
  · simp at h

/-- SolidCore evaluates the erased right side of an assignment to a signed local to its value,
past its range check. -/
theorem eval_intCleaned {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {e : Expr} {gs : List WExpr} {v : WExpr}
    (h : eraseIntCleaned S e = some (gs, v)) :
    Expr.eval ctx rt e = if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic 0x11)))
      else .done (.ok (.int (v.eval ρ), rt)) := by
  unfold eraseIntCleaned at h
  split at h
  · rename_i b e'
    split at h
    · rename_i hb
      obtain ⟨v', hv', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have ih := eval_int hrel e' v' (Expr.orderFuel (.castOp .intCleanup b e')) hv'
        (by simp [Expr.orderFuel])
      unfold Expr.eval
      rw [Expr.evalFuel]
      simp only [ih, hrel.checked]
      simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
        MonadLift.monadLift, intCleanup_lt _ _ (v'.eval_lt ρ) hb, SolI.ofExcept]
      have hg := eval_sextGuard ρ hb v'
      by_cases hs : sextNat b (v'.eval ρ) = v'.eval ρ
      · have h0 : (sextGuard b v').eval ρ = 0 := hg.mpr hs
        first | (simp [hs, h0]; done) | (simp [hs, h0]; rfl)
      · have h0 : ¬ (sextGuard b v').eval ρ = 0 := fun h' => hs (hg.mp h')
        first | (simp [hs, h0]; done) | (simp [hs, h0]; rfl)
    · obtain ⟨v', hv', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
      exact eval_int hrel _ v' _ hv' (Nat.lt_succ_self _)
  · obtain ⟨v', hv', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    exact eval_int hrel _ v' _ hv' (Nat.lt_succ_self _)
  · simp at h

theorem frameT_assignT (ρ : Val) (T : Tags) (L : Locals) (x : String) (v : WExpr) (t : Tag)
    (hx : T.get x = t) :
    Frame.assign? (frameOfT ρ T L) x (t.val (v.eval ρ)) = (L.set x v).map (frameOfT ρ T) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨y, e⟩ := p
    by_cases hy : y = x
    · subst hy; simp [frameOfT, Frame.assign?, Locals.set, hx]
    · simp only [frameOfT, List.map_cons, Frame.assign?, Locals.set, hy, ↓reduceIte] at ih ⊢
      rw [ih]
      cases Locals.set L x v <;> rfl

theorem envT_assignT (ρ : Val) (T : Tags) (x : String) (v : WExpr) (t : Tag) (hx : T.get x = t) :
    ∀ (sc : Scopes), LocalEnv.assign? (sc.map (frameOfT ρ T)) x (t.val (v.eval ρ)) =
      (Scopes.set sc x v).map (·.map (frameOfT ρ T))
  | [] => rfl
  | L :: rest => by
    simp only [List.map_cons, LocalEnv.assign?, frameT_assignT ρ T L x v t hx, Scopes.set]
    cases L.set x v with
    | some L' => rfl
    | none =>
      simp only [Option.map_none, envT_assignT ρ T x v t hx rest]
      cases Scopes.set rest x v <;> rfl

theorem assignLocal_int {ρ : Val} {T : Tags} {rt : Runtime} {sc sc' : Scopes} {x : String} {v : WExpr}
    (hfr : rt.locals = sc.map (frameOfT ρ T)) (hx : T.get x = .int) (h : Scopes.set sc x v = some sc') :
    rt.assignLocal? x (.int (v.eval ρ)) = some { rt with locals := sc'.map (frameOfT ρ T) } := by
  obtain ⟨old, hold⟩ := Scopes.get?_of_set h
  have hl : rt.lookupLocal? x = some (.int (old.eval ρ)) := by
    simp [Runtime.lookupLocal?, hfr, envT_lookup, hold, hx, Tag.val]
  have ha := envT_assignT ρ T x v .int hx sc
  simp only [Tag.val] at ha
  simp [Runtime.assignLocal?, hl, Value.coerceLike?, hfr, ha, h]

/-- An assignment to a signed local of a checked cleanup of a signed expression: its range check,
then the write of its value. -/
theorem eval_assignInt (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat) {x : String} {e : Expr} {gs : List WExpr} {v : WExpr}
    {L' : Scopes} (hxi : S.tags.get x = .int) (he : eraseIntCleaned S e = some (gs, v))
    (hL : Scopes.set S.scopes x v = some L') :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.assign (.var x) e) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((guards gs (.leaf (.normal { S with scopes := L' }))).eval ρ) := by
  obtain ⟨old, hold⟩ := Scopes.get?_of_set hL
  have hx : rt.lookupLocal? x = some (.int (old.eval ρ)) := by
    simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, hold, hxi, Tag.val]
  have hmem : rt.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hx]
  have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
  have heval : (Expr.eval ctx rt e).caught =
      .done (.ok (if gs.any (fun g => g.eval ρ != 0) then .error (.panic (failCode ρ gs))
        else .ok (.int (v.eval ρ), rt))) := by
    rw [eval_intCleaned hrel he, eraseIntCleaned_codes ρ he]
    split <;> rfl
  have hres : LValue.resolveWithRuntime (.var x) ctx rt = .done (.ok (.local x, rt)) := by
    simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
      Expr.resolveLValueFuel, hbase, hx]
    rfl
  have hassign : rt.assignLocal? x (.int (v.eval ρ)) =
      some { rt with locals := L'.map (frameOfT ρ S.tags) } :=
    assignLocal_int hrel.frames hxi hL
  have hrel' : StmtRel ρ E ctx { rt with locals := L'.map (frameOfT ρ S.tags) }
      { S with scopes := L' } := { hrel with frames := rfl }
  rw [Stmt.eval]
  simp only [LValue.wantsMemoryRefRhs, hmem, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, heval]
  rw [guards_eval]
  guard_cases hg : gs.any (fun g => g.eval ρ != 0)
  refine ⟨.normal { rt with locals := L'.map (frameOfT ρ S.tags) }, ?_, hrel'⟩
  split
  · split
    · simp_all
    · simp only [bind_done_ok, hres, caught_done_ok, ite_self, ResolvedLValue.write, hassign,
        ResolvedLValue.asStoragePath?]
      rfl
  · simp only [bind_done_ok, hres, caught_done_ok, ite_self, ResolvedLValue.write, hassign,
      ResolvedLValue.asStoragePath?]
    rfl

theorem assignLocal_b32 {ρ : Val} {T : Tags} {rt : Runtime} {sc sc' : Scopes} {x : String} {v : WExpr}
    (hfr : rt.locals = sc.map (frameOfT ρ T)) (hx : T.get x = .bytes32) (h : Scopes.set sc x v = some sc') :
    rt.assignLocal? x (.fixedBytes 32 (v.eval ρ)) = some { rt with locals := sc'.map (frameOfT ρ T) } := by
  obtain ⟨old, hold⟩ := Scopes.get?_of_set h
  have hl : rt.lookupLocal? x = some (.fixedBytes 32 (old.eval ρ)) := by
    simp [Runtime.lookupLocal?, hfr, envT_lookup, hold, hx, Tag.val]
  have ha := envT_assignT ρ T x v .bytes32 hx sc
  simp only [Tag.val] at ha
  simp [Runtime.assignLocal?, hl, Value.coerceLike?, hfr, ha, h]

/-- An assignment to a `bytes32` local of a `bytes32` `eraseB32` erases: the write of its word. -/
theorem eval_assignB32 (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat) {x : String} {e : Expr} {h : WExpr}
    {L' : Scopes} (hxb : S.tags.get x = .bytes32) (he : eraseB32 E.fields S e = some h)
    (hL : Scopes.set S.scopes x h = some L') :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.assign (.var x) e) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((Br.leaf (.normal { S with scopes := L' })).eval ρ) := by
  obtain ⟨old, hold⟩ := Scopes.get?_of_set hL
  have hx : rt.lookupLocal? x = some (.fixedBytes 32 (old.eval ρ)) := by
    simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, hold, hxb, Tag.val]
  have hmem : rt.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hx]
  have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
  have hev : Expr.eval ctx rt e = .done (.ok (.fixedBytes 32 (h.eval ρ), rt)) :=
    eval_eraseB32 hrel.expr he (Nat.lt_succ_self _)
  have hres : LValue.resolveWithRuntime (.var x) ctx rt = .done (.ok (.local x, rt)) := by
    simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
      Expr.resolveLValueFuel, hbase, hx]
    rfl
  have hassign : rt.assignLocal? x (.fixedBytes 32 (h.eval ρ)) =
      some { rt with locals := L'.map (frameOfT ρ S.tags) } :=
    assignLocal_b32 hrel.frames hxb hL
  have hrel' : StmtRel ρ E ctx { rt with locals := L'.map (frameOfT ρ S.tags) }
      { S with scopes := L' } := { hrel with frames := rfl }
  obtain ⟨y, rfl⟩ := eraseB32_keccak he
  refine ⟨.normal { rt with locals := L'.map (frameOfT ρ S.tags) }, ?_, hrel'⟩
  rw [Stmt.eval]
  simp only [LValue.wantsMemoryRefRhs, hmem, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, hev, caught_done_ok, bind_done_ok, hres, ResolvedLValue.write, hassign]
  rfl

/-- SolidCore evaluates `encTupEff?`'s expressions to the `bytes32` of their hash, with the word
written into the array's object, which the state then holds. -/
theorem eval_encTupEff {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {e : Expr} {id : Nat} {ws : List WExpr} {h : WExpr}
    (he : encTupEff? E.fields S e = some (id, ws, h)) :
    Expr.eval ctx rt e = .done (.ok (.fixedBytes 32 (h.eval ρ),
      { rt with memory := MemoryMap.insertLoop rt.memory id (memArr ρ ws) })) ∧
    StmtRel ρ E ctx { rt with memory := MemoryMap.insertLoop rt.memory id (memArr ρ ws) }
      { S with mem := (id, ws) :: S.mem } := by
  obtain ⟨p, q, j, z, wq, v, idp, wp, k, rfl, hq, hwq, hz, hp, hwp, hk, hk0, hjl, hjw, rfl, rfl⟩ :=
    encTupEff?_spec he
  have hl := hrel.expr.mrefs q id hq
  have hm := hrel.mem id wq hwq
  have hbase : rt.lookupStorageBase? q = none := by
    simp [Runtime.lookupStorageBase?, hl]
  have hw : ResolvedLValue.write ctx rt (.valueIndex (.memoryCell id) j) (.word (v.eval ρ)) =
      .ok { rt with memory := (MemoryMap.insertLoop rt.memory id (memArr ρ (wq.set j v))) } := by
    have hsv := storedValue_arr ρ rt (wq.set j v)
    have hup := listUpdateAt?_map (fun w : WExpr => Value.word (w.eval ρ)) v wq j hjl
    simp only [Runtime.loadMemory?] at hm
    simp [ResolvedLValue.write, ResolvedLValue.read, ResolvedLValue.readRaw,
      ResolvedLValue.writeContainer, Runtime.loadMemory?, hm, Runtime.derefMemoryValue,
      Runtime.memoryStoreValue, Value.isMemoryObject, Value.setIndex?, memArr,
      listGet?_map, List.getElem?_eq_getElem hjl, normWord, norm_lt hjw, hup,
      Runtime.storeMemory?, bind, Except.bind, pure, Except.pure] at hsv ⊢
    all_goals simp [hsv]
  have hrel1 : StmtRel ρ E ctx
      { rt with memory := (MemoryMap.insertLoop rt.memory id (memArr ρ (wq.set j v))) }
      { S with mem := (id, wq.set j v) :: S.mem } :=
    { hrel with
      mem := fun id' ws' h' => by
        simpa [Runtime.loadMemory?] using memRel_insert hrel.mem id (wq.set j v) id' ws' h'
      next := fun k hk => hrel.next k hk }
  refine ⟨?_, hrel1⟩
  have hmr : rt.lookupMemoryRef? p = some idp := by
    simp [Runtime.lookupMemoryRef?, hrel.expr.mrefs p idp hp]
  have hmp := hrel1.mem idp [wp] hwp
  have hn := hrel.next k hk
  obtain ⟨i, hi⟩ : ∃ i, rt.nextMemory = i + 1 := ⟨k - 1, by omega⟩
  have hzv : ∀ m, Expr.orderFuel z < m →
      Expr.evalFuel m ctx rt z = .done (.ok (.word (v.eval ρ), rt)) := by
    intro m hm
    rw [eval_erase ρ E.fields ctx rt S hrel.expr z [] v m hz hm]
    simp [exprResult]
  have hres : ∀ m, Expr.resolveLValueFuel (m + 2) ctx rt (.index (.var q) (.word j)) =
      .done (.ok (.valueIndex (.memoryCell id) j, rt)) := by
    intro m
    rw [Expr.resolveLValueFuel, Expr.resolveLValueFuel]
    simp only [hbase, hl, pure, EvmCompiler.Simulation.Interaction.pure, bind_done_ok]
    rw [Expr.evalFuel]
    simp [hbase, hl, Value.expectWord, normWord, norm_lt hjw,
      ResolvedLValue.readRaw, pure, EvmCompiler.Simulation.Interaction.pure, bind,
      EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
      SolI.ofExcept, Except.bind]
  have hcast : ∀ m, Expr.orderFuel z < m →
      Expr.evalFuel (m + 4) ctx rt
          (.castOp .uintCast 256 (.assignment none none (.index (.var q) (.word j)) z)) =
        .done (.ok (.word (v.eval ρ),
          { rt with memory := (MemoryMap.insertLoop rt.memory id (memArr ρ (wq.set j v))) })) := by
    intro m hm
    rw [Expr.evalFuel, Expr.evalFuel]
    simp only [hzv (m + 2) (by omega), hres m, hw, uintCast_word (v.eval ρ) 256 (v.eval_lt ρ)
      (by decide) (Nat.le_refl _), bind_done_ok, pure, EvmCompiler.Simulation.Interaction.pure,
      bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
      SolI.ofExcept, Except.bind]
    simp [Nat.mod_eq_of_lt (v.eval_lt ρ)]
  have hpv : ∀ m, Expr.memoryRefOrValueFuel (m + 1) ctx rt (.var p) =
      .done (.ok (some idp, none, rt)) := by
    intro m
    simp [Expr.memoryRefOrValueFuel, hmr, pure, EvmCompiler.Simulation.Interaction.pure]
  have hf : Expr.orderFuel z + 15 ≤ Expr.orderFuel (.keccak256 (.encode .plain none []
      [.tuple [.fixedArray 1 .uint256, .uint256]]
      [.tuple [.var p, .castOp .uintCast 256 (.assignment none none (.index (.var q) (.word j)) z)]])) + 1 := by
    simp [Expr.orderFuel, Expr.listEvalFuel]; omega
  obtain ⟨n, hn'⟩ : ∃ n, Expr.orderFuel (.keccak256 (.encode .plain none []
      [.tuple [.fixedArray 1 .uint256, .uint256]]
      [.tuple [.var p, .castOp .uintCast 256 (.assignment none none (.index (.var q) (.word j)) z)]])) + 1 =
      n + 11 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  have hzn : Expr.orderFuel z < n := by omega
  unfold Expr.eval
  rw [hn']
  have hcv : ∀ m, n ≤ m → Expr.memoryRefOrValueFuel (m + 5) ctx rt
      (.castOp .uintCast 256 (.assignment none none (.index (.var q) (.word j)) z)) =
      .done (.ok (none, some (.word (v.eval ρ)),
        { rt with memory := (MemoryMap.insertLoop rt.memory id (memArr ρ (wq.set j v))) })) := by
    intro m hm
    rw [memoryRefOrValue_plain rfl, hcast m (by omega)]
    simp [pure, EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind]
  simp only [Expr.evalFuel, Expr.evalListFuel, Expr.evalTupleListFuel, hpv, hcv n (Nat.le_refl n),
    hcv (n + 1) (Nat.le_succ n),
    pure, EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind]
  simp only [Runtime.loadMemory?] at hmp
  simp only [Runtime.materializeForValueUseList, Runtime.materializeForValueUse, hi,
    Runtime.materializeForValueUseFuel, Runtime.materializeForValueUseListFuel, Runtime.loadMemory?,
    hmp]
  simp [Runtime.materializeForValueUseFuel, Runtime.materializeForValueUseListFuel,
    memArr, encode_tup_arr1_word, Value.asBytes?, WExpr.eval, hrel.hash, solHash,
    storageWordBytes, normByte_wordToBytesBE, Except.bind, bind, pure, Except.pure, wordBytes, liftM,
    monadLift, MonadLift.monadLift, SolI.ofExcept, EvmCompiler.Simulation.Interaction.bind,
    EvmCompiler.Simulation.Interaction.pure]
  exact (Nat.mod_eq_of_lt (by simpa [solHash, storageWordBytes, wordBytes] using solHash_lt (wp.eval ρ) (v.eval ρ))).symm

/-- An assignment to a `bytes32` local of a hash `encTupEff?` erases: the write of the array's
word, then of the hash's word. -/
theorem eval_assignB32Eff (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat) {x : String} {e : Expr} {id : Nat} {ws : List WExpr}
    {h : WExpr} {L' : Scopes} (hxb : S.tags.get x = .bytes32)
    (he : encTupEff? E.fields S e = some (id, ws, h)) (hL : Scopes.set S.scopes x h = some L') :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.assign (.var x) e) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((Br.leaf (.normal { S with scopes := L', mem := (id, ws) :: S.mem })).eval ρ) := by
  obtain ⟨old, hold⟩ := Scopes.get?_of_set hL
  have hx : rt.lookupLocal? x = some (.fixedBytes 32 (old.eval ρ)) := by
    simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, hold, hxb, Tag.val]
  have hmem : rt.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hx]
  obtain ⟨hev, hrel1⟩ := eval_encTupEff hrel he
  have hres : LValue.resolveWithRuntime (.var x) ctx
      { rt with memory := MemoryMap.insertLoop rt.memory id (memArr ρ ws) } =
      .done (.ok (.local x, { rt with memory := MemoryMap.insertLoop rt.memory id (memArr ρ ws) })) := by
    have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
    simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
      Expr.resolveLValueFuel, Runtime.lookupStorageBase?, Runtime.lookupLocal?] at hbase hx ⊢
    simp [hx]
    rfl
  have hassign := assignLocal_b32 (v := h) hrel1.frames hxb hL
  let rt2 : Runtime :=
    { rt with memory := MemoryMap.insertLoop rt.memory id (memArr ρ ws),
              locals := L'.map (frameOfT ρ S.tags) }
  have hrel' : StmtRel ρ E ctx rt2 { S with scopes := L', mem := (id, ws) :: S.mem } :=
    { hrel1 with frames := rfl }
  obtain ⟨p, q, j, z, -, -, -, -, -, rfl, -⟩ := encTupEff?_spec he
  refine ⟨.normal rt2, ?_, hrel'⟩
  rw [Stmt.eval]
  simp only [LValue.wantsMemoryRefRhs, hmem, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, hev, caught_done_ok, bind_done_ok, hres, ResolvedLValue.write, hassign]
  rfl

/-- SolidCore returns a `bytes32` `eraseB32` erases as its word, tagged. -/
theorem eval_returnEnc {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) {es : List Expr} {h : WExpr}
    (he : encRet? fields S es = some h) :
    Expr.evalReturnList ctx rt es = .done (.ok ([Tag.bytes32.val (h.eval ρ)], rt)) := by
  obtain ⟨e, rfl, he⟩ := encRet?_spec he
  have hev : Expr.eval ctx rt e = .done (.ok (.fixedBytes 32 (h.eval ρ), rt)) :=
    eval_eraseB32 hrel he (Nat.lt_succ_self _)
  have hrv : Expr.evalReturnValue ctx rt e = Expr.eval ctx rt e := by
    obtain ⟨y, rfl⟩ := eraseB32_keccak he
    rfl
  simp only [Expr.evalReturnList, Expr.listEvalFuel, Expr.evalReturnListFuel, hrv, hev, Tag.val,
    pure, EvmCompiler.Simulation.Interaction.pure, bind, EvmCompiler.Simulation.Interaction.bind]

/-- SolidCore evaluates a condition of the fragment either to a panic, which its branch tree
reverts with, or to a word, whose side of the branch tree it takes; the runtime is unchanged. -/
theorem norm0 : SolidCore.Solidity.Shared.norm 0 = 0 := rfl
theorem norm1 : SolidCore.Solidity.Shared.norm 1 = 1 := rfl

theorem eval_cond (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : ExprRel ρ fields ctx rt S) (c : Expr) (t e : Br) :
    ∀ (b : Br) (fuel : Nat), condBr fields S c t e = some b → Expr.orderFuel c < fuel →
      (∃ k, Expr.evalFuel fuel ctx rt c = .done (.error (.revert (.panic k))) ∧
        b.eval ρ = .reverted (.panic k)) ∨
      (∃ w, w < wordSize ∧ Expr.evalFuel fuel ctx rt c = .done (.ok (.word w, rt)) ∧
        b.eval ρ = if w = 0 then e.eval ρ else t.eval ρ) := by
  fun_induction condBr fields S c t e with
  | case1 l r t e ihr ihl =>
    intro b fuel h hf
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bt, hbt, hb⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
    have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
    rw [Expr.evalFuel]
    rcases ihl bt b n hb hfl with ⟨k, hk, hbk⟩ | ⟨w, hw, hk, hbw⟩
    · left; exact ⟨k, by simp only [hk]; rfl, hbk⟩
    · by_cases hw0 : w = 0
      · right
        refine ⟨0, by decide, ?_, by simp [hbw, hw0]⟩
        subst hw0
        simp only [hk]
        simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, wordTruthy, norm0, norm1, pure, EvmCompiler.Simulation.Interaction.pure] <;> rfl
      · rcases ihr bt n hbt hfr with ⟨k, hk', hbk⟩ | ⟨w', hw', hk', hbw'⟩
        · left
          refine ⟨k, ?_, by simp [hbw, hw0, hbk]⟩
          simp only [hk]
          simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
            MonadLift.monadLift, SolI.ofExcept, wordTruthy, norm0, norm1, norm_lt hw, hw0, hk'] <;> rfl
        · right
          refine ⟨if w' = 0 then 0 else 1, by split <;> decide, ?_, ?_⟩
          · simp only [hk]
            simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
              MonadLift.monadLift, SolI.ofExcept, wordTruthy, norm0, norm1, norm_lt hw, hw0, hk', norm_lt hw', boolWord,
              pure, EvmCompiler.Simulation.Interaction.pure]
            all_goals (by_cases h0 : w' = 0 <;> simp [h0, norm0, norm1] <;> rfl)
          · simp only [hbw, hw0, ↓reduceIte, hbw']
            by_cases h0 : w' = 0 <;> simp [h0]
  | case2 l r t e ihr ihl =>
    intro b fuel h hf
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨be, hbe, hb⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have hfl : Expr.orderFuel l < n := by simp [Expr.orderFuel] at hf; omega
    have hfr : Expr.orderFuel r < n := by simp [Expr.orderFuel] at hf; omega
    rw [Expr.evalFuel]
    rcases ihl be b n hb hfl with ⟨k, hk, hbk⟩ | ⟨w, hw, hk, hbw⟩
    · left; exact ⟨k, by simp only [hk]; rfl, hbk⟩
    · by_cases hw0 : w = 0
      · rcases ihr be n hbe hfr with ⟨k, hk', hbk⟩ | ⟨w', hw', hk', hbw'⟩
        · left
          refine ⟨k, ?_, by simp [hbw, hw0, hbk]⟩
          subst hw0
          simp only [hk]
          simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
            MonadLift.monadLift, SolI.ofExcept, wordTruthy, norm0, norm1, hk'] <;> rfl
        · right
          refine ⟨if w' = 0 then 0 else 1, by split <;> decide, ?_, ?_⟩
          · subst hw0
            simp only [hk]
            simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
              MonadLift.monadLift, SolI.ofExcept, wordTruthy, norm0, norm1, hk', norm_lt hw', boolWord,
              pure, EvmCompiler.Simulation.Interaction.pure]
            all_goals (by_cases h0 : w' = 0 <;> simp [h0, norm0, norm1] <;> rfl)
          · simp only [hbw, hw0, ↓reduceIte, hbw']
            by_cases h0 : w' = 0 <;> simp [h0]
      · right
        refine ⟨1, by decide, ?_, by simp [hbw, hw0]⟩
        simp only [hk]
        simp [bind, EvmCompiler.Simulation.Interaction.bind, Value.expectWord, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, wordTruthy, norm0, norm1, norm_lt hw, hw0, pure,
          EvmCompiler.Simulation.Interaction.pure] <;> rfl
  | case3 c t e hand hor =>
    intro b fuel h hf
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨gs, v⟩, hc, rfl⟩ := h
    have heval := eval_erase ρ fields ctx rt S hrel c gs v fuel hc hf
    rw [heval, guards_eval]
    unfold exprResult
    by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
    · left; exact ⟨failCode ρ gs, by simp [hg], by simp [hg]⟩
    · right
      refine ⟨v.eval ρ, v.eval_lt ρ, by simp [hg], ?_⟩
      simp only [hg, Bool.false_eq_true, ↓reduceIte, Br.eval, condWord_zero]

/-- A statement guarded by a condition: `require` or `assert`, whose failing side reverts with `f`. -/
theorem eval_guardStmt {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {n : Nat} {c : Expr} {f : Fail} {b : Br} {s : Stmt}
    (hs : ∀ (x : Except RevertData (Value × Runtime)),
      (Expr.eval ctx rt c).caught = .done (.ok x) →
      Stmt.eval (n + 1) E.tbl ctx rt s = (match x with
        | .ok (value, rt') =>
          match value.expectWord with
          | .ok word => if wordTruthy word then .done (.ok (.normal rt'))
              else .done (.ok (.reverted rt' f.data))
          | .error err => .done (.ok (.reverted rt' err))
        | .error err => .done (.ok (.reverted rt err))))
    (h : condBr E.fields S c (.leaf (.normal S)) (.leaf (.reverted f)) = some b) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ) := by
  rcases eval_cond ρ E.fields ctx rt S hrel.expr c _ _ b _ h (Nat.lt_succ_self _) with
    ⟨k, hk, hbk⟩ | ⟨w, hw, hk, hbw⟩
  · rw [hs (.error (.panic k)) (by simp only [Expr.eval, hk]; rfl), hbk]
    exact ⟨.reverted rt (.panic k), rfl, rfl⟩
  · rw [hs (.ok (.word w, rt)) (by simp only [Expr.eval, hk]; rfl), hbw]
    simp only [Value.expectWord, wordTruthy, norm_lt hw]
    by_cases hw0 : w = 0
    · subst hw0
      refine ⟨.reverted rt f.data, by simp [norm0], ?_⟩
      simp only [↓reduceIte, Br.eval, LeafRel]
    · refine ⟨.normal rt, by simp [hw0], ?_⟩
      simp only [hw0, ↓reduceIte, Br.eval, LeafRel]
      exact hrel


theorem intDecl_spec {b : BindingDecl} (h : intDecl b = true) (w : Nat) (hw : w < wordSize) :
    b.ty.coerceValue? (.int w) = some (.int w) ∧ b.defaultBinding = (b.name, .int 0) := by
  unfold intDecl at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have hn : SolidCore.Solidity.Shared.norm w = w := norm_lt hw
  split at h1
  · rename_i hty
    refine ⟨?_, ?_⟩
    · rw [hty]; simp [Ty.coerceValue?, hn]
    · simp [BindingDecl.defaultBinding, h2, hty, Ty.defaultValue]
  · simp at h1

theorem lookup_intTags (x : String) : ∀ (L : List BindingDecl),
    (L.map fun b => (b.name, Tag.int)).lookup x = if x ∈ L.map (·.name) then some .int else none
  | [] => by simp
  | b :: L => by
    simp only [List.map_cons, List.lookup_cons, List.mem_cons, lookup_intTags x L]
    by_cases h : x = b.name
    · subst h; simp
    · have : (x == b.name) = false := by simpa using h
      simp [this, h]

theorem intTags_get {fn : InternalFunction} {x : String}
    (h : x ∈ (fn.params ++ fn.returns).map (·.name)) : (intTags fn).get x = .int := by
  rw [Tags.get, intTags, lookup_intTags, if_pos h]
  rfl

theorem callFrame_names (fn : InternalFunction) (vs : List WExpr) :
    ∀ p ∈ callFrame fn vs, p.1 ∈ (fn.params ++ fn.returns).map (·.name) := by
  intro p hp
  simp only [callFrame, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨r, hr, rfl⟩
  · have := (List.of_mem_zip hq).1
    simp only [List.map_append, List.mem_append, List.mem_map]
    exact .inl ⟨q.1, this, rfl⟩
  · simp only [List.map_append, List.mem_append, List.mem_map]
    exact .inr ⟨r, hr, rfl⟩

theorem frameOfT_ints (ρ : Val) {T : Tags} : ∀ (L : Locals), (∀ p ∈ L, T.get p.1 = .int) →
    frameOfT ρ T L = L.map fun p => (p.1, Value.int (p.2.eval ρ))
  | [], _ => rfl
  | p :: L, h => by
    simp only [frameOfT, List.map_cons] at *
    rw [h p List.mem_cons_self]
    congr 1
    exact frameOfT_ints ρ L (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem bindArgsRef_ints (ρ : Val) : ∀ (ps : List BindingDecl) (vs : List WExpr),
    ps.all intDecl = true → vs.length = ps.length →
    BindingDecl.bindArgsRef? ps (vs.map fun e => .int (e.eval ρ)) =
      some ((ps.zip vs).map fun p => (p.1.name, Value.int (p.2.eval ρ)))
  | [], [], _, _ => rfl
  | p :: ps, v :: vs, hp, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    have ih := bindArgsRef_ints ρ ps vs hp.2 (by simpa using hl)
    simp [BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
      (intDecl_spec hp.1 _ (v.eval_lt ρ)).1, ih, bind, Option.bind]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem initialFrame_ints (ρ : Val) (fn : InternalFunction) (vs : List WExpr)
    (hp : fn.params.all intDecl = true) (hr : fn.returns.all intDecl = true)
    (hl : vs.length = fn.params.length) :
    fn.initialFrame? (vs.map fun e => .int (e.eval ρ)) =
      some (frameOfT ρ (intTags fn) (callFrame fn vs)) := by
  have hd : fn.returnDefaultBindings = fn.returns.map fun r => (r.name, Value.int 0) := by
    simp only [InternalFunction.returnDefaultBindings]
    apply List.map_congr_left
    intro r hrm
    exact (intDecl_spec (List.all_eq_true.mp hr r hrm) 0 (by decide)).2
  rw [frameOfT_ints ρ _ (fun p hp => intTags_get (callFrame_names fn vs p hp))]
  simp only [InternalFunction.initialFrame?, bindArgsRef_ints ρ fn.params vs hp hl, hd, callFrame,
    List.map_append, List.map_map]
  simp [Function.comp_def, WExpr.eval]

theorem eval_refArgs_int (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) {es : List Expr} {vs : List WExpr}
    (h : es.mapM (eraseIntExpr S) = some vs) :
    Expr.evalRefArgList ctx rt es = .done (.ok (vs.map (fun e => Value.int (e.eval ρ)), rt)) :=
  eval_intList ρ S rt (Expr.evalRefArgListFuel · ctx) (Expr.evalRefArg ctx rt)
    (fun _ _ _ => by simp only [Expr.evalRefArgListFuel]) (fun _ => by simp only [Expr.evalRefArgListFuel])
    (fun e v he => by
      unfold Expr.evalRefArg
      split
      · rename_i x
        have hl : rt.lookupLocal? x = some (.int (v.eval ρ)) := by
          simp only [eraseIntExpr] at he
          split at he
          · rename_i ht
            simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, he, ht, Tag.val]
          · simp at he
        have hmem : rt.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hl]
        have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hl]
        simp only [hmem, hbase]
        exact eval_int hrel _ v _ he (Nat.lt_succ_self _)
      · exact eval_int hrel _ v _ he (Nat.lt_succ_self _))
    es vs _ h le_rfl

theorem deref_int' (rt : Runtime) (v : Nat) : rt.derefMemoryValueDeep (.int v) = .ok (.int v) := by
  simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel]

theorem coerceRef_ints (ρ : Val) (rt : Runtime) : ∀ (rs : List BindingDecl) (vs : List WExpr),
    rs.all intDecl = true → vs.length = rs.length →
    coerceReturnBindingsRef.coerce rt rs (vs.map fun e => .int (e.eval ρ)) =
      .ok (vs.map fun e => .int (e.eval ρ))
  | [], [], _, _ => rfl
  | r :: rs, v :: vs, hr, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hr
    simp [coerceReturnBindingsRef.coerce, deref_int', (intDecl_spec hr.1 _ (v.eval_lt ρ)).1,
      coerceRef_ints ρ rt rs vs hr.2 (by simpa using hl), bind, Except.bind, pure, Except.pure]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem assignMany_ints {ρ : Val} {T : Tags} : ∀ (xs : List String) (ws : List WExpr) (rt : Runtime)
    (sc sc' : Scopes), rt.locals = sc.map (frameOfT ρ T) → (∀ x ∈ xs, T.get x = .int) →
    Scopes.setMany sc xs ws = some sc' →
    rt.assignNamedValuesRef? xs (ws.map fun e => .int (e.eval ρ)) =
        some { rt with locals := sc'.map (frameOfT ρ T) }
  | [], [], rt, sc, sc', hfr, _, h => by
    simp only [Scopes.setMany, Option.some.injEq] at h
    subst h
    rw [← hfr]
    rfl
  | x :: xs, w :: ws, rt, sc, sc', hfr, ht, h => by
    simp only [Scopes.setMany, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sc1, h1, h2⟩ := h
    have ha := assignLocal_int hfr (ht x List.mem_cons_self) h1
    have ih := assignMany_ints xs ws { rt with locals := sc1.map (frameOfT ρ T) } sc1 sc' rfl
      (fun y hy => ht y (List.mem_cons_of_mem _ hy)) h2
    simp only [List.map_cons, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, ha]
    exact ih
  | [], _ :: _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => by simp [Scopes.setMany] at h

theorem callAssignI_ok {ρ : Val} {E : EraseEnv} {ctx : Context} {rt rt1 : Runtime} {S S1 : SymState}
    (hrel : StmtRel ρ E ctx rt S) (hrel1 : StmtRel ρ E ctx rt1 S1) {targets : List String}
    (hne : targets ≠ []) {ws : List WExpr} {c : Br} (h : callAssignI targets S S1 ws = some c) :
    ∃ r, internalCallAssign { rt1 with locals := rt.locals } targets
        (ws.map fun e => .int (e.eval ρ)) = .done (.ok r) ∧ LeafRel ρ E ctx r (c.eval ρ) := by
  unfold callAssignI at h
  split at h
  · rename_i hts
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨sc, hsc, rfl⟩ := h
    have hts' : ∀ x ∈ targets, S.tags.get x = .int := by
      intro x hx; simpa using List.all_eq_true.mp hts x hx
    have := assignMany_ints targets ws { rt1 with locals := rt.locals } S.scopes sc hrel.frames hts' hsc
    have hne' : targets.isEmpty = false := by cases targets <;> simp_all
    refine ⟨.normal { rt1 with locals := sc.map (frameOfT ρ S.tags) }, ?_,
      (show StmtRel ρ E ctx { rt1 with locals := sc.map (frameOfT ρ S.tags) }
        { scopes := sc, writes := S1.writes, logs := S1.logs, caller := S.caller, tags := S.tags,
          mem := S1.mem, next := S1.next }
        from { hrel1 with frames := rfl, sender := hrel.sender })⟩
    simp only [internalCallAssign, hne', Bool.false_eq_true, ↓reduceIte, this]
    rfl
  · simp at h

theorem finish_callI {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {fn : InternalFunction} {targets : List String}
    (hr : fn.returns.all intDecl = true) :
    ∀ (rc : Result) (l : Leaf) (c : Br), LeafRel ρ E ctx rc l → callLeafI fn targets S l = some c →
      ∃ r, internalCallFinish fn targets rt.locals rc = .done (.ok r) ∧ LeafRel ρ E ctx r (c.eval ρ)
  | .returned rt1 vals, .returned S1 vs ts, c, h1, h => by
    simp only [LeafRel] at h1
    obtain ⟨h1, rfl⟩ := h1
    simp only [callLeafI] at h
    split at h
    · rename_i hc
      obtain ⟨hne, hv, hl, rfl⟩ := hc
      rw [retVals_ints]
      have hne2 : (vs.map fun e => Value.int (e.eval ρ)).isEmpty = false := by
        cases vs with
        | nil => exact absurd rfl hv
        | cons _ _ => rfl
      simp only [internalCallFinish, hne2, Bool.false_eq_true, ↓reduceIte, coerceReturnBindingsRef,
        coerceRef_ints ρ rt1 fn.returns vs hr hl]
      exact callAssignI_ok hrel h1 hne h
    · simp at h
  | .reverted rt1 err, .reverted p, c, h1, h => by
    simp only [callLeafI, Option.some.injEq] at h
    subst h
    exact ⟨.reverted rt1 err, rfl, h1⟩
  | .reverted rt1 err, .raised out, c, h1, h => by
    simp only [callLeafI, Option.some.injEq] at h
    subst h
    exact ⟨.reverted rt1 err, rfl, h1⟩
  | .normal _, .normal _, _, _, h => by simp [callLeafI] at h
  | .normal _, .returned _ _ _, _, h1, _ | .normal _, .reverted _, _, h1, _
  | .returned _ _, .normal _, _, h1, _ | .returned _ _, .reverted _, _, h1, _
  | .reverted _ _, .normal _, _, h1, _ | .reverted _ _, .returned _ _ _, _, h1, _
  | .normal _, .raised _, _, h1, _ | .returned _ _, .raised _, _, h1, _
  | .broke _, _, _, h1, _ | .continued _, _, _, h1, _ | .selfdestructed _, _, _, h1, _ => by
    first | (cases h1) | (rename_i l; cases l <;> cases h1) | skip

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' → l'.length = l.length
  | [], l', h => by simp at h; subst h; rfl
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, l'', hl, rfl⟩ := h
    simp [mapM_length hl]

theorem eval_callI (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat)
    (ih : ∀ s S b, eraseStmt E n s S = some b → ∀ rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.eval n E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ))
    {targets : List String} {callee : String} {args : List Expr} {fn : InternalFunction}
    {vs : List WExpr} {b0 b : Br}
    (hfn : E.tbl.lookup? callee = some fn) (hp : fn.params.all intDecl = true)
    (hr : fn.returns.all intDecl = true) (hl : args.length = fn.params.length)
    (hvs : args.mapM (eraseIntExpr S) = some vs)
    (hb0 : eraseStmt E n fn.body
      { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller,
        tags := intTags fn, mem := S.mem, next := S.next } = some b0)
    (hb1 : b0.bindLeaf (callLeafI fn targets S) = some b) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.internalCall targets callee args) = .done (.ok r) ∧
      LeafRel ρ E ctx r (b.eval ρ) := by
  have hvl : vs.length = fn.params.length := by
    rw [← hl]; exact mapM_length hvs
  have hev := eval_refArgs_int ρ E ctx rt S hrel hvs
  rw [Stmt.eval]
  simp only [hev, caught_done_ok, bind_done_ok, hfn, internalCallEnter?,
    initialFrame_ints ρ fn vs hp hr hvl]
  have hctx : ({ ctx with checked := true } : Context) = ctx := by
    rw [show true = ctx.checked from hrel.checked.symm]
  have hrel0 : StmtRel ρ E ctx { rt with locals := [frameOfT ρ (intTags fn) (callFrame fn vs)] }
      { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller,
        tags := intTags fn, mem := S.mem, next := S.next } :=
    { hrel with frames := rfl }
  obtain ⟨r0, hr0, hl0⟩ := ih fn.body _ b0 hb0 _ hrel0
  rw [hctx, hr0, bind_done_ok]
  obtain ⟨c, hc, hce⟩ := Br.bindLeaf_eval ρ hb1
  rw [hce]
  exact finish_callI hrel hr r0 _ c hl0 hc

theorem lookup_constTags (x : String) (c : Tag) : ∀ (L : List BindingDecl),
    (L.map fun b => (b.name, c)).lookup x = if x ∈ L.map (·.name) then some c else none
  | [] => by simp
  | b :: L => by
    simp only [List.map_cons, List.lookup_cons, List.mem_cons, lookup_constTags x c L]
    by_cases h : x = b.name
    · subst h; simp
    · have : (x == b.name) = false := by simpa using h
      simp [this, h]

theorem refTags_get_ret {fn : InternalFunction} {x : String} (h : x ∈ fn.returns.map (·.name)) :
    (refTags fn).get x = .sref uninitializedStorageReturnTarget := by
  rw [Tags.get, refTags, lookup_constTags, if_pos h]
  rfl

theorem refTags_get_param {fn : InternalFunction} {x : String} (h : x ∉ fn.returns.map (·.name)) :
    (refTags fn).get x = .word := by
  rw [Tags.get, refTags, lookup_constTags, if_neg h]
  rfl

theorem refCallOk_spec {fn : InternalFunction} {args : List Expr} (h : refCallOk fn args = true) :
    fn.returns.all (·.isStorageRef) = true ∧
      (∀ p ∈ fn.params, p.name ∉ fn.returns.map (·.name)) ∧ args.length = fn.params.length := by
  simp only [refCallOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hr, -⟩, hd⟩, hl⟩ := h
  refine ⟨hr, ?_, hl⟩
  intro p hp' hm
  have := List.all_eq_true.mp hd p hp'
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
  obtain ⟨r, hr', hre⟩ := List.mem_map.mp hm
  exact this r hr' hre

theorem initialFrame_refs (ρ : Val) {K : Facts} (hK : K.Hold ρ) (fn : InternalFunction)
    (vs : List WExpr)
    (hp : wbArgsOk K fn.params vs = true) (hr : fn.returns.all (·.isStorageRef) = true)
    (hd : ∀ p ∈ fn.params, p.name ∉ fn.returns.map (·.name)) :
    fn.initialFrame? (vs.map fun e => .word (e.eval ρ)) =
      some (frameOfT ρ (refTags fn) (callFrame fn vs)) := by
  have hdef : fn.returnDefaultBindings =
      fn.returns.map fun r => (r.name, Value.storageRef uninitializedStorageReturnTarget) := by
    simp only [InternalFunction.returnDefaultBindings]
    apply List.map_congr_left
    intro r hrm
    have := List.all_eq_true.mp hr r hrm
    simp [BindingDecl.defaultBinding, this]
  simp only [InternalFunction.initialFrame?, bindArgsRef_wb ρ hK fn.params vs hp, hdef, callFrame,
    frameOfT, List.map_append, List.map_map, Option.some.injEq]
  congr 1
  · apply List.map_congr_left
    intro q hq
    have hm := (List.of_mem_zip hq).1
    simp [refTags_get_param (hd q.1 hm), Tag.val]
  · apply List.map_congr_left
    intro r hrm
    simp [refTags_get_ret (List.mem_map_of_mem hrm), Tag.val]

theorem lookup_ptrV {ρ : Val} {rt : Runtime} {S : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {x : String} {v : PtrV}
    (h : S.ptrV? x = some v) : rt.lookupLocal? x = some v.val := by
  unfold SymState.ptrV? at h
  split at h
  · rename_i t ht
    simp only [Option.some.injEq] at h
    subst h
    exact lookup_ref hfr ht
  · obtain ⟨⟨n, m⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact lookup_ptr hfr hp

theorem collectRef_refs (ρ : Val) (rt : Runtime) (S : SymState)
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) : ∀ (rs : List BindingDecl) (ts : List PtrV),
    rs.mapM (fun r => S.ptrV? r.name) = some ts →
    collectReturnBindingsRef.collect rt rs = .ok (ts.map PtrV.val)
  | [], ts, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | r :: rs, ts, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, ts', hts', rfl⟩ := h
    have hl : rt.lookupLocal? r.name = some t.val := lookup_ptrV hfr ht
    cases t <;>
    simp [collectReturnBindingsRef.collect, hl, collectRef_refs ρ rt S hfr rs ts' hts', bind,
      Except.bind, pure, Except.pure, PtrV.val]

/-- Pointing a local to a struct pointer, as SolidCore re-points it. -/
theorem setPtr_spec {ρ : Val} {rt : Runtime} {S S' : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {p : String} {n m : Nat}
    (hm : m < wordSize) (hne : m ≠ 0) (h : setPtr S p n m = some S') :
    rt.assignStorageRefValue? p (.storageSlotRef m (ptrLayout n)) =
        some { rt with locals := S'.scopes.map (frameOfT ρ S'.tags) } ∧
      S' = { S with scopes := S'.scopes, tags := S'.tags } := by
  have hval : (Tag.sptr n).val ((WExpr.lit m).eval ρ) = .storageSlotRef m (ptrLayout n) := by
    simp [Tag.val, WExpr.eval, Nat.mod_eq_of_lt hm, hne]
  unfold setPtr at h
  split at h
  · rename_i htag
    obtain ⟨sc, hsc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨old, hold⟩ := Scopes.get?_of_set hsc
    have hl : rt.lookupLocal? p = some ((Tag.sptr n).val (old.eval ρ)) := by
      simp [Runtime.lookupLocal?, hfr, envT_lookup, hold, htag]
    have ha := envT_assignG ρ S.tags p (.lit m) S.scopes
    rw [htag, hval, hsc] at ha
    refine ⟨?_, rfl⟩
    by_cases h0 : old.eval ρ = 0
    · simp only [Tag.val, h0, ↓reduceIte] at hl
      simp [Runtime.assignStorageRefValue?, hl, hfr, ha]
    · simp only [Tag.val, h0, ↓reduceIte] at hl
      simp [Runtime.assignStorageRefValue?, hl, hfr, ha]
  · split at h
    · rename_i _ hc
      obtain ⟨hsome, hocc⟩ := hc
      obtain ⟨sc, hsc, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp hsome
      have hl := lookup_ref hfr ht0
      have ha := envT_set_retag ρ S.tags p (.sptr n) (.lit m) S.scopes sc hocc hsc
      rw [hval] at ha
      refine ⟨?_, rfl⟩
      simp [Runtime.assignStorageRefValue?, hl, hfr, ha]
    · simp at h

theorem setPtrV_spec {ρ : Val} {rt : Runtime} {S S' : SymState}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) {x : String} {v : PtrV}
    (hv : ∀ n m, v = .slot n m → m < wordSize ∧ m ≠ 0) (h : setPtrV S x v = some S') :
    rt.assignStorageRefValue? x v.val = some { rt with locals := S'.scopes.map (frameOfT ρ S'.tags) } ∧
      S' = { S with scopes := S'.scopes, tags := S'.tags } := by
  cases v with
  | whole t =>
    simp only [setPtrV] at h
    split at h
    · rename_i hc
      obtain ⟨hsome, hocc⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp hsome
      have hp := lookup_ref hfr ht0
      have hassign : LocalEnv.assign? rt.locals x (.storageRef t) =
          some (S.scopes.map (frameOfT ρ ((x, .sref t) :: S.tags))) := by
        rw [hfr]
        exact envT_assign_retag ρ S.tags x t S.scopes hocc
      exact ⟨by simp [Runtime.assignStorageRefValue?, hp, hassign, PtrV.val], rfl⟩
    · simp at h
  | slot n m =>
    obtain ⟨hm, hne⟩ := hv n m rfl
    exact setPtr_spec hfr hm hne h

theorem ptrV?_ok {S : SymState} {x : String} {v : PtrV} (h : S.ptrV? x = some v) :
    ∀ n m, v = .slot n m → m < wordSize ∧ m ≠ 0 := by
  intro n m hv
  subst hv
  unfold SymState.ptrV? at h
  split at h
  · simp at h
  · obtain ⟨⟨n', m'⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
    simp only [PtrV.slot.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨-, hlt, hne, -⟩ := ptr?_spec hp
    exact ⟨hlt, hne⟩

theorem mapM_ptrV_ok {S : SymState} : ∀ {rs : List BindingDecl} {ts : List PtrV},
    rs.mapM (fun r => S.ptrV? r.name) = some ts → ∀ v ∈ ts, ∀ n m, v = .slot n m → m < wordSize ∧ m ≠ 0
  | [], ts, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | r :: rs, ts, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, ts', hts', rfl⟩ := h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ptrV?_ok ht
    · exact mapM_ptrV_ok hts' v hv

theorem retagMany_spec : ∀ {S S' : SymState} {xs : List String} {ts : List PtrV},
    retagMany S xs ts = some S' → S' = { S with scopes := S'.scopes, tags := S'.tags }
  | S, S', [], [], h => by
    simp only [retagMany, Option.some.injEq] at h
    subst h; rfl
  | S, S', x :: xs, v :: vs, h => by
    simp only [retagMany, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S1, h1, h2⟩ := h
    have e2 := retagMany_spec h2
    have e1 : S1 = { S with scopes := S1.scopes, tags := S1.tags } := by
      cases v with
      | whole t =>
        simp only [setPtrV] at h1
        split at h1
        · simp only [Option.some.injEq] at h1; subst h1; rfl
        · simp at h1
      | slot n m =>
        simp only [setPtrV, setPtr] at h1
        split at h1
        · obtain ⟨sc, -, rfl⟩ := Option.map_eq_some_iff.mp h1; rfl
        · split at h1
          · obtain ⟨sc, -, rfl⟩ := Option.map_eq_some_iff.mp h1; rfl
          · simp at h1
    rw [e2, e1]
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp [retagMany] at h

theorem assignMany_refs {ρ : Val} : ∀ (xs : List String) (ts : List PtrV) (S S' : SymState)
    (rt : Runtime), rt.locals = S.scopes.map (frameOfT ρ S.tags) →
    (∀ v ∈ ts, ∀ n m, v = .slot n m → m < wordSize ∧ m ≠ 0) → retagMany S xs ts = some S' →
    rt.assignNamedValuesRef? xs (ts.map PtrV.val) =
      some { rt with locals := S'.scopes.map (frameOfT ρ S'.tags) }
  | [], [], S, S', rt, hfr, _, h => by
    simp only [retagMany, Option.some.injEq] at h
    subst h
    rw [← hfr]
    rfl
  | x :: xs, v :: vs, S, S', rt, hfr, hok, h => by
    simp only [retagMany, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S1, h1, h2⟩ := h
    obtain ⟨ha, -⟩ := setPtrV_spec hfr (hok v List.mem_cons_self) h1
    have ih := assignMany_refs xs vs S1 S' { rt with locals := S1.scopes.map (frameOfT ρ S1.tags) }
      rfl (fun w hw => hok w (List.mem_cons_of_mem _ hw)) h2
    have hra : rt.assignLocalRefAware? x v.val = rt.assignStorageRefValue? x v.val := by
      cases v <;> rfl
    simp only [List.map_cons, Runtime.assignNamedValuesRef?, hra, ha]
    exact ih
  | [], _ :: _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => by simp [retagMany] at h

theorem finish_callR {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) {fn : InternalFunction} {targets : List String} :
    ∀ (rc : Result) (l : Leaf) (c : Br), LeafRel ρ E ctx rc l → callLeafR fn targets S l = some c →
      ∃ r, internalCallFinish fn targets rt.locals rc = .done (.ok r) ∧ LeafRel ρ E ctx r (c.eval ρ)
  | .normal rt1, .normal S1, c, h1, h => by
    simp only [LeafRel] at h1
    simp only [callLeafR, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ts, hts, h⟩ := h
    have hcol := collectRef_refs ρ rt1 S1 h1.frames fn.returns ts hts
    simp only [internalCallFinish, collectReturnBindingsRef, hcol]
    split at h
    · rename_i hnil
      subst hnil
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, { h1 with frames := hrel.frames, sender := hrel.sender }⟩
    · rename_i hne
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨S', hS', rfl⟩ := h
      have hS'eq := retagMany_spec hS'
      have ha := assignMany_refs targets ts S S' { rt1 with locals := rt.locals } hrel.frames
        (mapM_ptrV_ok hts) hS'
      have hne' : targets.isEmpty = false := by
        cases targets with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      refine ⟨.normal { rt1 with locals := S'.scopes.map (frameOfT ρ S'.tags) }, ?_, ?_⟩
      · simp only [internalCallAssign, hne', Bool.false_eq_true, ↓reduceIte, ha]
        rfl
      · rw [hS'eq]
        exact { h1 with frames := rfl, sender := hrel.sender }
  | .reverted rt1 err, .reverted p, c, h1, h => by
    simp only [callLeafR, Option.some.injEq] at h
    subst h
    exact ⟨.reverted rt1 err, rfl, h1⟩
  | .reverted rt1 err, .raised out, c, h1, h => by
    simp only [callLeafR, Option.some.injEq] at h
    subst h
    exact ⟨.reverted rt1 err, rfl, h1⟩
  | .returned rt1 rvals, .returned S1 vs ts, c, h1, h => by
    obtain ⟨h1, rfl⟩ := h1
    simp only [callLeafR] at h
    split at h
    case isFalse => simp at h
    rename_i hv
    subst hv
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ts', hts, h⟩ := h
    have hcol := collectRef_refs ρ rt1 S1 h1.frames fn.returns ts' hts
    simp only [internalCallFinish, retVals_nil_vals, List.isEmpty_nil, ↓reduceIte,
      collectReturnBindingsRef, hcol]
    split at h
    · rename_i hnil
      subst hnil
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, { h1 with frames := hrel.frames, sender := hrel.sender }⟩
    · rename_i hne
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨S', hS', rfl⟩ := h
      have hS'eq := retagMany_spec hS'
      have ha := assignMany_refs targets ts' S S' { rt1 with locals := rt.locals } hrel.frames
        (mapM_ptrV_ok hts) hS'
      have hne' : targets.isEmpty = false := by
        cases targets with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      refine ⟨.normal { rt1 with locals := S'.scopes.map (frameOfT ρ S'.tags) }, ?_, ?_⟩
      · simp only [internalCallAssign, hne', Bool.false_eq_true, ↓reduceIte, ha]
        rfl
      · rw [hS'eq]
        exact { h1 with frames := rfl, sender := hrel.sender }
  | .normal _, .returned _ _ _, _, h1, _ | .normal _, .reverted _, _, h1, _
  | .returned _ _, .normal _, _, h1, _ | .returned _ _, .reverted _, _, h1, _
  | .reverted _ _, .normal _, _, h1, _ | .reverted _ _, .returned _ _ _, _, h1, _
  | .normal _, .raised _, _, h1, _ | .returned _ _, .raised _, _, h1, _
  | .broke _, _, _, h1, _ | .continued _, _, _, h1, _ | .selfdestructed _, _, _, h1, _ => by
    first | (cases h1) | (rename_i l; cases l <;> cases h1) | skip

theorem eval_callR (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat)
    (ih : ∀ s S b, eraseStmt E n s S = some b → ∀ rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.eval n E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ))
    {targets : List String} {callee : String} {args : List Expr} {fn : InternalFunction}
    {gs vs : List WExpr} {b0 b : Br}
    (hfn : E.tbl.lookup? callee = some fn) (hok : refCallOk fn args = true)
    (hargs : eraseExprs E.fields S args = some (gs, vs))
    (hwb : wbArgsOk E.facts fn.params vs = true)
    (hb0 : eraseStmt E n fn.body
      { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller,
        tags := refTags fn, mem := S.mem, next := S.next } = some b0)
    (hb1 : b0.bindLeaf (callLeafR fn targets S) = some b) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.internalCall targets callee args) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((guards gs b).eval ρ) := by
  obtain ⟨hr, hd, _⟩ := refCallOk_spec hok
  have hev := eval_refArgs ρ E.fields ctx rt S hrel.expr hargs
  rw [Stmt.eval]
  simp only [hev]
  rw [guards_eval]
  guard_cases hg : gs.any (fun g => g.eval ρ != 0)
  simp only [caught_done_ok, bind_done_ok, hfn, internalCallEnter?,
    initialFrame_refs ρ hrel.facts fn vs hwb hr hd]
  have hctx : ({ ctx with checked := true } : Context) = ctx := by
    rw [show true = ctx.checked from hrel.checked.symm]
  have hrel0 : StmtRel ρ E ctx { rt with locals := [frameOfT ρ (refTags fn) (callFrame fn vs)] }
      { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller,
        tags := refTags fn, mem := S.mem, next := S.next } :=
    { hrel with frames := rfl }
  obtain ⟨r0, hr0, hl0⟩ := ih fn.body _ b0 hb0 _ hrel0
  rw [hctx, hr0, bind_done_ok]
  obtain ⟨c, hc, hce⟩ := Br.bindLeaf_eval ρ hb1
  rw [hce]
  exact finish_callR hrel r0 _ c hl0 hc

/-- What SolidCore evaluates the arguments of a call with memory array parameters to: each word
argument's word and each memory array argument's reference, after the words' checks, left to
right. -/
theorem eval_argsM (ρ : Val) (fields : List StorageField) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : ExprRel ρ fields ctx rt S) :
    ∀ (ps : List BindingDecl) (es : List Expr) (gs vs : List WExpr) (fuel : Nat),
    eraseArgsM fields S ps es = some (gs, vs) → es.length < fuel →
    Expr.evalRefArgListFuel fuel ctx rt es =
      if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ gs))))
      else .done (.ok ((ps.zip vs).map (fun q => (ptag q.1).val (q.2.eval ρ)), rt))
  | [], [], gs, vs, fuel, h, hf => by
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [eraseArgsM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Expr.evalRefArgListFuel, pure, EvmCompiler.Simulation.Interaction.pure]
  | p :: ps, e :: es, gs, vs, fuel, h, hf => by
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [eraseArgsM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨g, v⟩, he, ⟨gs', vs'⟩, hes, rfl, rfl⟩ := h
    have ih := eval_argsM ρ fields ctx rt S hrel ps es gs' vs' n hes (by simp at hf; omega)
    have hstep : Expr.evalRefArg ctx rt e =
        if g.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic (failCode ρ g))))
        else .done (.ok ((ptag p).val (v.eval ρ), rt)) := by
      unfold eraseArgM at he
      by_cases hm : memDecl p = true
      · simp only [hm, ↓reduceIte] at he
        cases e with
        | var a =>
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
          obtain ⟨id, hid, rfl, rfl⟩ := he
          have hl := hrel.mrefs a id hid
          have hlt := mref?_lt hid
          simp [Expr.evalRefArg, Runtime.lookupStorageBase?, Runtime.lookupMemoryRef?, hl, ptag, hm,
            Tag.val, WExpr.eval, Nat.mod_eq_of_lt hlt, pure, EvmCompiler.Simulation.Interaction.pure]
        | _ => simp at he
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at he
        have hev : Expr.evalRefArg ctx rt e = exprResult ρ g v rt := by
          unfold Expr.evalRefArg
          split
          · simp only [(var_refs hrel he).1, (var_refs hrel he).2]; exact eval_eq ρ fields ctx rt S hrel he
          · exact eval_eq ρ fields ctx rt S hrel he
        rw [hev]
        simp [exprResult, ptag, hm, Tag.val]
    rw [Expr.evalRefArgListFuel]
    simp only [hstep]
    by_cases hg : g.any (fun g => g.eval ρ != 0) = true
    · simp [hg, any_append, failCode_append, bind, EvmCompiler.Simulation.Interaction.bind]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, bind_done_ok, ih]
      by_cases hg' : gs'.any (fun g => g.eval ρ != 0) = true
      · simp [hg, hg', any_append, failCode_append, bind, EvmCompiler.Simulation.Interaction.bind]
      · simp [hg, hg', any_append, bind, EvmCompiler.Simulation.Interaction.bind, pure,
          EvmCompiler.Simulation.Interaction.pure]
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => by simp [eraseArgsM] at h

theorem length_lt_listEvalFuel : ∀ es : List Expr, es.length < Expr.listEvalFuel es
  | [] => by simp [Expr.listEvalFuel]
  | e :: es => by
    have := length_lt_listEvalFuel es
    simp only [Expr.listEvalFuel, List.length_cons]
    omega

theorem eraseArgsM_length {fields : List StorageField} {S : SymState} :
    ∀ {ps : List BindingDecl} {es : List Expr} {gs vs : List WExpr},
    eraseArgsM fields S ps es = some (gs, vs) → vs.length = ps.length ∧ es.length = ps.length
  | [], [], _, _, h => by simp only [eraseArgsM, Option.some.injEq, Prod.mk.injEq] at h; simp [h.2]
  | p :: ps, e :: es, gs, vs, h => by
    simp only [eraseArgsM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨g, v⟩, _, ⟨gs', vs'⟩, hes, rfl, rfl⟩ := h
    have := eraseArgsM_length hes
    simp [this.1, this.2]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [eraseArgsM] at h

theorem bindArgsRef_tags (ρ : Val) : ∀ (ps : List BindingDecl) (vs : List WExpr),
    ps.all (fun p => wordDecl p || memDecl p) = true → vs.length = ps.length →
    BindingDecl.bindArgsRef? ps ((ps.zip vs).map fun q => (ptag q.1).val (q.2.eval ρ)) =
      some ((ps.zip vs).map fun q => (q.1.name, (ptag q.1).val (q.2.eval ρ)))
  | [], [], _, _ => rfl
  | p :: ps, v :: vs, hp, hl => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hp
    have ih := bindArgsRef_tags ρ ps vs hp.2 (by simpa using hl)
    have hh : BindingDecl.bindArgRef? p ((ptag p).val (v.eval ρ)) =
        some (p.name, (ptag p).val (v.eval ρ)) := by
      by_cases hm : memDecl p = true
      · have hpt : ptag p = .mref := by simp [ptag, hm]
        rw [hpt]
        rfl
      · have hw : wordDecl p = true := by rcases hp.1 with h | h; exact h; exact absurd h hm
        have hpt : ptag p = .word := by simp [ptag, hm]
        rw [hpt]
        simp [BindingDecl.bindArgRef?, BindingDecl.bindArg?, Tag.val, (wordDecl_spec hw _).1]
    simp only [List.zip_cons_cons, List.map_cons, BindingDecl.bindArgsRef?, hh, ih, bind,
      Option.bind]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem memTags_get {fn : InternalFunction} {b : BindingDecl}
    (h : memDecl b || !((fn.params.filter memDecl).map (·.name)).contains b.name)
    (hm : memDecl b = true → b ∈ fn.params) :
    (memTags fn).get b.name = ptag b := by
  rw [Tags.get, memTags, lookup_constTags]
  by_cases hmb : memDecl b = true
  · have hmem : b.name ∈ (fn.params.filter memDecl).map (·.name) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hm hmb, hmb⟩)
    simp [hmem, ptag, hmb]
  · have hn : b.name ∉ (fn.params.filter memDecl).map (·.name) := by
      simp only [hmb, Bool.false_or, Bool.not_eq_true'] at h
      intro hc
      have := List.contains_iff_mem.mpr hc
      simp_all
    simp [hn, ptag, hmb]

theorem initialFrame_memcall (ρ : Val) (fn : InternalFunction) (vs : List WExpr) {args : List Expr}
    (hok : memCallOk fn args = true) (hl : vs.length = fn.params.length) :
    fn.initialFrame? ((fn.params.zip vs).map fun q => (ptag q.1).val (q.2.eval ρ)) =
      some (frameOfT ρ (memTags fn) (callFrame fn vs)) := by
  simp only [memCallOk, Bool.and_eq_true, beq_iff_eq, List.all_append] at hok
  obtain ⟨⟨⟨hp, hr⟩, hpn, hrn⟩, -⟩ := hok
  have hd : fn.returnDefaultBindings = fn.returns.map fun r => (r.name, Value.word 0) := by
    simp only [InternalFunction.returnDefaultBindings]
    apply List.map_congr_left
    intro r hrm
    exact (wordDecl_spec (List.all_eq_true.mp hr r hrm) 0).2
  simp only [InternalFunction.initialFrame?, bindArgsRef_tags ρ fn.params vs hp hl, hd, callFrame,
    frameOfT, List.map_append, List.map_map, Option.some.injEq]
  congr 1
  · apply List.map_congr_left
    intro q hq
    have hm := (List.of_mem_zip hq).1
    have hg := memTags_get (fn := fn) (b := q.1) (List.all_eq_true.mp hpn q.1 hm) (fun _ => hm)
    simp [Function.comp_def, hg]
  · apply List.map_congr_left
    intro r hrm
    have hw := List.all_eq_true.mp hr r hrm
    have hnm : memDecl r = false := by
      simp only [wordDecl, Bool.and_eq_true, Bool.not_eq_true'] at hw
      cases hty : r.ty <;> simp_all [memDecl, fixedWords?, wordTy, tup1Ty]
    have hg := memTags_get (fn := fn) (b := r) (List.all_eq_true.mp hrn r hrm) (by simp [hnm])
    simp [Function.comp_def, hg, ptag, hnm, Tag.val, WExpr.eval]

theorem eval_callM (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat)
    (ih : ∀ s S b, eraseStmt E n s S = some b → ∀ rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.eval n E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ))
    {targets : List String} {callee : String} {args : List Expr} {fn : InternalFunction}
    {gs vs : List WExpr} {b0 b : Br}
    (hfn : E.tbl.lookup? callee = some fn) (hok : memCallOk fn args = true)
    (hargs : eraseArgsM E.fields S fn.params args = some (gs, vs))
    (hb0 : eraseStmt E n fn.body
      { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller,
        tags := memTags fn, mem := S.mem, next := S.next } = some b0)
    (hb1 : b0.bindLeaf (callLeaf fn targets S) = some b) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.internalCall targets callee args) = .done (.ok r) ∧
      LeafRel ρ E ctx r ((guards gs b).eval ρ) := by
  have hr : fn.returns.all wordDecl = true := by
    simp only [memCallOk, Bool.and_eq_true] at hok; exact hok.1.1.2
  obtain ⟨hvl, hel⟩ := eraseArgsM_length hargs
  have hev := eval_argsM ρ E.fields ctx rt S hrel.expr fn.params args gs vs _ hargs
    (length_lt_listEvalFuel args)
  rw [Stmt.eval]
  simp only [Expr.evalRefArgList, hev]
  rw [guards_eval]
  guard_cases hg : gs.any (fun g => g.eval ρ != 0)
  simp only [caught_done_ok, bind_done_ok, hfn, internalCallEnter?,
    initialFrame_memcall ρ fn vs hok hvl]
  have hctx : ({ ctx with checked := true } : Context) = ctx := by
    rw [show true = ctx.checked from hrel.checked.symm]
  have hrel0 : StmtRel ρ E ctx { rt with locals := [frameOfT ρ (memTags fn) (callFrame fn vs)] }
      { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller,
        tags := memTags fn, mem := S.mem, next := S.next } :=
    { hrel with frames := rfl }
  obtain ⟨r0, hr0, hl0⟩ := ih fn.body _ b0 hb0 _ hrel0
  rw [hctx, hr0, bind_done_ok]
  obtain ⟨c, hc, hce⟩ := Br.bindLeaf_eval ρ hb1
  rw [hce]
  exact finish_call hrel hr r0 _ c hl0 hc

theorem intCleanup_false_int (w b : Nat) (hw : w < wordSize) (hb0 : 0 < b) (hb : b ≤ 256) :
    intCleanup? false b (.int w) = intCast? b (.int w) := by
  have hn : SolidCore.Solidity.Shared.norm w = w := norm_lt hw
  have hb' : (0 < b && b ≤ 256) = true := by simp; omega
  simp only [intCleanup?, Value.forceAbiLazy, Value.asStorageWord?, hn, hb', ↓reduceIte, bind,
    Except.bind, Bool.false_and, Bool.false_eq_true]

theorem intCast_lt_word (w b : Nat) (hw : w < wordSize) (hb : 0 < b ∧ b < 256) :
    intCast? b (.word w) = .ok (.int (sextNat b w)) := by
  have h1 : intCast? b (.word w) = intCast? b (.int w) := by
    simp only [intCast?, Value.forceAbiLazy, Value.asStorageWord?, bind, Except.bind]
  rw [h1, intCast_lt w b hw hb]

theorem apply_sadd_unchecked (a b : Nat) :
    BinaryOp.apply false .add (.int a) (.int b) = .ok (.int ((a + b) % wordSize)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applySignedWord, checkedSignedAdd,
    checkedSignedWord, addWord_eq, bind, Except.bind, Functor.map, Except.map]

theorem eval_wrapReadI (ρ : Val) (ctx : Context) (rt : Runtime) (S : SymState)
    (hchk : ctx.checked = false) (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) :
    ∀ (e : Expr) (w : WExpr) (fuel : Nat), wrapReadI S e = some w → Expr.orderFuel e < fuel →
      Expr.evalFuel fuel ctx rt e = .done (.ok (.int (w.eval ρ), rt)) := by
  intro e w fuel h hf
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  unfold wrapReadI at h
  split at h
  · rename_i m
    simp only [Option.some.injEq] at h
    subst h
    simp [Expr.evalFuel, WExpr.eval, normWord, SolidCore.Solidity.Shared.norm, modulus_eq]
    rfl
  · rename_i x
    split at h
    · rename_i ht
      have hl : rt.lookupLocal? x = some (.int (w.eval ρ)) := by
        simp [Runtime.lookupLocal?, hfr, envT_lookup, h, ht, Tag.val]
      simp [Expr.evalFuel, Runtime.lookupStorageBase?, hl, Runtime.derefMemoryValue]
      rfl
    · simp at h
  · rename_i b e'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v0, h0, h⟩ := h
    have ih := eval_wrapReadI ρ ctx rt S hchk hfr e' v0 n h0 (by simp [Expr.orderFuel] at hf; omega)
    have hv0 := v0.eval_lt ρ
    by_cases hb : b = 256
    · subst hb
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Expr.evalFuel, ih, hchk]
      simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
        MonadLift.monadLift, intCleanup_false_int _ _ hv0 (by decide) le_rfl, intCast_256 _ hv0,
        SolI.ofExcept]
      rfl
    · by_cases hb2 : 0 < b ∧ b < 256
      · simp only [hb, hb2, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Expr.evalFuel, ih, hchk]
        simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
          MonadLift.monadLift, intCleanup_false_int _ _ hv0 hb2.1 (by omega), intCast_lt _ _ hv0 hb2,
          SolI.ofExcept, eval_sextCast ρ hb2]
        rfl
      · simp [hb, hb2] at h
  · rename_i b m
    split at h
    · rename_i hb2
      simp only [Option.some.injEq] at h
      subst h
      have hm : m % wordSize < wordSize := Nat.mod_lt _ (by decide)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [Expr.orderFuel] at hf; omega⟩
      simp only [Expr.evalFuel]
      simp [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
        SolI.ofExcept, normWord, SolidCore.Solidity.Shared.norm, modulus_eq, intCast_lt_word _ _ hm hb2,
        eval_sextCast ρ hb2, WExpr.eval, pure, EvmCompiler.Simulation.Interaction.pure]
      all_goals rfl
    · simp at h
  · rename_i l r
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨vl, hl, vr, hr, rfl⟩ := h
    have ihl := eval_wrapReadI ρ ctx rt S hchk hfr l vl n hl (by simp [Expr.orderFuel] at hf; omega)
    have ihr := eval_wrapReadI ρ ctx rt S hchk hfr r vr n hr (by simp [Expr.orderFuel] at hf; omega)
    simp only [Expr.evalFuel, ihr, ihl, hchk]
    simp [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
      SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure, apply_sadd_unchecked, ihl, ihr,
      WExpr.eval, BinOp.eval]
    all_goals rfl
  · simp at h

theorem eval_assignIntGen (ρ : Val) (tbl : FunctionTable) (ctx' : Context) (n : Nat) {rt : Runtime}
    {S : SymState} {x : String} {e : Expr} {v : WExpr} {L' : Scopes}
    (hfr : rt.locals = S.scopes.map (frameOfT ρ S.tags)) (hxi : S.tags.get x = .int)
    (hL : Scopes.set S.scopes x v = some L')
    (heval : Expr.eval ctx' rt e = .done (.ok (.int (v.eval ρ), rt)))
    (hvar : ∀ y, e ≠ .var y) (hst : ∀ m y i, e ≠ .storageRead m y i) :
    Stmt.eval (n + 1) tbl ctx' rt (.assign (.var x) e) =
      .done (.ok (.normal { rt with locals := L'.map (frameOfT ρ S.tags) })) := by
  obtain ⟨old, hold⟩ := Scopes.get?_of_set hL
  have hx : rt.lookupLocal? x = some (.int (old.eval ρ)) := by
    simp [Runtime.lookupLocal?, hfr, envT_lookup, hold, hxi, Tag.val]
  have hmem : rt.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hx]
  have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
  have hres : LValue.resolveWithRuntime (.var x) ctx' rt = .done (.ok (.local x, rt)) := by
    simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
      Expr.resolveLValueFuel, hbase, hx]
    rfl
  have hassign : rt.assignLocal? x (.int (v.eval ρ)) =
      some { rt with locals := L'.map (frameOfT ρ S.tags) } :=
    assignLocal_int hfr hxi hL
  rw [Stmt.eval]
  cases e
  case var y => exact absurd rfl (hvar y)
  case storageRead m y i => exact absurd rfl (hst m y i)
  all_goals
    simp only [LValue.wantsMemoryRefRhs, hmem, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, heval, caught_done_ok, bind_done_ok, hres, ResolvedLValue.write, hassign]
    try rfl

theorem eval_uncheckedI (ρ : Val) (E : EraseEnv) (ctx : Context) (k : Nat) (body : Stmt)
    (S : SymState) (b : Br) (h : eraseUncheckedI S body = some b) (rt : Runtime)
    (hrel : StmtRel ρ E ctx rt S) :
    ∃ r, Stmt.eval (k + 2) E.tbl { ctx with checked := false } rt body = .done (.ok r) ∧
      LeafRel ρ E ctx r (b.eval ρ) := by
  unfold eraseUncheckedI at h
  split at h
  case h_2 => simp at h
  rename_i x kk bb e0
  split at h
  case isFalse => simp at h
  rename_i hxi
  generalize he : Expr.castOp kk bb e0 = e at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨v, hv, L, hL, rfl⟩ := h
  have hrel' := hrel.pushScope
  have heval : Expr.eval { ctx with checked := false } rt.pushScope e =
      .done (.ok (.int (v.eval ρ), rt.pushScope)) :=
    eval_wrapReadI ρ _ rt.pushScope S.push rfl hrel'.frames e v _ hv (Nat.lt_succ_self _)
  have hvar : ∀ y, e ≠ .var y := by
    intro y hy; rw [← he] at hy; cases hy
  have hst : ∀ m y i, e ≠ .storageRead m y i := by
    intro m y i hy; rw [← he] at hy; cases hy
  have hr := eval_assignIntGen ρ E.tbl { ctx with checked := false } k (S := S.push) hrel'.frames
    hxi hL heval hvar hst
  refine ⟨.normal ({ rt.pushScope with locals := L.map (frameOfT ρ S.push.tags) }).popScope, ?_, ?_⟩
  · rw [Stmt.eval]
    simp only [Stmt.evalList]
    rw [hr, bind_done_ok]
    rfl
  · simp only [Br.mapS, Br.eval, Leaf.mapS, LeafRel]
    exact (show StmtRel ρ E ctx { rt.pushScope with locals := L.map (frameOfT ρ S.push.tags) }
      { S.push with scopes := L } from { hrel' with frames := rfl }).popScope

/-! ## Inline assembly: simulation -/

/-- What SolidCore's state of an inline assembly block holds of the erasure's: the statement
relation of its runtime, and the bytes of the scratch words the erasure knows. -/
structure YulRel (ρ : Val) (E : EraseEnv) (ctx : Context) (st : YulState) (S : SymState)
    (M : YMem) : Prop where
  rel : StmtRel ρ E ctx st.runtime S
  m0 : ∀ w, M.m0 = some w → ∀ i, i < 32 →
    st.scratch.lookup i = (wordToBytesBE 32 (w.eval ρ))[i]?
  m1 : ∀ w, M.m1 = some w → ∀ i, i < 32 →
    st.scratch.lookup (32 + i) = (wordToBytesBE 32 (w.eval ρ))[i]?

/-- The literal and slot references' words: what `yulConsts` gives. -/
structure YulConsts (fields : List StorageField) (refs : List Expr) (cs : List Word) : Prop where
  lit : ∀ (i n : Nat), refs[i]? = some (Expr.word n) → cs[i]? = some (n % wordSize)
  slot : ∀ (i : Nat) (x : String) (k : Nat), refs[i]? = some (Expr.storageSlot x) →
    yulSlotOf? fields x = some k → cs[i]? = some k

/-- SolidCore evaluates a state variable's slot to it. -/
theorem eval_storageSlot {ctx : Context} {rt : Runtime} {fields : List StorageField}
    (hf : ctx.storageFields = fields) {x : String} {k : Nat} (h : yulSlotOf? fields x = some k) :
    Expr.eval ctx rt (.storageSlot x) = .done (.ok (.word k, rt)) := by
  simp only [yulSlotOf?] at h
  split at h
  · rename_i f hfind
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      have hs : ctx.storageSlot? x = some f.slot := by
        simp [Context.storageSlot?, Context.storageField?, hf, hfind]
      simp only [Expr.eval, Expr.orderFuel]
      rw [Expr.evalFuel]
      simp only [hs]
      rfl
    · simp at h
  · simp at h

theorem wordModulus_eq : wordModulus = wordSize := rfl

theorem wordSize_pos : 0 < wordSize := Nat.two_pow_pos 256

theorem length_wordToBytesBE : ∀ (n v : Nat), (wordToBytesBE n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [wordToBytesBE, length_wordToBytesBE n]

theorem lookup_scratchWrite : ∀ (bs : List Byte) (o : Nat) (rest : List (Nat × Byte)) (j : Nat),
    (scratchWrite o bs rest).lookup j =
      if o ≤ j ∧ j < o + bs.length then bs[j - o]? else rest.lookup j
  | [], o, rest, j => by simp [scratchWrite]
  | b :: bs, o, rest, j => by
    simp only [scratchWrite, List.lookup, List.length_cons]
    by_cases hj : j = o
    · subst hj; simp
    · have hne : (j == o) = false := by simpa using hj
      simp only [hne, lookup_scratchWrite bs (o + 1) rest j]
      by_cases hr : o + 1 ≤ j ∧ j < o + 1 + bs.length
      · have h1 : o ≤ j ∧ j < o + (bs.length + 1) := by omega
        have h2 : j - o = (j - (o + 1)) + 1 := by omega
        simp [hr, h1, h2]
      · have h1 : ¬ (o ≤ j ∧ j < o + (bs.length + 1)) := by omega
        simp [hr, h1]

theorem scratchBytes_of (s : List (Nat × Byte)) : ∀ (bs : List Byte) (o : Nat),
    (∀ i, i < bs.length → s.lookup (o + i) = bs[i]?) → scratchBytes? s o bs.length = some bs
  | [], _, _ => rfl
  | b :: bs, o, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
    have ih := scratchBytes_of s bs (o + 1) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      rw [show o + (i + 1) = o + 1 + i by omega] at this
      simpa using this)
    simp [scratchBytes?, h0, ih]

theorem bytesToWord_wordToBytes32 {v : Nat} (hv : v < wordSize) :
    bytesToWordBE (wordToBytesBE 32 v) = v :=
  bytesToWord_wordToBytes hv

theorem yulOp2_eq {op : YOp} {o : BinOp} (h : yulBinOf op = some o) {a b : Nat}
    (ha : a < wordSize) (hb : b < wordSize) : yulOp2 op a b = o.eval a b % wordSize := by
  cases op <;> simp only [yulBinOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [yulOp2, BinOp.eval, wordModulus_eq, Nat.mod_mod]
  · split <;> simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]
  · split <;> simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]
  · split <;> simp
  · split <;> simp
  · split <;> simp
  · exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha)).symm
  · exact (Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)).symm
  · exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)).symm
  · split <;> simp
  · split
    · exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb)).symm
    · simp
  · split
    · exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))).symm
    · simp

theorem yulBinary_of {op : YOp} {o : BinOp} (h : yulBinOf op = some o) :
    yulBinary op = true ∧ op ≠ .keccak256 := by
  cases op <;> simp_all [yulBinOf, yulBinary]

theorem yulCall_un {ctx : Context} {st : YulState} {op : YOp} {o : UnOp} (h : yulUnOf op = some o)
    {a : Nat} (ha : a < wordSize) : yulCall ctx st op [a] = .ok (o.eval a % wordSize) := by
  cases op <;> simp only [yulUnOf, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · simp only [yulCall, yulOp1, UnOp.eval]
    split <;> simp
  · simp only [yulCall, yulOp1, UnOp.eval, wordModulus_eq]
    rw [Nat.mod_eq_of_lt (by have := wordSize_pos; omega)]

theorem yulEval_call_of (ctx : Context) (refs : List Expr) (cs : List Word) (st : YulState)
    (op : YOp) (args : List YExpr) (ws : List Word) (h : yulEvalArgs ctx refs cs st args = .ok ws) :
    yulEval ctx refs cs st (.call op args) = yulCall ctx st op ws := by
  simp only [yulEval, h]
  rfl

theorem yulEvalArgs_one (ctx : Context) (refs : List Expr) (cs : List Word) (st : YulState)
    (a : YExpr) {w : Word} (h : yulEval ctx refs cs st a = .ok w) :
    yulEvalArgs ctx refs cs st [a] = .ok [w] := by
  simp only [yulEvalArgs, h]
  rfl

theorem yulEvalArgs_two (ctx : Context) (refs : List Expr) (cs : List Word) (st : YulState)
    (a b : YExpr) {wa wb : Word} (ha : yulEval ctx refs cs st a = .ok wa)
    (hb : yulEval ctx refs cs st b = .ok wb) :
    yulEvalArgs ctx refs cs st [a, b] = .ok [wa, wb] := by
  simp only [yulEvalArgs, ha, hb]
  rfl

theorem yulEval_lit (ctx : Context) (refs : List Expr) (cs : List Word) (st : YulState) (n : Nat) :
    yulEval ctx refs cs st (.lit n) = .ok (n % wordSize) := by
  simp only [yulEval, wordModulus_eq]

theorem yulCall_mload {ctx : Context} {st : YulState} {o x : Nat} (ho : o + 32 ≤ 64)
    (hx : x < wordSize) (hw : ∀ i, i < 32 → st.scratch.lookup (o + i) = (wordToBytesBE 32 x)[i]?) :
    yulCall ctx st .mload [o] = .ok x := by
  have hr : st.readScratch? o 32 = some (wordToBytesBE 32 x) := by
    simp only [YulState.readScratch?, ho, ↓reduceIte]
    have := scratchBytes_of st.scratch (wordToBytesBE 32 x) o (fun i hi => by
      rw [length_wordToBytesBE] at hi; exact hw i hi)
    rwa [length_wordToBytesBE] at this
  simp only [yulCall, hr, bytesToWord_wordToBytes32 hx]

section YulCases

variable {ρ : Val} {E : EraseEnv} {ctx : Context} {refs : List Expr} {cs : List Word}
  {st : YulState} {S : SymState} {M : YMem} {rec : YExpr → Option WExpr}

theorem yulBin_erase
    (hrec : ∀ a va, rec a = some va → yulEval ctx refs cs st a = .ok (va.eval ρ))
    {op : YOp} {args : List YExpr} {v : WExpr} (h : yulBinErase rec op args = some v) :
    yulEval ctx refs cs st (.call op args) = .ok (v.eval ρ) := by
  match args, h with
  | [a, b], h =>
    simp only [yulBinErase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, ho, va, ha, vb, hb, rfl⟩ := h
    obtain ⟨hbin, hkec⟩ := yulBinary_of ho
    rw [yulEval_call_of _ _ _ _ _ _ _ (yulEvalArgs_two _ _ _ _ a b (hrec a va ha) (hrec b vb hb))]
    simp only [yulCall, hkec, ↓reduceIte, hbin]
    rw [yulOp2_eq ho (va.eval_lt ρ) (vb.eval_lt ρ)]
    rfl
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp [yulBinErase] at h

theorem yulUn_erase
    (hrec : ∀ a va, rec a = some va → yulEval ctx refs cs st a = .ok (va.eval ρ))
    {op : YOp} {args : List YExpr} {v : WExpr} (h : yulUnErase rec op args = some v) :
    yulEval ctx refs cs st (.call op args) = .ok (v.eval ρ) := by
  match args, h with
  | [a], h =>
    simp only [yulUnErase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, ho, va, ha, rfl⟩ := h
    rw [yulEval_call_of _ _ _ _ _ _ _ (yulEvalArgs_one _ _ _ _ a (hrec a va ha)),
      yulCall_un ho (va.eval_lt ρ)]
    rfl
  | [], h | _ :: _ :: _, h => simp [yulUnErase] at h

theorem yulMload_erase (hy : YulRel ρ E ctx st S M) {args : List YExpr} {v : WExpr}
    (h : yulMloadErase M args = some v) :
    yulEval ctx refs cs st (.call .mload args) = .ok (v.eval ρ) := by
  match args, h with
  | [.lit o], h =>
    simp only [yulMloadErase] at h
    split at h
    · rename_i ho
      subst ho
      rw [yulEval_call_of _ _ _ _ _ _ _ (yulEvalArgs_one _ _ _ _ _ (yulEval_lit ctx refs cs st 0))]
      exact yulCall_mload (by decide) (v.eval_lt ρ) (fun i hi => by simpa using hy.m0 v h i hi)
    · split at h
      · rename_i ho
        subst ho
        rw [yulEval_call_of _ _ _ _ _ _ _ (yulEvalArgs_one _ _ _ _ _ (yulEval_lit ctx refs cs st 32))]
        rw [Nat.mod_eq_of_lt (by decide : (32 : Nat) < wordSize)]
        exact yulCall_mload (by decide) (v.eval_lt ρ) (hy.m1 v h)
      · simp at h
  | [], h | [.var _], h | [.ext _], h | [.call _ _], h | _ :: _ :: _, h =>
    simp [yulMloadErase] at h

theorem yulKeccak_erase (hy : YulRel ρ E ctx st S M) {args : List YExpr} {v : WExpr}
    (h : yulKeccakErase M args = some v) :
    yulEval ctx refs cs st (.call .keccak256 args) = .ok (v.eval ρ) := by
  match args, h with
  | [.lit o, .lit l], h =>
    simp only [yulKeccakErase] at h
    split at h
    · rename_i hol
      obtain ⟨rfl, rfl⟩ := hol
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      have h0 := hy.m0 a ha
      have h1 := hy.m1 b hb
      have hr : st.readScratch? 0 64 =
          some (wordToBytesBE 32 (a.eval ρ) ++ wordToBytesBE 32 (b.eval ρ)) := by
        simp only [YulState.readScratch?, show 0 + 64 ≤ 64 by decide, ↓reduceIte]
        have := scratchBytes_of st.scratch
          (wordToBytesBE 32 (a.eval ρ) ++ wordToBytesBE 32 (b.eval ρ)) 0
          (fun i hi => by
            simp only [List.length_append, length_wordToBytesBE] at hi
            by_cases hi32 : i < 32
            · rw [List.getElem?_append_left (by rw [length_wordToBytesBE]; exact hi32)]
              simpa using h0 i hi32
            · rw [List.getElem?_append_right (by rw [length_wordToBytesBE]; omega),
                length_wordToBytesBE]
              have := h1 (i - 32) (by omega)
              rw [show 32 + (i - 32) = i by omega] at this
              simpa using this)
        rwa [List.length_append, length_wordToBytesBE, length_wordToBytesBE] at this
      have hkey : keccakWord (wordToBytesBE 32 (a.eval ρ) ++ wordToBytesBE 32 (b.eval ρ)) =
          (WExpr.hash a b).eval ρ := by
        simp only [WExpr.eval, hy.rel.hash]
        rw [Nat.mod_eq_of_lt (solHash_lt _ _)]
        rfl
      rw [yulEval_call_of _ _ _ _ _ _ _ (yulEvalArgs_two _ _ _ _ _ _
        (yulEval_lit ctx refs cs st 0) (yulEval_lit ctx refs cs st 64))]
      rw [Nat.mod_eq_of_lt (by decide : (64 : Nat) < wordSize), Nat.zero_mod]
      simp only [yulCall, ↓reduceIte, hr, hkey]
    · simp at h
  | [], h | [_], h | [.var _, _], h | [.ext _, _], h | [.call _ _, _], h
  | [.lit _, .var _], h | [.lit _, .ext _], h | [.lit _, .call _ _], h | _ :: _ :: _ :: _, h =>
    simp [yulKeccakErase] at h

theorem yulCaller_erase (hy : YulRel ρ E ctx st S M) {args : List YExpr} {v : WExpr}
    (h : yulCallerErase S args = some v) :
    yulEval ctx refs cs st (.call .caller args) = .ok (v.eval ρ) := by
  match args, h with
  | [], h =>
    simp only [yulCallerErase, Option.some.injEq] at h
    subst h
    rw [yulEval_call_of _ _ _ _ _ _ [] (by simp [yulEvalArgs])]
    simp [yulCall, hy.rel.sender, norm_lt (S.caller.eval_lt ρ)]
  | _ :: _, h => simp [yulCallerErase] at h

theorem yulSload_erase (hy : YulRel ρ E ctx st S M)
    (hrec : ∀ a va, rec a = some va → yulEval ctx refs cs st a = .ok (va.eval ρ))
    {args : List YExpr} {v : WExpr} (h : yulSloadErase S rec args = some v) :
    yulEval ctx refs cs st (.call .sload args) = .ok (v.eval ρ) := by
  match args, h with
  | [a], h =>
    simp only [yulSloadErase, Option.map_eq_some_iff] at h
    obtain ⟨va, ha, rfl⟩ := h
    have hlt := va.eval_lt ρ
    rw [yulEval_call_of _ _ _ _ _ _ _ (yulEvalArgs_one _ _ _ _ a (hrec a va ha))]
    simp only [yulCall, hy.rel.store _ hlt, ← Writes.eval_read hy.rel.ok va S.writes]
    rw [norm_lt (WExpr.eval_lt ρ _)]
  | [], h | _ :: _ :: _, h => simp [yulSloadErase] at h

end YulCases

/-- The literal references' words, as `yulConsts` computes them for a block whose references are
locals and literals. -/
theorem yulConsts_ok (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) : ∀ refs : List Expr, yulRefsOk E.fields refs = true →
    ∃ cs, yulConsts ctx rt refs = .done (.ok cs) ∧ YulConsts E.fields refs cs
  | [], _ => ⟨[], rfl, fun i n h => by simp at h, fun i x k h => by simp at h⟩
  | e :: rest, hok => by
    simp only [yulRefsOk, List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨cs, hcs, hlit⟩ := yulConsts_ok ρ E ctx rt S hrel rest hok.2
    have he : (∃ y, e = .var y) ∨ (∃ n, e = .word n) ∨
        (∃ x k, e = .storageSlot x ∧ yulSlotOf? E.fields x = some k) := by
      have := hok.1
      cases e <;> simp_all [Option.isSome_iff_exists]
    rcases he with ⟨y, rfl⟩ | ⟨n, rfl⟩ | ⟨x, k, rfl, hk⟩
    · refine ⟨0 :: cs, ?_, ?_, ?_⟩
      · simp only [yulConsts, hcs]
        rfl
      · intro i m h
        cases i with
        | zero => simp at h
        | succ i => simpa using hlit.lit i m (by simpa using h)
      · intro i z m h hz
        cases i with
        | zero => simp at h
        | succ i => simpa using hlit.slot i z m (by simpa using h) hz
    · have hev := eval_eq ρ E.fields ctx rt S hrel.expr (e := .word n) (gs := []) (v := .lit n)
        (by simp [eraseExpr])
      refine ⟨(n % wordSize) :: cs, ?_, ?_, ?_⟩
      · simp only [yulConsts, hev, exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte]
        simp only [WExpr.eval, bind, EvmCompiler.Simulation.Interaction.bind, SolI.ofExcept,
          Value.expectWord, norm_mod, Nat.mod_mod, hcs]
        rfl
      · intro i m h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Expr.word.injEq] at h
          subst h
          rfl
        | succ i => simpa using hlit.lit i m (by simpa using h)
      · intro i z m h hz
        cases i with
        | zero => simp at h
        | succ i => simpa using hlit.slot i z m (by simpa using h) hz
    · have hev := eval_storageSlot (rt := rt) hrel.fields hk
      have hkw : k < wordSize := by
        simp only [yulSlotOf?] at hk
        split at hk
        · split at hk
          · simp only [Option.some.injEq] at hk; subst hk; assumption
          · simp at hk
        · simp at hk
      refine ⟨k :: cs, ?_, ?_, ?_⟩
      · simp only [yulConsts, hev]
        simp only [bind, EvmCompiler.Simulation.Interaction.bind, SolI.ofExcept,
          Value.expectWord, norm_lt hkw, hcs]
        rfl
      · intro i m h
        cases i with
        | zero => simp at h
        | succ i => simpa using hlit.lit i m (by simpa using h)
      · intro i z m h hz
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Expr.storageSlot.injEq] at h
          subst h
          rw [hk] at hz
          simp only [Option.some.injEq] at hz
          subst hz
          rfl
        | succ i => simpa using hlit.slot i z m (by simpa using h) hz

theorem yulEval_erase (ρ : Val) (E : EraseEnv) (ctx : Context) (refs : List Expr) (cs : List Word)
    (st : YulState) (S : SymState) (M : YMem) (hy : YulRel ρ E ctx st S M)
    (hcs : YulConsts E.fields refs cs) :
    ∀ k e v, eraseYulExpr E.fields refs S M k e = some v →
      yulEval ctx refs cs st e = .ok (v.eval ρ) := by
  intro k
  induction k with
  | zero => intro e v h; simp [eraseYulExpr] at h
  | succ k ih =>
    intro e v h
    have hrel := hy.rel
    cases e with
    | lit n =>
      simp only [eraseYulExpr, Option.some.injEq] at h
      subst h
      rw [yulEval_lit]
      rfl
    | var x =>
      simp only [eraseYulExpr] at h
      have hl := lookup_word hrel.frames h
      simp [yulEval, hl, norm_lt (v.eval_lt ρ)]
    | ext i =>
      simp only [eraseYulExpr, yulRefWord] at h
      split at h
      · rename_i y hi
        have hv := norm_lt (v.eval_lt ρ)
        cases ht : S.tags.get y <;> simp only [ht] at h <;> try (simp at h; done)
        all_goals
          have hl : st.runtime.lookupLocal? y = some ((S.tags.get y).val (v.eval ρ)) := by
            simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, h]
          rw [ht] at hl
          simp [yulEval, yulExt, hi, hl, yulWordOf, yulWordOfForced, Tag.val, Value.expectWord, hv,
            wordModulus_eq, Nat.mod_eq_of_lt (v.eval_lt ρ)]
      · rename_i n hi
        simp only [Option.some.injEq] at h
        subst h
        simp [yulEval, yulExt, hi, hcs.lit i n hi, WExpr.eval]
      · rename_i x hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, rfl⟩ := h
        have hkw : k < wordSize := by
          simp only [yulSlotOf?] at hk
          split at hk
          · split at hk
            · simp only [Option.some.injEq] at hk; subst hk; assumption
            · simp at hk
          · simp at hk
        simp [yulEval, yulExt, hi, hcs.slot i x k hi hk, WExpr.eval, Nat.mod_eq_of_lt hkw]
      · simp at h
    | call op args =>
      simp only [eraseYulExpr] at h
      cases op
      case mload => exact yulMload_erase hy h
      case keccak256 => exact yulKeccak_erase hy h
      case caller => exact yulCaller_erase hy h
      case sload => exact yulSload_erase hy ih h
      case iszero => exact yulUn_erase (op := .iszero) ih h
      case not => exact yulUn_erase (op := .not) ih h
      case sstore => simp [eraseYulCall] at h
      case mstore => simp [eraseYulCall] at h
      case calldataload => simp [eraseYulCall] at h
      all_goals exact yulBin_erase ih h

/-- A Yul expression of the fragment's word, as a failure of SolidCore's. -/
theorem yulWord_erase (ρ : Val) (E : EraseEnv) (ctx : Context) (refs : List Expr) (cs : List Word)
    (st : YulState) (S : SymState) (M : YMem) (hy : YulRel ρ E ctx st S M)
    (hcs : YulConsts E.fields refs cs) {k : Nat} {e : YExpr} {v : WExpr}
    (h : eraseYulExpr E.fields refs S M k e = some v) :
    yulWord ctx refs cs st e = .ok (v.eval ρ) := by
  simp [yulWord, yulEval_erase ρ E ctx refs cs st S M hy hcs k e v h]

theorem YulRel.locals {ρ : Val} {E : EraseEnv} {ctx : Context} {st : YulState} {S : SymState}
    {M : YMem} (hy : YulRel ρ E ctx st S M) (L : Scopes) :
    YulRel ρ E ctx { st with runtime := { st.runtime with locals := L.map (frameOfT ρ S.tags) } }
      { S with scopes := L } M :=
  { rel := { hy.rel with frames := rfl }
    m0 := hy.m0
    m1 := hy.m1 }

theorem yulEffect_mstore {ctx : Context} {refs : List Expr} {cs : List Word} {st : YulState}
    {a v : YExpr} {o w : Nat} (ho : o + 32 ≤ 64)
    (hargs : yulEvalArgs ctx refs cs st [a, v] = .ok [o, w]) :
    yulEffect ctx refs cs st (.call .mstore [a, v]) =
      .ok { st with scratch := scratchWrite o (wordToBytesBE 32 w) st.scratch } := by
  simp only [yulEffect, hargs, YulState.writeScratch?, ho, ↓reduceIte]

theorem yulEffect_sstore {ctx : Context} {refs : List Expr} {cs : List Word} {st : YulState}
    {a v : YExpr} {k w : Nat} (hargs : yulEvalArgs ctx refs cs st [a, v] = .ok [k, w]) :
    yulEffect ctx refs cs st (.call .sstore [a, v]) =
      .ok { st with runtime := { st.runtime with state := st.runtime.state.storeSlot k w } } := by
  simp only [yulEffect, hargs]

theorem YulRel.mstore0 {ρ : Val} {E : EraseEnv} {ctx : Context} {st : YulState} {S : SymState}
    {M : YMem} (hy : YulRel ρ E ctx st S M) (vv : WExpr) :
    YulRel ρ E ctx { st with scratch := scratchWrite 0 (wordToBytesBE 32 (vv.eval ρ)) st.scratch }
      S { M with m0 := some vv } := by
  refine ⟨hy.rel, ?_, ?_⟩
  · intro w hw i hi
    simp only [Option.some.injEq] at hw
    subst hw
    rw [lookup_scratchWrite, length_wordToBytesBE, if_pos ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
  · intro w hw i hi
    rw [lookup_scratchWrite, length_wordToBytesBE, if_neg (by omega)]
    exact hy.m1 w hw i hi

theorem YulRel.mstore32 {ρ : Val} {E : EraseEnv} {ctx : Context} {st : YulState} {S : SymState}
    {M : YMem} (hy : YulRel ρ E ctx st S M) (vv : WExpr) :
    YulRel ρ E ctx { st with scratch := scratchWrite 32 (wordToBytesBE 32 (vv.eval ρ)) st.scratch }
      S { M with m1 := some vv } := by
  refine ⟨hy.rel, ?_, ?_⟩
  · intro w hw i hi
    rw [lookup_scratchWrite, length_wordToBytesBE, if_neg (by omega)]
    exact hy.m0 w hw i hi
  · intro w hw i hi
    simp only [Option.some.injEq] at hw
    subst hw
    rw [lookup_scratchWrite, length_wordToBytesBE, if_pos ⟨by omega, by omega⟩,
      show 32 + i - 32 = i by omega]

/-- `sstore` and `mstore` statements: SolidCore's state after them holds the erasure's. -/
theorem yulEffect_erase {ρ : Val} {E : EraseEnv} {ctx : Context} {refs : List Expr}
    {cs : List Word} {st : YulState} {S : SymState} {M : YMem} (hy : YulRel ρ E ctx st S M)
    {rec : YExpr → Option WExpr}
    (hrec : ∀ a va, rec a = some va → yulEval ctx refs cs st a = .ok (va.eval ρ))
    {e : YExpr} {S' : SymState} {M' : YMem} (h : eraseYulEffect S M rec e = some (S', M')) :
    ∃ st', yulEffect ctx refs cs st e = .ok st' ∧ YulRel ρ E ctx st' S' M' := by
  cases e with
  | lit _ | var _ | ext _ => simp [eraseYulEffect] at h
  | call op args =>
    cases op
    case sstore =>
      match args, h with
      | [k, v], h =>
        simp only [eraseYulEffect, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨vk, hk, vv, hv, rfl, rfl⟩ := h
        exact ⟨_, yulEffect_sstore (yulEvalArgs_two _ _ _ _ k v (hrec k vk hk) (hrec v vv hv)),
          { rel := hy.rel.write vk vv, m0 := hy.m0, m1 := hy.m1 }⟩
      | [], h | [_], h | _ :: _ :: _ :: _, h => simp [eraseYulEffect] at h
    case mstore =>
      match args, h with
      | [.lit o, v], h =>
        simp only [eraseYulEffect, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨vv, hv, h⟩ := h
        have ev := hrec v vv hv
        split at h
        · rename_i ho
          subst ho
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have e0 : yulEval ctx refs cs st (.lit 0) = .ok 0 := by rw [yulEval_lit, Nat.zero_mod]
          exact ⟨_, yulEffect_mstore (by decide) (yulEvalArgs_two _ _ _ _ _ v e0 ev),
            hy.mstore0 vv⟩
        · split at h
          · rename_i _ ho
            subst ho
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have e32 := yulEval_lit ctx refs cs st 32
            rw [Nat.mod_eq_of_lt (by decide : (32 : Nat) < wordSize)] at e32
            exact ⟨_, yulEffect_mstore (by decide) (yulEvalArgs_two _ _ _ _ _ v e32 ev),
              hy.mstore32 vv⟩
          · simp at h
      | [], h | [_], h | [.var _, _], h | [.ext _, _], h | [.call _ _, _], h
      | _ :: _ :: _ :: _, h => simp [eraseYulEffect] at h
    all_goals simp [eraseYulEffect] at h

theorem yulExec_erase (ρ : Val) (E : EraseEnv) (ctx : Context) (refs : List Expr) (cs : List Word)
    (hcs : YulConsts E.fields refs cs) :
    ∀ n, (∀ s S M S' M', eraseYulStmt E.fields refs n s (S, M) = some (S', M') →
        ∀ st, YulRel ρ E ctx st S M →
          ∃ st', yulExec n ctx refs cs st s = .ok (.normal, st') ∧ YulRel ρ E ctx st' S' M') ∧
      (∀ ss S M S' M', eraseYulList E.fields refs n ss (S, M) = some (S', M') →
        ∀ st, YulRel ρ E ctx st S M →
          ∃ st', yulExecList n ctx refs cs st ss = .ok (.normal, st') ∧
            YulRel ρ E ctx st' S' M') := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun s S M S' M' h => by simp [eraseYulStmt] at h, ?_⟩
    intro ss S M S' M' h st hy
    cases ss with
    | nil =>
      simp only [eraseYulList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨st, by simp [yulExecList], hy⟩
    | cons s rest => simp [eraseYulList] at h
  | succ n ih =>
    obtain ⟨ihs, ihl⟩ := ih
    refine ⟨?_, ?_⟩
    · intro s S M S' M' h st hy
      have hrel := hy.rel
      cases s with
      | letVar x init =>
        cases init with
        | none =>
          simp only [eraseYulStmt, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨S1, hS1, rfl, rfl⟩ := h
          simp only [yulDeclare] at hS1
          split at hS1
          case isFalse => simp at hS1
          rename_i hx
          simp only [Option.some.injEq] at hS1
          subst hS1
          let k := SolidCore.Solidity.Yul.varKey x
          refine ⟨{ st with runtime := st.runtime.declareLocal k (Value.word 0) },
            by simp only [yulExec]; rfl, ?_⟩
          have hd := envT_declare ρ S.tags S.scopes (SolidCore.Solidity.Yul.varKey x) (.lit 0) hx
          simp only [WExpr.eval, Nat.zero_mod] at hd
          have := hy.locals (S.scopes.declare (SolidCore.Solidity.Yul.varKey x) (.lit 0))
          rwa [← hd, ← hrel.frames] at this
        | some e =>
          simp only [eraseYulStmt, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨v, hv, S1, hS1, rfl, rfl⟩ := h
          simp only [yulDeclare] at hS1
          split at hS1
          case isFalse => simp at hS1
          rename_i hx
          simp only [Option.some.injEq] at hS1
          subst hS1
          have hw := yulWord_erase ρ E ctx refs cs st S M hy hcs hv
          let k := SolidCore.Solidity.Yul.varKey x
          refine ⟨{ st with runtime := st.runtime.declareLocal k (Value.word (v.eval ρ)) },
            by simp only [yulExec, hw]; rfl, ?_⟩
          have hd := envT_declare ρ S.tags S.scopes (SolidCore.Solidity.Yul.varKey x) v hx
          have := hy.locals (S.scopes.declare (SolidCore.Solidity.Yul.varKey x) v)
          rwa [← hd, ← hrel.frames] at this
      | assign t e =>
        simp only [eraseYulStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨v, hv, y, hy', L, hL, rfl, rfl⟩ := h
        obtain ⟨hx, hset⟩ := SymState.setW_spec hL
        have hw := yulWord_erase ρ E ctx refs cs st S M hy hcs hv
        have ha := assignLocal_word hrel.frames hx hset
        have hassign : yulAssign refs st t (v.eval ρ) =
            .ok { st with runtime := { st.runtime with locals := L.map (frameOfT ρ S.tags) } } := by
          cases t with
          | var x =>
            simp only [yulTargetName, Option.some.injEq] at hy'
            subst hy'
            simp [yulAssign, ha]
          | ext i =>
            simp only [yulTargetName] at hy'
            split at hy'
            · rename_i z hz
              simp only [Option.some.injEq] at hy'
              subst hy'
              obtain ⟨old, hold⟩ := Scopes.get?_of_set hset
              have hlk := lookup_word hrel.frames (show S.word? z = some old by
                simp [SymState.word?, hx, hold])
              simp [yulAssign, hz, hlk, yulValueLike, ha]
            · simp at hy'
        refine ⟨_, by simp only [yulExec, hw, bind, Except.bind, hassign], hy.locals L⟩
      | expr e =>
        simp only [eraseYulStmt] at h
        obtain ⟨st', he, hy'⟩ :=
          yulEffect_erase hy (fun a va ha => yulEval_erase ρ E ctx refs cs st S M hy hcs n a va ha) h
        exact ⟨st', by simp only [yulExec, he]; rfl, hy'⟩
      | block body =>
        simp only [eraseYulStmt] at h
        obtain ⟨st', hr, hl⟩ := ihl body S M S' M' h st hy
        exact ⟨st', by simp only [yulExec]; exact hr, hl⟩
      | ifStmt _ _ | switch _ _ _ | forLoop _ _ _ _ | brk | cont => simp [eraseYulStmt] at h
    · intro ss S M S' M' h st hy
      cases ss with
      | nil =>
        simp only [eraseYulList, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨st, by simp [yulExecList], hy⟩
      | cons s rest =>
        simp only [eraseYulList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨S1, M1⟩, h1, h2⟩ := h
        obtain ⟨st1, hr1, hy1⟩ := ihs s S M S1 M1 h1 st hy
        obtain ⟨st2, hr2, hy2⟩ := ihl rest S1 M1 S' M' h2 st1 hy1
        refine ⟨st2, ?_, hy2⟩
        simp only [yulExecList, hr1]
        exact hr2

/-- SolidCore runs an inline assembly block of the fragment to the state its erasure computes. -/
theorem eval_yul (ρ : Val) (E : EraseEnv) (ctx : Context) (n : Nat) (refs : List Expr)
    (body : List YStmt) (S S' : SymState) (h : eraseYul E.fields n refs body S = some S')
    (rt : Runtime)
    (hrel : StmtRel ρ E ctx rt S) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.yul refs body) = .done (.ok r) ∧
      LeafRel ρ E ctx r (.normal S') := by
  simp only [eraseYul] at h
  split at h
  case isFalse => simp at h
  rename_i hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨S1, M1⟩, h1, rfl⟩ := h
  obtain ⟨cs, hcs, hlit⟩ := yulConsts_ok ρ E ctx rt S hrel refs hok
  have hy0 : YulRel ρ E ctx { runtime := rt.pushScope } S.push {} :=
    { rel := hrel.pushScope, m0 := fun w hw => by simp at hw, m1 := fun w hw => by simp at hw }
  obtain ⟨st, hr, hy⟩ := (yulExec_erase ρ E ctx refs cs hlit n).2 body S.push {} S1 M1 h1 _ hy0
  refine ⟨.normal st.runtime.popScope, ?_, hy.rel.popScope⟩
  rw [Stmt.eval]
  simp only [hcs, caught_done_ok, bind_done_ok, hr]
  rfl

/-! ## Inline assembly: the erasure is monotone in its fuel -/

section YulMono

variable {fields : List StorageField} {refs : List Expr} {S : SymState} {M : YMem}
  {rec rec' : YExpr → Option WExpr}

theorem yulBinErase_mono (h : ∀ a v, rec a = some v → rec' a = some v) {op : YOp}
    {args : List YExpr} {v : WExpr} (hv : yulBinErase rec op args = some v) :
    yulBinErase rec' op args = some v := by
  match args, hv with
  | [a, b], hv =>
    simp only [yulBinErase, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨o, ho, va, ha, vb, hb, hv⟩ := hv
    exact ⟨o, ho, va, h a va ha, vb, h b vb hb, hv⟩
  | [], hv | [_], hv | _ :: _ :: _ :: _, hv => simp [yulBinErase] at hv

theorem yulUnErase_mono (h : ∀ a v, rec a = some v → rec' a = some v) {op : YOp}
    {args : List YExpr} {v : WExpr} (hv : yulUnErase rec op args = some v) :
    yulUnErase rec' op args = some v := by
  match args, hv with
  | [a], hv =>
    simp only [yulUnErase, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨o, ho, va, ha, hv⟩ := hv
    exact ⟨o, ho, va, h a va ha, hv⟩
  | [], hv | _ :: _ :: _, hv => simp [yulUnErase] at hv

theorem yulSloadErase_mono (h : ∀ a v, rec a = some v → rec' a = some v)
    {args : List YExpr} {v : WExpr} (hv : yulSloadErase S rec args = some v) :
    yulSloadErase S rec' args = some v := by
  match args, hv with
  | [a], hv =>
    simp only [yulSloadErase, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨va, ha, hv⟩ := hv
    exact ⟨va, h a va ha, hv⟩
  | [], hv | _ :: _ :: _, hv => simp [yulSloadErase] at hv

theorem eraseYulCall_mono (h : ∀ a v, rec a = some v → rec' a = some v) (op : YOp)
    (args : List YExpr) (v : WExpr) (hv : eraseYulCall S M rec op args = some v) :
    eraseYulCall S M rec' op args = some v := by
  cases op
  case mload => exact hv
  case keccak256 => exact hv
  case caller => exact hv
  case sload => exact yulSloadErase_mono h hv
  case iszero => exact yulUnErase_mono (op := .iszero) h hv
  case not => exact yulUnErase_mono (op := .not) h hv
  case sstore => simp [eraseYulCall] at hv
  case mstore => simp [eraseYulCall] at hv
  case calldataload => simp [eraseYulCall] at hv
  all_goals exact yulBinErase_mono h hv

theorem eraseYulExpr_mono : ∀ (k k' : Nat), k ≤ k' → ∀ (e : YExpr) (v : WExpr),
    eraseYulExpr fields refs S M k e = some v → eraseYulExpr fields refs S M k' e = some v
  | 0, _, _, _, _, h => by simp [eraseYulExpr] at h
  | _ + 1, 0, hk, _, _, _ => absurd hk (by omega)
  | k + 1, k' + 1, hk, e, v, h => by
    cases e with
    | lit _ | var _ | ext _ => exact h
    | call op args =>
      simp only [eraseYulExpr] at h ⊢
      exact eraseYulCall_mono (fun a w ha => eraseYulExpr_mono k k' (by omega) a w ha) op args v h

theorem eraseYulEffect_mono (h : ∀ a v, rec a = some v → rec' a = some v) {e : YExpr}
    {r : SymState × YMem} (hv : eraseYulEffect S M rec e = some r) :
    eraseYulEffect S M rec' e = some r := by
  cases e with
  | lit _ | var _ | ext _ => simp [eraseYulEffect] at hv
  | call op args =>
    cases op
    case sstore =>
      match args, hv with
      | [k, w], hv =>
        simp only [eraseYulEffect, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv ⊢
        obtain ⟨vk, hk, vv, hw, hv⟩ := hv
        exact ⟨vk, h _ _ hk, vv, h _ _ hw, hv⟩
      | [], hv | [_], hv | _ :: _ :: _ :: _, hv => simp [eraseYulEffect] at hv
    case mstore =>
      match args, hv with
      | [.lit o, w], hv =>
        simp only [eraseYulEffect, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv ⊢
        obtain ⟨vv, hw, hv⟩ := hv
        exact ⟨vv, h _ _ hw, hv⟩
      | [], hv | [_], hv | [.var _, _], hv | [.ext _, _], hv | [.call _ _, _], hv
      | _ :: _ :: _ :: _, hv => simp [eraseYulEffect] at hv
    all_goals simp [eraseYulEffect] at hv

theorem eraseYulList_mono : ∀ (n m : Nat), n ≤ m →
    (∀ s SM r, eraseYulStmt fields refs n s SM = some r → eraseYulStmt fields refs m s SM = some r) ∧
    (∀ ss SM r, eraseYulList fields refs n ss SM = some r → eraseYulList fields refs m ss SM = some r)
  | 0, m, _ => by
    refine ⟨fun s SM r h => by simp [eraseYulStmt] at h, fun ss SM r h => ?_⟩
    cases ss with
    | nil => cases m <;> simpa [eraseYulList] using h
    | cons _ _ => simp [eraseYulList] at h
  | _ + 1, 0, hnm => absurd hnm (by omega)
  | n + 1, m + 1, hnm => by
    obtain ⟨ihs, ihl⟩ := eraseYulList_mono n m (by omega)
    have hex : ∀ S M e v, eraseYulExpr fields refs S M n e = some v →
        eraseYulExpr fields refs S M m e = some v :=
      fun S M e v h => eraseYulExpr_mono n m (by omega) e v h
    refine ⟨fun s SM r h => ?_, fun ss SM r h => ?_⟩
    · obtain ⟨S, M⟩ := SM
      cases s with
      | letVar x init =>
        cases init with
        | none => exact h
        | some e =>
          simp only [eraseYulStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
          obtain ⟨v, hv, h⟩ := h
          exact ⟨v, hex S M e v hv, h⟩
      | assign t e =>
        simp only [eraseYulStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨v, hv, h⟩ := h
        exact ⟨v, hex S M e v hv, h⟩
      | expr e =>
        simp only [eraseYulStmt] at h ⊢
        exact eraseYulEffect_mono (fun a v ha => hex S M a v ha) h
      | block body =>
        simp only [eraseYulStmt] at h ⊢
        exact ihl body (S, M) r h
      | ifStmt _ _ | switch _ _ _ | forLoop _ _ _ _ | brk | cont => simp [eraseYulStmt] at h
    · cases ss with
      | nil => simpa [eraseYulList] using h
      | cons s rest =>
        simp only [eraseYulList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨SM', h1, h2⟩ := h
        exact ⟨SM', ihs s SM SM' h1, ihl rest SM' r h2⟩

/-- **An inline assembly block's erasure that finishes at fuel `n` is the same at every `m ≥ n`.** -/
theorem eraseYul_mono {n m : Nat} (hnm : n ≤ m) {body : List YStmt} {S' : SymState}
    (h : eraseYul fields n refs body S = some S') : eraseYul fields m refs body S = some S' := by
  unfold eraseYul at h ⊢
  split at h
  · rename_i hok
    rw [if_pos hok]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨SM, h1, h2⟩ := h
    exact ⟨SM, (eraseYulList_mono n m hnm).2 body _ SM h1, h2⟩
  · simp at h

end YulMono

/-- An internal call of word and `bool` parameters (`eraseCallB`), as the call of word
parameters runs. -/
theorem eval_callB (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat)
    (ih : ∀ s S b, eraseStmt E n s S = some b → ∀ rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.eval n E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ))
    {targets : List String} {callee : String} {args : List Expr} {fn : InternalFunction} {b : Br}
    (hfn : E.tbl.lookup? callee = some fn)
    (h : eraseCallB E (eraseStmt E n) S fn targets args = some b) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.internalCall targets callee args) = .done (.ok r) ∧
      LeafRel ρ E ctx r (b.eval ρ) := by
  unfold eraseCallB at h
  split at h
  case isFalse => simp at h
  rename_i hr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨gs, vs⟩, hargs, h⟩ := h
  split at h
  case isFalse => simp at h
  rename_i hwb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨b0, hb0, b1, hb1, rfl⟩ := h
  have hev := eval_refArgs ρ E.fields ctx rt S hrel.expr hargs
  rw [Stmt.eval]
  simp only [hev]
  rw [guards_eval]
  guard_cases hg : gs.any (fun g => g.eval ρ != 0)
  simp only [caught_done_ok, bind_done_ok, hfn, internalCallEnter?,
    initialFrame_wbR ρ hrel.facts fn vs hwb hr]
  have hctx : ({ ctx with checked := true } : Context) = ctx := by
    rw [show true = ctx.checked from hrel.checked.symm]
  have hrel0 : StmtRel ρ E ctx { rt with locals := [frameOf ρ (callFrame fn vs)] }
      { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller, mem := S.mem, next := S.next } :=
    { hrel with frames := rfl }
  obtain ⟨r0, hr0, hl0⟩ := ih fn.body _ b0 hb0 _ hrel0
  rw [hctx, hr0, bind_done_ok]
  obtain ⟨c, hc, hce⟩ := Br.bindLeaf_eval ρ hb1
  rw [hce]
  exact finish_callB hrel r0 _ c hl0 hc

theorem coerce_errArgs {K : Facts} (ρ : Val) : ∀ (tys : List Ty) (ws : List WExpr),
    errArgsOk K tys ws = true →
    Ty.coerceTupleValues? tys (ws.map fun e => Value.word (e.eval ρ)) =
      some (ws.map fun e => Value.word (e.eval ρ))
  | [], [], _ => rfl
  | t :: ts, w :: ws, h => by
    simp only [errArgsOk, Bool.and_eq_true] at h
    have ih := coerce_errArgs ρ ts ws h.2
    have ht : t = .uint256 ∨ t = .address := by
      unfold errArgOk at h
      split at h <;> simp_all
    rcases ht with rfl | rfl <;>
      simp [Ty.coerceTupleValues?, Ty.coerceValue?, ih, bind, Option.bind]
  | [], _ :: _, h | _ :: _, [], h => by simp [errArgsOk] at h

/-- `revert name(es)` of a custom error the erasure raises: SolidCore reverts with the error's
data on the arguments' words, which the raised leaf describes when the context's errors are the
erasure's. -/
theorem eval_revert (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState) (n : Nat)
    (hrel : StmtRel ρ E ctx rt S) {name : String} {es : List Expr} {b : Br}
    (h : eraseRevert E S name es = some b) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.revert name es) = .done (.ok r) ∧
      LeafRel ρ E ctx r (b.eval ρ) := by
  simp only [eraseRevert, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, ⟨gs, ws⟩, hes, h⟩ := h
  split at h
  case isFalse => simp at h
  rename_i hok
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hlist := eval_exprList ρ E.fields ctx rt S hrel.expr hes
  have hcv := coerce_errArgs ρ d.fields ws hok.1
  have hdd : ∀ d', ctx.errorDecls = E.errors → ctx.errorDecl? name = some d' → d' = d := by
    intro d' hctx hce
    simp only [Context.errorDecl?, hctx, hd, Option.some.injEq] at hce
    exact hce.symm
  rw [Stmt.eval]
  simp only [hlist]
  rw [guards_eval]
  guard_cases hg : gs.any (fun g => g.eval ρ != 0)
  simp only [caught_done_ok, bind_done_ok, materialize_words]
  cases hce : ctx.errorDecl? name with
  | none =>
    dsimp only
    refine ⟨_, rfl, fun hctx => ?_⟩
    simp only [Context.errorDecl?, hctx, hd, reduceCtorEq] at hce
  | some d' =>
    dsimp only
    cases hc : Ty.coerceTupleValues? d'.fields (ws.map fun e => Value.word (e.eval ρ)) with
    | none =>
      refine ⟨_, rfl, fun hctx => ?_⟩
      obtain rfl := hdd d' hctx hce
      rw [hcv] at hc
      cases hc
    | some vs =>
      refine ⟨_, rfl, fun hctx => ?_⟩
      obtain rfl := hdd d' hctx hce
      rw [hcv, Option.some.injEq] at hc
      subst hc
      exact ⟨hrel.facts, name, d', ws, hd, hok.1, hok.2, rfl, rfl⟩

/-- An `unchecked` compound assignment `target op= rhs` with a `uint256` cleanup, whose target
resolves to `lv` and holds the word `cur`: the wrapped word written. -/
theorem eval_compoundU (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat) {op : BinaryOp} {target rhs : Expr}
    {v cur : WExpr} {o : BinOp} {lv : ResolvedLValue} {wr : WExpr → Runtime}
    (hv : wrapRead S rhs = some v)
    (hres : ∀ F, target.orderFuel < F →
      Expr.resolveLValueFuel F { ctx with checked := false } rt target = .done (.ok (lv, rt)))
    (ho : uwrapOf op = some o)
    (hrd : lv.read { ctx with checked := false } rt = .ok (.word (cur.eval ρ)))
    (hwr : ∀ w : WExpr, lv.write { ctx with checked := false } rt (.word (w.eval ρ)) = .ok (wr w)) :
    Stmt.eval (n + 1) E.tbl { ctx with checked := false } rt
        (.exprStmt (.assignment (some op) (some (.uint 256)) target rhs)) =
      .done (.ok (.normal (wr (.bin o cur v)))) := by
  have hloc : ∀ x e, S.word? x = some e → rt.lookupLocal? x = some (.word (e.eval ρ)) :=
    fun x e he => hrel.expr.locals x e he
  rw [Stmt.eval]
  simp only [Expr.eval, Expr.orderFuel]
  rw [Expr.evalFuel, eval_wrapRead ρ _ rt S rfl hloc rhs v _ hv (by omega)]
  simp only [bind_done_ok]
  rw [hres _ (by omega)]
  simp only [bind_done_ok, pure, EvmCompiler.Simulation.Interaction.pure, liftM, monadLift,
    MonadLift.monadLift, SolI.ofExcept, hrd]
  have hc := cur.eval_lt ρ
  have hvl := v.eval_lt ρ
  cases op <;> simp only [uwrapOf, reduceCtorEq, Option.some.injEq] at ho <;> subst ho
  · have hw := hwr (.bin .add cur v)
    simp only [WExpr.eval, BinOp.eval, Nat.mod_mod] at hw
    simp only [apply_add_wrap _ _ hc hvl, ValueCleanup.apply, uintCleanup_256_unchecked _
      (Nat.mod_lt _ (by decide)), bind_done_ok, bind, EvmCompiler.Simulation.Interaction.bind]
    rw [hw]
    rfl
  · have hw := hwr (.bin .sub cur v)
    simp only [WExpr.eval, BinOp.eval, Nat.mod_mod] at hw
    simp only [apply_sub_wrap _ _ hc hvl, ValueCleanup.apply, uintCleanup_256_unchecked _
      (Nat.mod_lt _ (by decide)), bind_done_ok, bind, EvmCompiler.Simulation.Interaction.bind]
    rw [hw]
    rfl

/-- The one storage write of an `unchecked` block (`eraseUStore`) in the block's state. -/
theorem eval_uStore (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) (n : Nat) {s : Stmt} {b : Br} (h : eraseUStore E S s = some b) :
    ∃ rt' S', Stmt.eval (n + 1) E.tbl { ctx with checked := false } rt s = .done (.ok (.normal rt')) ∧
      StmtRel ρ E ctx rt' S' ∧ b = .leaf (.normal S') := by
  have hloc : ∀ x e, S.word? x = some e → rt.lookupLocal? x = some (.word (e.eval ρ)) :=
    fun x e he => hrel.expr.locals x e he
  unfold eraseUStore at h
  split at h
  · rename_i x i e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨k, hk, v, hv, key, hi, rfl⟩ := h
    have heval : Expr.eval { ctx with checked := false } rt e = .done (.ok (.word (v.eval ρ), rt)) := by
      unfold Expr.eval
      exact eval_wrapRead ρ _ rt S rfl hloc e v _ hv (Nat.lt_succ_self _)
    have hres : (LValue.resolveWithRuntime (.storageIndex x i) { ctx with checked := false } rt).caught =
        .done (.ok (.ok (.storageIndex x (.word (key.eval ρ)), rt))) := by
      simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.storageIndex,
        Expr.orderFuel, Expr.listEvalFuel]
      rw [Expr.resolveLValueFuel]
      rw [eval_wrapRead ρ _ rt S rfl hloc i key _ hi (by omega)]
      rfl
    obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
    have hst : rt.storeStorageIndexWithDeepClear { ctx with checked := false } x (.word (key.eval ρ))
        (.word (v.eval ρ)) = .ok { rt with state := rt.state.storeSlot (solHash (key.eval ρ) f.slot) (v.eval ρ) } :=
      storeIndex_map hrel hk (key.eval_lt ρ) (v.eval_lt ρ)
    have hcp : rt.storeStorageBasePathWithDeepClear { ctx with checked := false } (.field x)
        [.word (key.eval ρ)] (.word (v.eval ρ)) false =
        .ok { rt with state := rt.state.storeSlot (solHash (key.eval ρ) f.slot) (v.eval ρ) } :=
      storeBase_map hrel hk (key.eval_lt ρ) (v.eval_lt ρ) false
    have hsl : (mkHash key (.lit f.slot)).eval ρ = solHash (key.eval ρ) f.slot % wordSize := by
      simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot]
    have hw := hrel.write (mkHash key (.lit f.slot)) v
    rw [hsl, storeSlot_mod] at hw
    refine ⟨_, _, ?_, hw, rfl⟩
    rw [Stmt.eval]
    simp only [LValue.wantsMemoryRefRhs, Bool.false_eq_true, ↓reduceIte, heval, caught_done_ok,
      bind_done_ok, hres, ResolvedLValue.write, ResolvedLValue.asStoragePath?, hst, hcp, ite_self]
    rfl
  · rename_i op x rhs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨k, off, bytes⟩, hk, o, ho, v, hv, rfl⟩ := h
    obtain ⟨f, hfx, rfl, rfl, rfl⟩ := fieldOf?_spec hrel.fields hk
    obtain ⟨hread, hst⟩ := hrel.field_rw hfx
    have hrd : ResolvedLValue.read { ctx with checked := false } rt (.storageField x) =
        .ok (.word ((readField (S.writes.read (.lit f.slot)) f.packedOffset f.packedBytes).eval ρ)) := by
      have h0 := hread
      simp only [ResolvedLValue.read, ResolvedLValue.readRaw] at h0 ⊢
      exact h0
    refine ⟨_, _, eval_compoundU ρ E ctx rt S hrel n hv (lv := .storageField x)
      (fun F hF => by
        obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp [Expr.resolveLValueFuel] <;> rfl)
      ho hrd (fun w => hst w _), hrel.writeFieldK hfx _, rfl⟩
  · rename_i op x idx rhs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨k, hk, o, ho, v, hv, key, hi, rfl⟩ := h
    obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
    have hsl : (mkHash key (.lit f.slot)).eval ρ = solHash (key.eval ρ) f.slot % wordSize := by
      simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot]
    have hrd : ResolvedLValue.read { ctx with checked := false } rt (.storageIndex x (.word (key.eval ρ))) =
        .ok (.word ((S.writes.read (mkHash key (.lit f.slot))).eval ρ)) := by
      have h0 : ResolvedLValue.read ctx rt (.storageIndex x (.word (key.eval ρ))) =
          .ok (.word ((S.writes.read (mkHash key (.lit f.slot))).eval ρ)) := by
        simp [ResolvedLValue.read, ResolvedLValue.readRaw, loadIndex_map hrel.expr hk (key.eval_lt ρ),
          Writes.eval_read hrel.ok, hsl, Runtime.derefMemoryValue, bind, Except.bind]
      simp only [ResolvedLValue.read, ResolvedLValue.readRaw] at h0 ⊢
      exact h0
    refine ⟨_, _, eval_compoundU ρ E ctx rt S hrel n hv (lv := .storageIndex x (.word (key.eval ρ)))
      (wr := fun w => { rt with state := rt.state.storeSlot ((mkHash key (.lit f.slot)).eval ρ) (w.eval ρ) })
      (fun F hF => by
        obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [Expr.orderFuel, Expr.listEvalFuel] at hF
        rw [Expr.resolveLValueFuel]
        simp only []
        rw [eval_wrapRead ρ _ rt S rfl hloc idx key _ hi (by omega)]
        rfl)
      ho hrd (fun w => by
        have h1 : ResolvedLValue.write ctx rt (.storageIndex x (.word (key.eval ρ))) (.word (w.eval ρ)) =
            .ok { rt with state := rt.state.storeSlot ((mkHash key (.lit f.slot)).eval ρ) (w.eval ρ) } := by
          simp only [ResolvedLValue.write, storeIndex_map hrel hk (key.eval_lt ρ) (w.eval_lt ρ), hsl,
            storeSlot_mod]
        exact h1), hrel.write _ _, rfl⟩
  · rename_i op ret cleanup? target
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o, ho, h⟩ := h
    have evalIncDecU : ∀ {tgt : Expr} {cur w : WExpr} {lv : ResolvedLValue} {wr : Runtime}
        (hres : ∀ F, tgt.orderFuel < F → Expr.resolveLValueFuel F { ctx with checked := false } rt tgt = .done (.ok (lv, rt)))
        (hwrap : incDecWrapU cleanup? (WExpr.bin o cur (.lit 1)) = some w)
        (hrd : lv.read { ctx with checked := false } rt = .ok (.word (cur.eval ρ)))
        (hwr : lv.write { ctx with checked := false } rt (.word (w.eval ρ)) = .ok wr),
        Stmt.eval (n + 1) E.tbl { ctx with checked := false } rt (.exprStmt (.incDec op ret cleanup? tgt)) =
          .done (.ok (.normal wr)) := by
      intro tgt cur w lv wr hres hwrap hrd hwr
      have hc := cur.eval_lt ρ
      have h1lt : (1 : Nat) < wordSize := by decide
      have hop : BinaryOp.apply false op (.word (cur.eval ρ)) (.word 1) =
          .ok (.word ((WExpr.bin o cur (.lit 1)).eval ρ)) := by
        cases op <;> simp only [uwrapOf, Option.some.injEq, reduceCtorEq] at ho
        · subst ho
          simp only [apply_add_wrap _ _ hc h1lt, WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt h1lt, Nat.mod_mod]
        · subst ho
          simp only [apply_sub_wrap _ _ hc h1lt, WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt h1lt, Nat.mod_mod]
      have hclean :
          (match cleanup? with
            | none => SolI.ofExcept (lv.applyIncDec { ctx with checked := false } rt op ret)
            | some c => SolI.ofExcept (lv.applyIncDecCleanup { ctx with checked := false } rt op ret c)) =
            .done (.ok (if ret then .word (cur.eval ρ) else .word (w.eval ρ), wr)) := by
        cases cleanup? with
        | none =>
          simp only [incDecWrapU, Option.some.injEq] at hwrap
          subst hwrap
          simp only [ResolvedLValue.applyIncDec, hrd, Value.oneLike?, hop, hwr, bind, Except.bind,
            SolI.ofExcept]
          cases ret <;> rfl
        | some c =>
          cases c with
          | uint b =>
            by_cases hb256 : b = 256
            · subst hb256
              simp only [incDecWrapU, ↓reduceIte, Option.some.injEq] at hwrap
              subst hwrap
              simp only [ResolvedLValue.applyIncDecCleanup, hrd, Value.oneLike?, hop,
                ValueCleanup.apply, uintCleanup_256_unchecked _ ((WExpr.bin o cur (.lit 1)).eval_lt ρ),
                hwr, bind, Except.bind, SolI.ofExcept]
              cases ret <;> rfl
            · by_cases hb : 0 < b ∧ b < 256
              · simp only [incDecWrapU, hb256, hb, and_self, ↓reduceIte, Option.some.injEq] at hwrap
                subst hwrap
                have hcu : ValueCleanup.apply false (.uint b) (.word ((WExpr.bin o cur (.lit 1)).eval ρ)) =
                    .ok (.word ((WExpr.bin .and (WExpr.bin o cur (.lit 1)) (.lit (2 ^ b - 1))).eval ρ)) := by
                  simp [ValueCleanup.apply, uintCleanup?, uintCast?, Value.forceAbiLazy,
                    Value.asStorageWord?, norm_lt ((WExpr.bin o cur (.lit 1)).eval_lt ρ),
                    hb.1, show b ≤ 256 by omega,
                    eval_and_pow ρ (WExpr.bin o cur (.lit 1)) (show b ≤ 256 by omega), bind, Except.bind]
                simp only [ResolvedLValue.applyIncDecCleanup, hrd, Value.oneLike?, hop, hcu, hwr,
                  bind, Except.bind, SolI.ofExcept]
                cases ret <;> rfl
              · simp [incDecWrapU, hb256, hb] at hwrap
          | none | int _ | fixedBytes _ => simp [incDecWrapU] at hwrap
      rw [Stmt.eval]
      simp only [Expr.eval, Expr.orderFuel]
      rw [Expr.evalFuel, hres _ (by omega)]
      simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift]
      change (match cleanup? with
        | none => SolI.ofExcept (lv.applyIncDec { ctx with checked := false } rt op ret)
        | some c => SolI.ofExcept (lv.applyIncDecCleanup { ctx with checked := false } rt op ret c)).caught.bind _ = _
      rw [hclean]
      rfl
    split at h
    · rename_i x
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨cur, hcur, w, hwrap, L, hL', rfl⟩ := h
      obtain ⟨hxw, hL⟩ := SymState.setW_spec hL'
      have hx : rt.lookupLocal? x = some (.word (cur.eval ρ)) := hrel.expr.locals x cur hcur
      have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
      refine ⟨{ rt with locals := L.map (frameOfT ρ S.tags) }, { S with scopes := L },
        evalIncDecU
          (fun F hF => by
            obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
            simp [Expr.resolveLValueFuel, hbase, hx] <;> rfl)
          hwrap
          (by simp [ResolvedLValue.read, ResolvedLValue.readRaw, hx, Runtime.derefMemoryValue, bind, Except.bind])
          (by simp [ResolvedLValue.write, assignLocal_word hrel.frames hxw hL]),
        { hrel with frames := rfl }, rfl⟩
    · rename_i x
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨k, off, bytes⟩, hk, w, hwrap, rfl⟩ := h
      obtain ⟨f, hfx, rfl, rfl, rfl⟩ := fieldOf?_spec hrel.fields hk
      obtain ⟨hread, hst⟩ := hrel.field_rw hfx
      have hrd : ResolvedLValue.read { ctx with checked := false } rt (.storageField x) =
          .ok (.word ((readField (S.writes.read (.lit f.slot)) f.packedOffset f.packedBytes).eval ρ)) := by
        have h0 := hread
        simp only [ResolvedLValue.read, ResolvedLValue.readRaw] at h0 ⊢
        exact h0
      refine ⟨_, _, evalIncDecU
        (fun F hF => by
          obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
          simp [Expr.resolveLValueFuel] <;> rfl)
        hwrap hrd (hst w _), hrel.writeFieldK hfx w, rfl⟩
    · rename_i x idx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨k, hk, key, hi, w, hwrap, rfl⟩ := h
      obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
      have hsl : (mkHash key (.lit f.slot)).eval ρ = solHash (key.eval ρ) f.slot % wordSize := by
        simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot]
      have hrd : ResolvedLValue.read { ctx with checked := false } rt (.storageIndex x (.word (key.eval ρ))) =
          .ok (.word ((S.writes.read (mkHash key (.lit f.slot))).eval ρ)) := by
        have h0 : ResolvedLValue.read ctx rt (.storageIndex x (.word (key.eval ρ))) =
            .ok (.word ((S.writes.read (mkHash key (.lit f.slot))).eval ρ)) := by
          simp [ResolvedLValue.read, ResolvedLValue.readRaw, loadIndex_map hrel.expr hk (key.eval_lt ρ),
            Writes.eval_read hrel.ok, hsl, Runtime.derefMemoryValue, bind, Except.bind]
        simp only [ResolvedLValue.read, ResolvedLValue.readRaw] at h0 ⊢
        exact h0
      refine ⟨_, _, evalIncDecU
        (fun F hF => by
          obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
          simp only [Expr.orderFuel, Expr.listEvalFuel] at hF
          rw [Expr.resolveLValueFuel]
          simp only []
          rw [eval_wrapRead ρ _ rt S rfl hloc idx key _ hi (by omega)]
          rfl)
        hwrap hrd (by
          have h1 : ResolvedLValue.write ctx rt (.storageIndex x (.word (key.eval ρ))) (.word (w.eval ρ)) =
              .ok { rt with state := rt.state.storeSlot ((mkHash key (.lit f.slot)).eval ρ) (w.eval ρ) } := by
            simp only [ResolvedLValue.write, storeIndex_map hrel hk (key.eval_lt ρ) (w.eval_lt ρ),
              hsl, storeSlot_mod]
          exact h1), hrel.write _ _, rfl⟩
    · simp at h
  all_goals simp at h

/-- An `unchecked` block of one storage write (`eraseUncheckedW`). -/
theorem eval_uncheckedW (ρ : Val) (E : EraseEnv) (ctx : Context) (k : Nat) (body : Stmt)
    (S : SymState) (b : Br) (h : eraseUncheckedW E S body = some b) (rt : Runtime)
    (hrel : StmtRel ρ E ctx rt S) :
    ∃ r, Stmt.eval (k + 2) E.tbl { ctx with checked := false } rt body = .done (.ok r) ∧
      LeafRel ρ E ctx r (b.eval ρ) := by
  unfold eraseUncheckedW at h
  split at h
  case h_2 => simp at h
  rename_i s
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨b0, hb0, rfl⟩ := h
  have hrel' := hrel.pushScope
  obtain ⟨rt', S', hs, hrel1, rfl⟩ := eval_uStore ρ E ctx rt.pushScope S.push hrel' k hb0
  refine ⟨.normal rt'.popScope, ?_, ?_⟩
  · rw [Stmt.eval]
    simp only [Stmt.evalList]
    rw [hs]
    rfl
  · simp only [Br.mapS, Br.eval, Leaf.mapS, LeafRel]
    exact hrel1.popScope

theorem evalRefArg_var_unchecked (ctx : Context) (rt : Runtime) (x : String) :
    Expr.evalRefArg { ctx with checked := false } rt (.var x) = Expr.evalRefArg ctx rt (.var x) := by
  unfold Expr.evalRefArg
  split
  · rfl
  · split
    · rfl
    · unfold Expr.eval
      simp only [Expr.orderFuel]
      rw [Expr.evalFuel, Expr.evalFuel]
      rfl

theorem evalRefArgs_vars_unchecked (ctx : Context) : ∀ (args : List Expr) (F : Nat) (rt : Runtime),
    args.all isVarArg = true →
    Expr.evalRefArgListFuel F { ctx with checked := false } rt args =
      Expr.evalRefArgListFuel F ctx rt args
  | [], F, rt, _ => by cases F <;> rfl
  | a :: rest, F, rt, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, hr⟩ := h
    cases a <;> simp only [isVarArg, reduceCtorEq, Bool.false_eq_true] at ha
    rename_i x
    cases F with
    | zero => rfl
    | succ F =>
      simp only [Expr.evalRefArgListFuel, evalRefArg_var_unchecked,
        evalRefArgs_vars_unchecked ctx rest F _ hr]

/-- An internal call of locals runs alike in an `unchecked` block: its arguments are the locals'
values, and its callee runs checked. -/
theorem call_vars_unchecked (ctx : Context) (tbl : FunctionTable) (j : Nat) (rt : Runtime)
    (targets : List String) (callee : String) (args : List Expr) (h : args.all isVarArg = true) :
    Stmt.eval j tbl { ctx with checked := false } rt (.internalCall targets callee args) =
      Stmt.eval j tbl ctx rt (.internalCall targets callee args) := by
  cases j with
  | zero => rw [Stmt.eval, Stmt.eval]
  | succ j =>
    have hargs : Expr.evalRefArgList { ctx with checked := false } rt args =
        Expr.evalRefArgList ctx rt args :=
      evalRefArgs_vars_unchecked ctx args _ rt h
    rw [Stmt.eval, Stmt.eval]
    simp only [hargs]

theorem eval_wrapReadL (ρ : Val) (E : EraseEnv) (ctx : Context) (rt : Runtime) (S : SymState)
    (hrel : StmtRel ρ E ctx rt S) {e : Expr} {v : WExpr} (h : wrapReadL S e = some v) :
    Expr.eval { ctx with checked := false } rt e = .done (.ok (.word (v.eval ρ), rt)) := by
  have hloc : ∀ x e, S.word? x = some e → rt.lookupLocal? x = some (.word (e.eval ρ)) :=
    fun x e he => hrel.expr.locals x e he
  unfold wrapReadL at h
  split at h
  · rename_i n
    simp only [Option.some.injEq] at h
    subst h
    have h0 := eval_erase ρ E.fields ctx rt S hrel.expr (.word n) [] (.lit n) _
      (by simp [eraseExpr]) (Nat.lt_succ_self _)
    have h1 : Expr.eval { ctx with checked := false } rt (.word n) = Expr.eval ctx rt (.word n) := by
      unfold Expr.eval
      simp only [Expr.orderFuel]
      rw [Expr.evalFuel, Expr.evalFuel]
    rw [h1]
    unfold Expr.eval
    rw [h0]
    simp [exprResult]
  · simp only [Option.some.injEq] at h
    subst h
    have h0 := eval_erase ρ E.fields ctx rt S hrel.expr .caller [] S.caller _
      (by simp [eraseExpr]) (Nat.lt_succ_self _)
    have h1 : Expr.eval { ctx with checked := false } rt .caller = Expr.eval ctx rt .caller := by
      unfold Expr.eval
      simp only [Expr.orderFuel]
      rw [Expr.evalFuel, Expr.evalFuel]
    rw [h1]
    unfold Expr.eval
    rw [h0]
    simp [exprResult]
  · unfold Expr.eval
    exact eval_wrapRead ρ _ rt S rfl hloc _ v _ h (Nat.lt_succ_self _)

theorem declUOk_coerce {ty : Ty} {v : WExpr} (ρ : Val) (h : declUOk ty v = true) :
    ty.coerceValue? (.word (v.eval ρ)) = some (.word (v.eval ρ)) := by
  unfold declUOk at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact (wordTy_coerce h _).1
  · split at h
    · rename_i n
      simp only [decide_eq_true_eq] at h
      have hv : (WExpr.lit n).eval ρ = n % wordSize := rfl
      rw [hv]
      rcases (by omega : n % wordSize = 0 ∨ n % wordSize = 1) with h0 | h0 <;>
        simp [Ty.coerceValue?, h0, wordEq, norm0, norm1]
    · simp at h

/-- The argument declarations of an `unchecked` call (`declsU`), each a new local. -/
theorem eval_declsU (ρ : Val) (E : EraseEnv) (ctx : Context) (m : Nat) :
    ∀ (ds : List Stmt) (S S2 : SymState) (rt : Runtime), StmtRel ρ E ctx rt S → declsU S ds = some S2 →
      ∃ rt2, (∀ rest, Stmt.evalList (m + 1) E.tbl { ctx with checked := false } rt (ds ++ rest) =
        Stmt.evalList (m + 1) E.tbl { ctx with checked := false } rt2 rest) ∧ StmtRel ρ E ctx rt2 S2
  | [], S, S2, rt, hrel, h => by
    simp only [declsU, Option.some.injEq] at h
    subst h
    exact ⟨rt, fun _ => rfl, hrel⟩
  | d :: ds, S, S2, rt, hrel, h => by
    cases d
    all_goals first | (simp [declsU] at h; done) | skip
    rename_i ty x init
    cases init with
    | none => simp [declsU] at h
    | some e =>
      simp only [declsU, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨v, hv, h⟩ := h
      split at h
      case isFalse => simp at h
      rename_i hok0
      have hok : declUOk ty v = true ∧ S.tags.get x = .word := by simpa using hok0
      have hrel' : StmtRel ρ E ctx (rt.declareLocal x (.word (v.eval ρ)))
          { S with scopes := S.scopes.declare x v } := by
        have hf : (rt.declareLocal x (.word (v.eval ρ))).locals =
            (S.scopes.declare x v).map (frameOfT ρ S.tags) := by
          rw [Runtime.declareLocal, hrel.frames]
          exact envT_declare ρ S.tags S.scopes x v hok.2
        exact { hrel with frames := hf }
      obtain ⟨rt2, hl, hrel2⟩ := eval_declsU ρ E ctx m ds _ S2 _ hrel' h
      refine ⟨rt2, fun rest => ?_, hrel2⟩
      have heval := eval_wrapReadL ρ E ctx rt S hrel hv
      have hco := declUOk_coerce ρ hok.1
      simp only [List.cons_append, Stmt.evalList]
      rw [Stmt.eval]
      simp only [heval, caught_done_ok, bind_done_ok, hco]
      exact hl rest

/-- The inner block of an `unchecked` call (`eraseUCall`), in the block of the block. -/
theorem eval_uncheckedC (ρ : Val) (E : EraseEnv) (ctx : Context) (j : Nat)
    (ihj : ∀ s S b, eraseStmt E j s S = some b → ∀ rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.eval j E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ))
    (ss : List Stmt) (S : SymState) (b : Br) (h : eraseUCall (eraseStmt E j) S ss = some b)
    (rt : Runtime) (hrel : StmtRel ρ E ctx rt S) :
    ∃ r, Stmt.eval (j + 3) E.tbl { ctx with checked := false } rt (.block [.block ss]) =
      .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ) := by
  unfold eraseUCall at h
  split at h
  case h_2 => simp at h
  rename_i names targets callee args rdecls hrev
  split at h
  case isFalse => simp at h
  rename_i hvars
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨S2, hS2, b0, hb0, b1, hb1, rfl⟩ := h
  have hss : ss = rdecls.reverse ++ [.captureReturn names (.internalCall targets callee args)] := by
    have := congrArg List.reverse hrev
    simpa using this
  subst hss
  have hrel2 := hrel.pushScope.pushScope
  obtain ⟨rt2, hdecls, hrel3⟩ :=
    eval_declsU ρ E ctx j rdecls.reverse S.push.push S2 rt.pushScope.pushScope hrel2 hS2
  obtain ⟨r0, hr0, hl0⟩ := ihj _ S2 b0 hb0 rt2 hrel3
  obtain ⟨c, hc, hce⟩ := Br.bindLeaf_eval ρ hb1
  obtain ⟨r1, hr1, hl1⟩ := capture_ok names r0 _ c hl0 hc
  have hcall := call_vars_unchecked ctx E.tbl j rt2 targets callee args hvars
  have hcap : Stmt.eval (j + 1) E.tbl { ctx with checked := false } rt2
      (.captureReturn names (.internalCall targets callee args)) = .done (.ok r1) := by
    rw [Stmt.eval]
    simp only [hcall, hr0, bind_done_ok]
    exact hr1
  refine ⟨(r1.mapRuntime Runtime.popScope).mapRuntime Runtime.popScope, ?_, ?_⟩
  · rw [Stmt.eval]
    simp only [Stmt.evalList]
    rw [Stmt.eval]
    simp only []
    rw [hdecls]
    simp only [Stmt.evalList, hcap, bind_done_ok]
    cases r1 <;> rfl
  · rw [Br.eval_mapS, Br.eval_mapS, hce]
    exact LeafRel.popScope (LeafRel.popScope hl1)

theorem eval_knownCond {ρ : Val} {fields : List StorageField} {ctx : Context}
    {rt : Runtime} {S : SymState} {c : Expr} {take : Bool} (hrel : ExprRel ρ fields ctx rt S)
    (h : knownCond fields S c = some take) :
    ∃ w, w < wordSize ∧ Expr.eval ctx rt c = .done (.ok (.word w, rt)) ∧
      (w != 0) = take := by
  simp only [knownCond, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, leaf, picked, h⟩ := h
  rw [← Br.eval_selected ρ b picked] at h
  rcases eval_cond ρ fields ctx rt S hrel c _ _ b _ hb (Nat.lt_succ_self _) with
      ⟨code, _, panic⟩ | ⟨w, hw, he, bind⟩
  · rw [panic] at h
    contradiction
  refine ⟨w, hw, he, ?_⟩
  rw [bind] at h
  by_cases hz : w = 0 <;> simp [Br.eval, hz] at h <;> simp [hz, h]

theorem eval_choice {ρ : Val} {E : EraseEnv} {ctx : Context} {n : Nat} {S : SymState}
    {c : Expr} {t e : Stmt} {b : Br} {rt : Runtime}
    {erase : Stmt → SymState → Option Br}
    (ih : ∀ s S b, erase s S = some b → ∀ rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.eval n E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ))
    (h : eraseChoice E.fields S c t e erase = some b) (hrel : StmtRel ρ E ctx rt S) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.ifElse c t e) = .done (.ok r) ∧
      LeafRel ρ E ctx r (b.eval ρ) := by
  unfold eraseChoice at h
  split at h
  · rename_i take ht
    obtain ⟨w, hw, run, rfl⟩ := eval_knownCond hrel.expr ht
    obtain ⟨r, hr, hl⟩ := ih _ _ _ h _ hrel
    refine ⟨r, ?_, hl⟩
    rw [Stmt.eval]
    simp only [run, caught_done_ok, bind_done_ok, Value.expectWord, norm_lt hw, wordTruthy]
    by_cases hw0 : w = 0 <;> simpa [hw0] using hr
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bt, hbt, be, hbe, hb⟩ := h
    rcases eval_cond ρ E.fields ctx rt S hrel.expr c bt be b _ hb (Nat.lt_succ_self _) with
      ⟨k, hk, hbk⟩ | ⟨w, hw, hk, hbw⟩
    · rw [Stmt.eval, hbk]
      simp only [Expr.eval, hk]
      exact ⟨_, rfl, rfl⟩
    · rw [Stmt.eval, hbw]
      simp only [Expr.eval, hk, caught_done_ok, bind_done_ok, Value.expectWord, norm_lt hw, wordTruthy]
      by_cases hv : w = 0
      · obtain ⟨r, hr, hl⟩ := ih e S be hbe rt hrel
        refine ⟨r, ?_, by simpa [hv] using hl⟩
        simp [hv, hr]
      · obtain ⟨r, hr, hl⟩ := ih t S bt hbt rt hrel
        refine ⟨r, ?_, by simpa [hv] using hl⟩
        simp [hv, hr]

/-- info: 'SolidCore.Refinement.Generic.eval_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_choice

theorem eval_stmt (ρ : Val) (E : EraseEnv) (ctx : Context) :
    ∀ n s S b, eraseStmt E n s S = some b → ∀ rt, StmtRel ρ E ctx rt S →
      ∃ r, Stmt.eval n E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ N ihs =>
  cases N with
  | zero => intro s S b h; simp [eraseStmt] at h
  | succ n =>
    have ih : ∀ s S b, eraseStmt E n s S = some b → ∀ rt, StmtRel ρ E ctx rt S →
        ∃ r, Stmt.eval n E.tbl ctx rt s = .done (.ok r) ∧ LeafRel ρ E ctx r (b.eval ρ) :=
      ihs n (Nat.lt_succ_self n)
    intro s S b h rt hrel
    cases s
    case skip =>
      simp only [eraseStmt, Option.some.injEq] at h
      subst h
      exact ⟨.normal rt, by rw [Stmt.eval]; rfl, hrel⟩
    case block ss =>
      simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b0, h0, rfl⟩ := h
      obtain ⟨r, hr, hl⟩ := eval_seq_of ρ E ctx n ih ss S.push b0 h0 rt.pushScope hrel.pushScope
      refine ⟨r.mapRuntime Runtime.popScope, ?_, ?_⟩
      · rw [Stmt.eval]
        simp only [hr, bind, EvmCompiler.Simulation.Interaction.bind]
        rfl
      · rw [Br.eval_mapS]
        exact hl.popScope
    case varDecl ty x init =>
      simp only [eraseStmt] at h
      split at h
      case isFalse =>
        split at h
        case h_3 =>
          split at h
          case isFalse => simp at h
          rename_i hc
          obtain ⟨hb, hnone⟩ := hc
          obtain rfl := b32Ty_spec hb
          cases init with
          | none =>
            simp only [Option.some.injEq] at h
            subst h
            refine ⟨.normal (rt.declareLocal x (.fixedBytes 32 0)), ?_, ?_⟩
            · rw [Stmt.eval]
              simp only [Ty.defaultValue]
              rfl
            · have hf : (rt.declareLocal x (.fixedBytes 32 0)).locals =
                  (S.scopes.declare x (.lit 0)).map (frameOfT ρ ((x, .bytes32) :: S.tags)) := by
                rw [Runtime.declareLocal, hrel.frames]
                exact envT_declare_fresh ρ S.tags S.scopes x .bytes32 (.lit 0) hnone
              exact { hrel with frames := hf }
          | some e =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨hv, he, rfl⟩ := h
            have heval : Expr.eval ctx rt e = .done (.ok (.fixedBytes 32 (hv.eval ρ), rt)) :=
              eval_eraseB32 hrel.expr he (Nat.lt_succ_self _)
            have hco : (Ty.fixedBytes 32).coerceValue? (.fixedBytes 32 (hv.eval ρ)) =
                some (.fixedBytes 32 (hv.eval ρ)) := by
              simp [Ty.coerceValue?, normWord, norm_lt (hv.eval_lt ρ)]
            rw [Stmt.eval]
            simp only [heval, caught_done_ok, bind_done_ok, hco]
            refine ⟨.normal (rt.declareLocal x (.fixedBytes 32 (hv.eval ρ))), rfl, ?_⟩
            have hf : (rt.declareLocal x (.fixedBytes 32 (hv.eval ρ))).locals =
                (S.scopes.declare x hv).map (frameOfT ρ ((x, .bytes32) :: S.tags)) := by
              rw [Runtime.declareLocal, hrel.frames]
              exact envT_declare_fresh ρ S.tags S.scopes x .bytes32 hv hnone
            exact { hrel with frames := hf }
        case h_2 =>
          split at h
          case isFalse => simp at h
          rename_i hxw
          cases init with
          | none =>
            simp only [Option.some.injEq] at h
            subst h
            refine ⟨.normal (rt.declareLocal x (.word 0)), ?_, ?_⟩
            · rw [Stmt.eval]
              simp only [Ty.defaultValue]
              rfl
            · have hf : (rt.declareLocal x (.word 0)).locals =
                  (S.scopes.declare x (.lit 0)).map (frameOfT ρ S.tags) := by
                rw [Runtime.declareLocal, hrel.frames]
                exact envT_declare ρ S.tags S.scopes x (.lit 0) hxw
              exact { hrel with frames := hf }
          | some e =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨gs, v⟩, he, h⟩ := h
            split at h
            case isFalse => simp at h
            rename_i hbv
            simp only [Option.some.injEq] at h
            subst h
            have hv1 : v.eval ρ ≤ 1 := by
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hbv
              rcases hbv with (hbv | hbv) | hbv
              · exact boolish_le ρ v hbv
              · cases v <;> simp_all [litBool, WExpr.eval]
              · exact Nat.le_trans (bound_sound hrel.facts v) hbv
            have hco : Ty.bool.coerceValue? (.word (v.eval ρ)) = some (.word (v.eval ρ)) := by
              rcases (show v.eval ρ = 0 ∨ v.eval ρ = 1 by omega) with h0 | h0 <;>
                simp [Ty.coerceValue?, h0, wordEq, norm0, norm1]
            have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
            rw [Stmt.eval]
            simp only [heval, caught_exprResult, guards_eval]
            guard_cases hg : gs.any (fun g => g.eval ρ != 0)
            simp only [bind_done_ok, hco]
            refine ⟨.normal (rt.declareLocal x (.word (v.eval ρ))), rfl, ?_⟩
            have hf : (rt.declareLocal x (.word (v.eval ρ))).locals =
                (S.scopes.declare x v).map (frameOfT ρ S.tags) := by
              rw [Runtime.declareLocal, hrel.frames, envT_declare ρ S.tags S.scopes x v hxw]
            exact { hrel with frames := hf }
        split at h
        case isFalse => simp at h
        rename_i hnone
        cases init with
        | none =>
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨.normal (rt.declareLocal x (.int 0)), ?_, ?_⟩
          · rw [Stmt.eval]
            simp only [Ty.defaultValue]
            rfl
          · have hf : (rt.declareLocal x (.int 0)).locals =
                (S.scopes.declare x (.lit 0)).map (frameOfT ρ ((x, .int) :: S.tags)) := by
              rw [Runtime.declareLocal, hrel.frames]
              exact envT_declare_fresh ρ S.tags S.scopes x .int (.lit 0) hnone
            exact { hrel with frames := hf }
        | some e =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨⟨gs, v⟩, he, rfl⟩ := h
          have heval : Expr.eval ctx rt e =
              if gs.any (fun g => g.eval ρ != 0) then .done (.error (.revert (.panic 0x11)))
              else .done (.ok (.int (v.eval ρ), rt)) :=
            eval_intG hrel e gs v _ he (Nat.lt_succ_self _)
          have hfc : failCode ρ gs = 0x11 := failCode_of_codes ρ (eraseIntG_codes S e he)
          rw [Stmt.eval]
          simp only [heval, guards_eval, hfc]
          by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
          · simp only [hg, ↓reduceIte, SolI.caught, bind_done_ok]
            exact ⟨.reverted rt (.panic 0x11), rfl, rfl⟩
          · simp only [hg, Bool.false_eq_true, ↓reduceIte, caught_done_ok, bind_done_ok]
            refine ⟨.normal (rt.declareLocal x (.int (v.eval ρ))), rfl, ?_⟩
            have hf : (rt.declareLocal x (.int (v.eval ρ))).locals =
                (S.scopes.declare x v).map (frameOfT ρ ((x, .int) :: S.tags)) := by
              rw [Runtime.declareLocal, hrel.frames]
              exact envT_declare_fresh ρ S.tags S.scopes x .int v hnone
            exact { hrel with frames := hf }
      rename_i hty'
      have hty := hty'.1
      have hxw := hty'.2
      have hco := fun v => (wordTy_coerce hty v).1
      have hdef := (wordTy_coerce hty 0).2
      cases init with
      | none =>
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨.normal (rt.declareLocal x (.word 0)), ?_, ?_⟩
        · rw [Stmt.eval]
          simp only [hdef]
          rfl
        · have hf : (rt.declareLocal x (.word 0)).locals =
              (S.scopes.declare x (.lit 0)).map (frameOfT ρ S.tags) := by
            rw [Runtime.declareLocal, hrel.frames]
            exact envT_declare ρ S.tags S.scopes x (.lit 0) hxw
          exact { hrel with frames := hf }
      | some e =>
        dsimp only at h
        split at h
        · rename_i op ret cleanup? target
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨⟨gs, v, S1⟩, he, rfl⟩ := h
          have htag1 := eraseIncDec_tags he
          have hinc := eval_incDecExpr ρ E ctx rt S hrel he
          rw [Stmt.eval, guards_eval]
          by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
          · simp only [hg, ↓reduceIte] at hinc ⊢
            rw [hinc]
            exact ⟨.reverted rt (.panic (failCode ρ gs)), rfl, rfl⟩
          · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hinc ⊢
            obtain ⟨rt1, hev, hrel1⟩ := hinc
            rw [hev]
            simp only [caught_done_ok, bind_done_ok, hco]
            refine ⟨.normal (rt1.declareLocal x (.word (v.eval ρ))), rfl, ?_⟩
            have hf : (rt1.declareLocal x (.word (v.eval ρ))).locals =
                (S1.scopes.declare x v).map (frameOfT ρ S1.tags) := by
              rw [Runtime.declareLocal, hrel1.frames, envT_declare ρ S1.tags S1.scopes x v (htag1 ▸ hxw)]
            exact { hrel1 with frames := hf }
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨⟨gs, v⟩, he, rfl⟩ := h
          have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
          rw [Stmt.eval]
          simp only [heval, caught_exprResult, guards_eval]
          guard_cases hg : gs.any (fun g => g.eval ρ != 0)
          simp only [bind_done_ok, hco]
          refine ⟨.normal (rt.declareLocal x (.word (v.eval ρ))), rfl, ?_⟩
          have hf : (rt.declareLocal x (.word (v.eval ρ))).locals =
              (S.scopes.declare x v).map (frameOfT ρ S.tags) := by
            rw [Runtime.declareLocal, hrel.frames, envT_declare ρ S.tags S.scopes x v hxw]
          exact { hrel with frames := hf }
    case emitEvent name es =>
      simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨decl, hdecl, t, ht, ⟨gs, svs⟩, hes, h⟩ := h
      split at h
      case isFalse => simp at h
      rename_i hok
      simp only [Option.some.injEq] at h
      subst h
      have hfind : ctx.eventDecl? name = some decl := by
        simp [Context.eventDecl?, hrel.events, hdecl]
      have hlist := eval_exprList ρ E.fields ctx rt S hrel.expr hes
      have hlog := emit_words ρ ctx rt hfind ht hrel.facts hok
      have heq : Stmt.eval (n + 1) E.tbl ctx rt (.emitEvent name es) =
          (do
            match ← (Expr.evalList ctx rt
                ((emitSchedule (emitFlags (some decl) es) es.length).filterMap
                  (fun i => es[i]?))).caught with
            | Except.ok (scheduled, runtime') =>
                match runtime'.materializeForValueUseList ctx
                    (unschedule (emitSchedule (emitFlags (some decl) es) es.length) scheduled
                      es.length) with
                | Except.ok values =>
                    match runtime'.emitEvent ctx name values with
                    | Except.ok updated => pure (Result.normal updated)
                    | Except.error err => pure (Result.reverted rt err)
                | Except.error err => pure (Result.reverted rt err)
            | Except.error err => pure (Result.reverted rt err)) := by
        rw [Stmt.eval]
        simp only [hfind]
        rfl
      rw [heq, hlist]
      rw [guards_eval]
      guard_cases hg : gs.any (fun g => g.eval ρ != 0)
      simp only [caught_done_ok, bind_done_ok, unschedule_map, materialize_words]
      obtain ⟨ev, rt', hrt, hev, hloc, hmem, hnext, hsto, hl⟩ := hlog
      simp only [hrt]
      refine ⟨.normal rt', rfl, ?_⟩
      exact { hrel with
        mem := fun id ws h => by simpa [Runtime.loadMemory?, hmem] using hrel.mem id ws h
        next := fun k hk => by rw [hnext]; exact hrel.next k hk
        frames := by rw [hloc, hrel.frames]
        store := fun k hk => by
          rw [← hrel.store k hk]
          simp only [State.loadSlot, hsto]
        logs := by
          rw [hev, List.map_append, hrel.logs, List.map_append]
          simp only [List.map_cons, List.map_nil, hl] }
    case captureReturn names body =>
      simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b0, hb0, h⟩ := h
      obtain ⟨r0, hr0, hl0⟩ := ih body S b0 hb0 rt hrel
      obtain ⟨c, hc, hce⟩ := Br.bindLeaf_eval ρ h
      obtain ⟨r, hr, hl⟩ := capture_ok names r0 (b0.eval ρ) c hl0 hc
      refine ⟨r, ?_, hce ▸ hl⟩
      rw [Stmt.eval]
      simp only [hr0, bind_done_ok]
      exact hr
    case internalCall targets callee args =>
      simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨fn, hfn, h⟩ := h
      split at h
      case isFalse =>
        split at h
        case isFalse =>
          split at h
          case isFalse =>
            split at h
            case isFalse => exact eval_callB ρ E ctx rt S hrel n ih hfn h
            rename_i hok
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨gs, vs⟩, hargs, h⟩ := h
            split at h
            case isFalse => simp at h
            rename_i hwb
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨b0, hb0, b1, hb1, rfl⟩ := h
            exact eval_callR ρ E ctx rt S hrel n ih hfn hok hargs hwb hb0 hb1
          rename_i hmok
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨⟨gs, vs⟩, hargs, b0, hb0, b1, hb1, rfl⟩ := h
          exact eval_callM ρ E ctx rt S hrel n ih hfn hmok hargs hb0 hb1
        rename_i hshape
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨vs, hvs, b0, hb0, hb1⟩ := h
        exact eval_callI ρ E ctx rt S hrel n ih hfn hshape.1.1 hshape.1.2 hshape.2 hvs hb0 hb1
      rename_i hshape
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨gs, vs⟩, hargs, b0, hb0, b1, hb1, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
      have hp : fn.params.all wordDecl = true := hshape.1.1
      have hr : fn.returns.all wordDecl = true := hshape.1.2
      have hvl : vs.length = fn.params.length := (eraseExprs_length hargs).trans hshape.2
      have hev := eval_refArgs ρ E.fields ctx rt S hrel.expr hargs
      rw [Stmt.eval]
      simp only [hev]
      rw [guards_eval]
      guard_cases hg : gs.any (fun g => g.eval ρ != 0)
      simp only [caught_done_ok, bind_done_ok, hfn, internalCallEnter?,
        initialFrame_words ρ fn vs hp hr hvl]
      have hctx : ({ ctx with checked := true } : Context) = ctx := by
        rw [show true = ctx.checked from hrel.checked.symm]
      have hrel0 : StmtRel ρ E ctx { rt with locals := [frameOf ρ (callFrame fn vs)] }
          { scopes := [callFrame fn vs], writes := S.writes, logs := S.logs, caller := S.caller, mem := S.mem, next := S.next } :=
        { hrel with frames := rfl }
      obtain ⟨r0, hr0, hl0⟩ := ih fn.body _ b0 hb0 _ hrel0
      rw [hctx, hr0, bind_done_ok]
      obtain ⟨c, hc, hce⟩ := Br.bindLeaf_eval ρ hb1
      rw [hce]
      exact finish_call hrel hr r0 _ c hl0 hc
    case panic code =>
      simp only [eraseStmt, Option.some.injEq] at h
      subst h
      exact ⟨.reverted rt (.panic code), by rw [Stmt.eval]; rfl, rfl⟩
    case requireStmt c r =>
      simp only [eraseStmt] at h
      refine eval_guardStmt hrel (fun x hx => ?_) h
      rw [Stmt.eval]
      simp only [hx, bind_done_ok]
      rcases x with err | ⟨value, rt'⟩
      · rfl
      · simp only
        cases value.expectWord with
        | error err => rfl
        | ok word =>
          simp only
          split
          · rfl
          · cases r <;> rfl
    case assertStmt c =>
      simp only [eraseStmt] at h
      refine eval_guardStmt hrel (fun x hx => ?_) h
      rw [Stmt.eval]
      simp only [hx, bind_done_ok]
      rcases x with err | ⟨value, rt'⟩
      · rfl
      · simp only
        cases value.expectWord with
        | error err => rfl
        | ok word =>
          simp only
          split <;> rfl
    case revertError r =>
      simp only [eraseStmt, Option.some.injEq] at h
      subst h
      exact ⟨.reverted rt (failOf r).data, by cases r <;> (rw [Stmt.eval]; rfl), rfl⟩

    case assign target e =>
      cases target
      case var x =>
        by_cases hxi : S.tags.get x = .int
        · simp only [eraseStmt, hxi, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at h
          obtain ⟨⟨gs, v⟩, he, L', hL', rfl⟩ := h
          exact eval_assignInt ρ E ctx rt S hrel n hxi he hL'
        by_cases hxb : S.tags.get x = .bytes32
        · simp only [eraseStmt, hxi, hxb, ↓reduceIte, reduceCtorEq] at h
          split at h
          · rename_i hh he
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨L', hL', rfl⟩ := h
            exact eval_assignB32 ρ E ctx rt S hrel n hxb he hL'
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨⟨id, ws, hh⟩, he, L', hL', rfl⟩ := h
            exact eval_assignB32Eff ρ E ctx rt S hrel n hxb he hL'
        simp only [eraseStmt, hxi, hxb, ↓reduceIte] at h
        split at h
        · rename_i op ret cleanup? target
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨⟨gs, v, S1⟩, he, L', hL', rfl⟩ := h
          obtain ⟨hxw, hL⟩ := SymState.setW_spec hL'
          obtain ⟨old, hold⟩ := Scopes.get?_of_set hL
          have hinc := eval_incDecExpr ρ E ctx rt S hrel he
          have htag1 := eraseIncDec_tags he
          have hmem : rt.lookupMemoryRef? x = none := by
            obtain ⟨old0, hold0⟩ := eraseIncDec_hasLocal he hold
            have hx' := hrel.expr.locals x old0 (by simp [SymState.word?, ← htag1, hxw, hold0])
            simp [Runtime.lookupMemoryRef?, hx']
          rw [Stmt.eval, guards_eval]
          simp only [LValue.wantsMemoryRefRhs, hmem, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
          · simp only [hg, ↓reduceIte] at hinc ⊢
            rw [hinc]
            exact ⟨.reverted rt (.panic (failCode ρ gs)), rfl, rfl⟩
          · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hinc ⊢
            obtain ⟨rt1, hev, hrel1⟩ := hinc
            have hx1 : rt1.lookupLocal? x = some (.word (old.eval ρ)) :=
              hrel1.expr.locals x old (by simp [SymState.word?, hxw, hold])
            have hbase1 : rt1.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx1]
            have hres1 : LValue.resolveWithRuntime (.var x) ctx rt1 = .done (.ok (.local x, rt1)) := by
              simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
                Expr.resolveLValueFuel, hbase1, hx1]
              rfl
            have hassign1 : rt1.assignLocal? x (.word (v.eval ρ)) =
                some { rt1 with locals := L'.map (frameOfT ρ S1.tags) } :=
              assignLocal_word hrel1.frames hxw hL
            rw [hev]
            simp only [caught_done_ok, bind_done_ok, hres1, ite_self, ResolvedLValue.write, hassign1,
              ResolvedLValue.asStoragePath?]
            exact ⟨.normal { rt1 with locals := L'.map (frameOfT ρ S1.tags) }, rfl, { hrel1 with frames := rfl }⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨⟨gs, v⟩, he, L', hL', rfl⟩ := h
          obtain ⟨hxw, hL⟩ := SymState.setW_spec hL'
          obtain ⟨old, hold⟩ := Scopes.get?_of_set hL
          have hx : rt.lookupLocal? x = some (.word (old.eval ρ)) :=
            hrel.expr.locals x old (by simp [SymState.word?, hxw, hold])
          have hmem : rt.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hx]
          have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
          have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
          have hres : LValue.resolveWithRuntime (.var x) ctx rt = .done (.ok (.local x, rt)) := by
            simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
              Expr.resolveLValueFuel, hbase, hx]
            rfl
          have hassign : rt.assignLocal? x (.word (v.eval ρ)) =
              some { rt with locals := L'.map (frameOfT ρ S.tags) } :=
            assignLocal_word hrel.frames hxw hL
          have hrel' : StmtRel ρ E ctx { rt with locals := L'.map (frameOfT ρ S.tags) }
              { S with scopes := L' } := { hrel with frames := rfl }
          rw [Stmt.eval]
          simp only [LValue.wantsMemoryRefRhs, hmem, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte, heval, caught_exprResult]
          rw [guards_eval]
          guard_cases hg : gs.any (fun g => g.eval ρ != 0)
          refine ⟨.normal { rt with locals := L'.map (frameOfT ρ S.tags) }, ?_, hrel'⟩
          split
          · split
            · simp_all
            · simp only [bind_done_ok, hres, caught_done_ok, ite_self, ResolvedLValue.write, hassign,
                ResolvedLValue.asStoragePath?]
              rfl
          · simp only [bind_done_ok, hres, caught_done_ok, ite_self, ResolvedLValue.write, hassign,
              ResolvedLValue.asStoragePath?]
            rfl
      case storageIndex x i =>
        simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨gs, v⟩, he, ⟨gi, key⟩, hi, h⟩ := h
        obtain ⟨sl, s, hst, hcp, hsl, rfl⟩ : ∃ (sl : WExpr) (s : Nat),
            rt.storeStorageIndexWithDeepClear ctx x (.word (key.eval ρ)) (.word (v.eval ρ)) =
              .ok { rt with state := rt.state.storeSlot s (v.eval ρ) } ∧
            rt.storeStorageBasePathWithDeepClear ctx (.field x) [.word (key.eval ρ)]
                (.word (v.eval ρ)) false =
              .ok { rt with state := rt.state.storeSlot s (v.eval ρ) } ∧
            sl.eval ρ = s % wordSize ∧
            b = guards (gs ++ gi) (.leaf (.normal { S with writes := S.writes.set sl v })) := by
          split at h
          · rename_i k hk
            simp only [Option.some.injEq] at h
            obtain ⟨f, hf, rfl⟩ := mapOf?_spec hrel.fields hk
            exact ⟨_, _, storeIndex_map hrel hk (key.eval_lt ρ) (v.eval_lt ρ),
              storeBase_map hrel hk (key.eval_lt ρ) (v.eval_lt ρ) false,
              by simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot], h.symm⟩
          · split at h
            · rename_i k hk
              split at h
              · rename_i hb
                simp only [Option.some.injEq] at h
                obtain ⟨f, hf, rfl⟩ := boolMapOf?_spec hrel.fields hk
                exact ⟨_, _, storeIndex_boolMap hrel hk (key.eval_lt ρ)
                  (Nat.le_trans (bound_sound hrel.facts v) hb),
                  storeBase_boolMap hrel hk (key.eval_lt ρ)
                    (Nat.le_trans (bound_sound hrel.facts v) hb) false,
                  by simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot], h.symm⟩
              · simp at h
            · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨⟨k, len⟩, ha, j, hj, h⟩ := h
              split at h
              · rename_i hc
                obtain ⟨rfl, hjl⟩ := hc
                simp only [Option.some.injEq] at h
                obtain rfl : key = .lit j := by
                  cases key <;> simp only [litOf?, Option.some.injEq, reduceCtorEq] at hj
                  exact congrArg WExpr.lit hj
                obtain ⟨f, hf, rfl⟩ := arrOf?_spec hrel.fields ha
                have hfit : f.slot + len ≤ wordSize := hf.fits
                have hsum : f.slot + j < wordSize :=
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjl _) hfit
                have hjw : j < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_left j f.slot) hsum
                have hl : (WExpr.lit j).eval ρ = j := Nat.mod_eq_of_lt hjw
                refine ⟨_, _, ?_, ?_, rfl, h.symm⟩
                · rw [hl]
                  exact storeIndex_arr hrel ha hjl (v.eval_lt ρ)
                · rw [hl]
                  exact storeBase_arr hrel ha hjl (v.eval_lt ρ) false
              · simp at h
        have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
        have hres := resolve_storageIndex ρ E.fields ctx rt S hrel.expr x hi
        have hw := hrel.write sl v
        rw [hsl, storeSlot_mod] at hw
        rw [Stmt.eval]
        simp only [LValue.wantsMemoryRefRhs, Bool.false_eq_true, ↓reduceIte, heval, caught_exprResult]
        rw [guards_eval]
        simp only [any_append]
        guard_cases hg : gs.any (fun g => g.eval ρ != 0)
        simp only [bind_done_ok, hres]
        guard_cases hgi : gi.any (fun g => g.eval ρ != 0)
        simp only [bind_done_ok, ResolvedLValue.write, ResolvedLValue.asStoragePath?, hst, hcp,
          ite_self]
        exact ⟨_, rfl, hw⟩
      case index base i2 =>
        cases base
        case var p =>
          cases ht : S.ref? p with
          | none =>
            cases hpt0 : S.ptr? p with
            | some pr =>
              obtain ⟨ns, m⟩ := pr
              simp only [eraseStmt, ht, hpt0, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨⟨gs, v⟩, he, ⟨gi, key⟩, hi, j, hj, off, hoff, h⟩ := h
              have hpt := hpt0
              split at h
              · rename_i hc
                obtain ⟨rfl, hjw⟩ := hc
                simp only [Option.some.injEq] at h
                subst h
                obtain rfl : key = .lit j := by
                  cases key <;> simp only [litOf?, Option.some.injEq, reduceCtorEq] at hj
                  exact congrArg WExpr.lit hj
                have hl : (WExpr.lit j).eval ρ = j := Nat.mod_eq_of_lt hjw
                obtain ⟨-, hm, -, -⟩ := ptr?_spec hpt
                have hp := lookup_ptr hrel.frames hpt
                have hbase : rt.lookupStorageBase? p = some (.slot m (ptrLayout ns)) := by
                  simp [Runtime.lookupStorageBase?, hp]
                have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
                have hres : (LValue.resolveWithRuntime (.index (.var p) i2) ctx rt).caught =
                    .done (.ok (.ok (.storageSlotPath m (ptrLayout ns) [.word j], rt))) := by
                  simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel]
                  rw [Expr.resolveLValueFuel, Expr.resolveLValueFuel]
                  simp only [hbase, pure, EvmCompiler.Simulation.Interaction.pure, bind_done_ok,
                    eval_erase ρ E.fields ctx rt S hrel.expr i2 [] (.lit j) (1 + i2.orderFuel + 1) hi
                      (by omega), exprResult, List.any_nil, Bool.false_eq_true, ↓reduceIte, hl]
                  rfl
                have hst := storePtr (ctx := ctx) (rt := rt) hm hjw hoff (v.eval_lt ρ)
                have hcp := storeBase_ptr (ctx := ctx) (rt := rt) hm hjw hoff (v.eval_lt ρ) false
                have hw := hrel.write (.lit ((m + off) % wordSize)) v
                simp only [WExpr.eval, Nat.mod_mod] at hw
                rw [Stmt.eval]
                simp only [LValue.wantsMemoryRefRhs, LValue.toExpr, Expr.hasStorageRoot,
                  Expr.hasStorageRefRoot, hbase, Option.isSome_some, Bool.false_or, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, heval, caught_exprResult]
                rw [guards_eval]
                simp only [List.append_nil]
                guard_cases hg : gs.any (fun g => g.eval ρ != 0)
                simp only [bind_done_ok, hres, ResolvedLValue.write, ResolvedLValue.asStoragePath?,
                  hst, hcp, ite_self]
                exact ⟨_, rfl, hw⟩
              · simp at h
            | none =>
              simp only [eraseStmt, ht, hpt0, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨id, hid, ws, hws, j, hj, ⟨gs, v⟩, he, h⟩ := h
              split at h
              · rename_i hc
                obtain ⟨hplain, hjl, hjw⟩ := hc
                simp only [Option.some.injEq] at h
                subst h
                obtain rfl : i2 = .word j := by
                  cases i2 <;> simp only [wordLit?, Option.some.injEq, reduceCtorEq] at hj
                  exact congrArg Expr.word hj
                have hl := hrel.expr.mrefs p id hid
                have hm := hrel.mem id ws hws
                have hbase : rt.lookupStorageBase? p = none := by
                  simp [Runtime.lookupStorageBase?, hl]
                have hrhs := eval_memPreserving ρ E.fields ctx rt S hrel.expr he hplain
                have hres : (LValue.resolveWithRuntime (.index (.var p) (.word j)) ctx rt).caught =
                    .done (.ok (.ok (.valueIndex (.memoryCell id) j, rt))) := by
                  simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr,
                    Expr.orderFuel]
                  rw [Expr.resolveLValueFuel, Expr.resolveLValueFuel]
                  simp only [hbase, hl, pure, EvmCompiler.Simulation.Interaction.pure, bind_done_ok]
                  rw [Expr.evalFuel]
                  simp [hbase, hl, Value.expectWord, normWord, norm_lt hjw,
                    ResolvedLValue.readRaw, pure, EvmCompiler.Simulation.Interaction.pure, bind,
                    EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
                    SolI.ofExcept, Except.bind]
                  rfl
                have hw : ∀ w : WExpr, ResolvedLValue.write ctx rt (.valueIndex (.memoryCell id) j)
                    (.word (w.eval ρ)) =
                      .ok { rt with memory := (MemoryMap.insertLoop rt.memory id (memArr ρ (ws.set j w))) } := by
                  intro w
                  have hsv := storedValue_arr ρ rt (ws.set j w)
                  have hup := listUpdateAt?_map (fun w : WExpr => Value.word (w.eval ρ)) w ws j hjl
                  simp only [Runtime.loadMemory?] at hm
                  simp [ResolvedLValue.write, ResolvedLValue.read, ResolvedLValue.readRaw,
                    ResolvedLValue.writeContainer, Runtime.loadMemory?, hm, Runtime.derefMemoryValue,
                    Runtime.memoryStoreValue, Value.isMemoryObject, Value.setIndex?, memArr,
                    listGet?_map, List.getElem?_eq_getElem hjl, normWord, norm_lt hjw, hup,
                    Runtime.storeMemory?, bind, Except.bind, pure, Except.pure] at hsv ⊢
                  all_goals simp [hsv]
                have hrel' : StmtRel ρ E ctx
                    { rt with memory := (MemoryMap.insertLoop rt.memory id (memArr ρ (ws.set j v))) }
                    { S with mem := (id, ws.set j v) :: S.mem } :=
                  { hrel with
                    mem := fun id' ws' h' => by
                      simpa [Runtime.loadMemory?] using memRel_insert hrel.mem id (ws.set j v) id' ws' h'
                    next := fun k hk => hrel.next k hk }
                rw [Stmt.eval]
                simp only [LValue.wantsMemoryRefRhs, LValue.toExpr, Expr.hasStorageRoot,
                  Expr.hasStorageRefRoot, hbase, Option.isSome_none, Bool.false_or, Bool.not_false,
                  ↓reduceIte, hrhs, caught_exprResult]
                rw [guards_eval]
                guard_cases hg : gs.any (fun g => g.eval ρ != 0)
                simp only [bind_done_ok, hres, ResolvedLValue.asStoragePath?, hw, ite_self]
                exact ⟨_, rfl, hrel'⟩
              · simp at h
          | some t =>
          simp only [eraseStmt, ht, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨k, len⟩, ha, ⟨gs, v⟩, he, ⟨gi, key⟩, hi, j, hj, h⟩ := h
          split at h
          · rename_i hc
            obtain ⟨rfl, hjl⟩ := hc
            simp only [Option.some.injEq] at h
            subst h
            obtain rfl : key = .lit j := by
              cases key <;> simp only [litOf?, Option.some.injEq, reduceCtorEq] at hj
              exact congrArg WExpr.lit hj
            obtain ⟨f, hf, rfl⟩ := arrOf?_spec hrel.fields ha
            have hfit : f.slot + len ≤ wordSize := hf.fits
            have hsum : f.slot + j < wordSize :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjl _) hfit
            have hjw : j < wordSize := Nat.lt_of_le_of_lt (Nat.le_add_left j f.slot) hsum
            have hl : (WExpr.lit j).eval ρ = j := Nat.mod_eq_of_lt hjw
            have hp := hrel.expr.refs p t ht
            have hbase : rt.lookupStorageBase? p = some (.field t) := by
              simp [Runtime.lookupStorageBase?, hp]
            have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
            have hres := resolve_ptrIndex ρ E.fields ctx rt S hrel.expr ht hi
            rw [hl] at hres
            have hst := storeIndex_arr hrel ha hjl (v.eval_lt ρ)
            have hcp := storeBase_arr hrel ha hjl (v.eval_lt ρ) false
            have hw := hrel.write (.lit (f.slot + j)) v
            simp only [WExpr.eval, Nat.mod_eq_of_lt hsum] at hw
            rw [Stmt.eval]
            simp only [LValue.wantsMemoryRefRhs, LValue.toExpr, Expr.hasStorageRoot,
              Expr.hasStorageRefRoot, hbase, Option.isSome_some, Bool.false_or, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, heval, caught_exprResult]
            rw [guards_eval]
            simp only [List.append_nil]
            guard_cases hg : gs.any (fun g => g.eval ρ != 0)
            simp only [bind_done_ok, hres, ResolvedLValue.write, ResolvedLValue.asStoragePath?, hst,
              hcp, ite_self]
            exact ⟨_, rfl, hw⟩
          · simp at h
        case storageIndex x i1 =>
          simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨k, hk, ⟨gs, v⟩, he, ⟨g1, k1⟩, h1, ⟨g2, k2⟩, h2, rfl⟩ := h
          obtain ⟨f, hf, rfl⟩ := map2Of?_spec hrel.fields hk
          have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
          have hres := resolve_index2 ρ E.fields ctx rt S hrel.expr x h1 h2
          simp only [any_append] at hres
          have hsl : (mkHash k2 (mkHash k1 (.lit f.slot))).eval ρ =
              solHash (k2.eval ρ) (solHash (k1.eval ρ) f.slot) % wordSize := by
            simp only [mkHash_eval hrel.hash, WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot,
              Nat.mod_eq_of_lt (solHash_lt _ _)]
          have hw := hrel.write (mkHash k2 (mkHash k1 (.lit f.slot))) v
          rw [hsl, storeSlot_mod] at hw
          have hst := storePath_map2 hrel hk (k1.eval_lt ρ) (k2.eval_lt ρ) (v.eval_lt ρ)
          have hcp := storeBase_map2 hrel hk (k1.eval_lt ρ) (k2.eval_lt ρ) (v.eval_lt ρ) false
          rw [Stmt.eval]
          simp only [LValue.wantsMemoryRefRhs, LValue.toExpr, Expr.hasStorageRoot, Bool.true_or,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, heval, caught_exprResult]
          rw [guards_eval]
          simp only [any_append]
          guard_cases hg : gs.any (fun g => g.eval ρ != 0)
          simp only [bind_done_ok, hres]
          guard_cases hgi : (g1.any (fun g => g.eval ρ != 0) || g2.any (fun g => g.eval ρ != 0))
          simp only [bind_done_ok, ResolvedLValue.write, ResolvedLValue.asStoragePath?, hst, hcp,
            ite_self]
          exact ⟨_, rfl, hw⟩
        all_goals simp [eraseStmt] at h
      case storage x =>
        have hres : LValue.resolveWithRuntime (.storage x) ctx rt =
            .done (.ok (.storageField x, rt)) := by
          simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
            Expr.resolveLValueFuel]
          rfl
        cases hk : storeFieldOf? E.fields x with
        | some p =>
          obtain ⟨k, off, bytes⟩ := p
          simp only [eraseStmt, hk] at h
          split at h
          · rename_i op ret cleanup? target
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨⟨gs, v, S1⟩, he, rfl⟩ := h
            obtain ⟨f, hfx, rfl, rfl, rfl⟩ := storeFieldOf?_spec hrel.fields hk
            have hinc := eval_incDecExpr ρ E ctx rt S hrel he
            rw [Stmt.eval, guards_eval]
            simp only [LValue.wantsMemoryRefRhs, Bool.false_eq_true, ↓reduceIte]
            by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
            · simp only [hg, ↓reduceIte] at hinc ⊢
              rw [hinc]
              exact ⟨.reverted rt (.panic (failCode ρ gs)), rfl, rfl⟩
            · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hinc ⊢
              obtain ⟨rt1, hev, hrel1⟩ := hinc
              have hres1 : LValue.resolveWithRuntime (.storage x) ctx rt1 =
                  .done (.ok (.storageField x, rt1)) := by
                simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
                  Expr.resolveLValueFuel]
                rfl
              rw [hev]
              refine ⟨.normal _, ?_, hrel1.writeLitK hfx.slot _ v _ _⟩
              simp only [caught_done_ok, bind_done_ok, hres1, ResolvedLValue.write,
                hrel1.storeField_w hfx v, ite_self]
              rfl
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨⟨gs, v⟩, he, rfl⟩ := h
            obtain ⟨f, hfx, rfl, rfl, rfl⟩ := storeFieldOf?_spec hrel.fields hk
            have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
            rw [Stmt.eval]
            simp only [LValue.wantsMemoryRefRhs, Bool.false_eq_true, ↓reduceIte, heval, caught_exprResult]
            rw [guards_eval]
            guard_cases hg : gs.any (fun g => g.eval ρ != 0)
            refine ⟨.normal _, ?_, hrel.writeLitK hfx.slot _ v _ _⟩
            simp only [bind_done_ok, hres, caught_done_ok, ResolvedLValue.write, hrel.storeField_w hfx v,
              ite_self]
            rfl
        | none =>
          simp only [eraseStmt, hk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨k, off⟩, hkb, ⟨gs, v⟩, he, h⟩ := h
          split at h
          case isFalse => simp at h
          rename_i hb
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨f, hfx, rfl, rfl⟩ := boolFieldOf?_spec hrel.fields hkb
          have hv1 : v.eval ρ ≤ 1 := Nat.le_trans (bound_sound hrel.facts v) hb
          have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
          rw [Stmt.eval]
          simp only [LValue.wantsMemoryRefRhs, Bool.false_eq_true, ↓reduceIte, heval, caught_exprResult]
          rw [guards_eval]
          guard_cases hg : gs.any (fun g => g.eval ρ != 0)
          refine ⟨.normal _, ?_, hrel.writeLitK hfx.slot _ v _ _⟩
          simp only [bind_done_ok, hres, caught_done_ok, ResolvedLValue.write, hrel.bool_w hfx v hv1,
            ite_self]
          rfl
      all_goals simp [eraseStmt] at h
    case returnValues es =>
      simp only [eraseStmt] at h
      split at h
      · rename_i hh hen
        simp only [Option.some.injEq] at h
        subst h
        have hl := eval_returnEnc hrel.expr hen
        rw [Stmt.eval]
        simp only [hl]
        exact ⟨.returned rt [Tag.bytes32.val (hh.eval ρ)], rfl, hrel, rfl⟩
      split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨⟨gs, v, S1⟩, he, rfl⟩ := h
        have hinc := eval_incDecExpr ρ E ctx rt S hrel he
        have hret1 : ∀ op ret cleanup? target,
            Expr.evalReturnList ctx rt [.incDec op ret cleanup? target] =
              (do let (val, rt1) ← Expr.eval ctx rt (.incDec op ret cleanup? target)
                  pure ([val], rt1)) := fun _ _ _ _ => by
          simp only [Expr.evalReturnList, Expr.listEvalFuel, Expr.evalReturnListFuel,
            Expr.evalReturnValue, bind, EvmCompiler.Simulation.Interaction.bind,
            pure, EvmCompiler.Simulation.Interaction.pure]
        rw [Stmt.eval]
        simp only [hret1, guards_eval]
        by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
        · simp only [hg, ↓reduceIte] at hinc ⊢
          simp only [hinc, bind, EvmCompiler.Simulation.Interaction.bind, SolI.caught]
          exact ⟨.reverted rt (.panic (failCode ρ gs)), rfl, rfl⟩
        · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hinc ⊢
          obtain ⟨rt1, hev, hrel1⟩ := hinc
          simp only [hev, bind, EvmCompiler.Simulation.Interaction.bind, pure,
            EvmCompiler.Simulation.Interaction.pure, caught_done_ok]
          exact ⟨.returned rt1 [.word (v.eval ρ)], rfl, hrel1, rfl⟩
      split at h
      · rename_i gs vs hes
        simp only [Option.some.injEq] at h
        subst h
        have hl := eval_returnList ρ E.fields ctx rt S hrel.expr hes
        rw [Stmt.eval]
        simp only [hl, guards_eval]
        guard_cases hg : gs.any (fun g => g.eval ρ != 0)
        exact ⟨.returned rt (vs.map fun e => Value.word (e.eval ρ)), rfl, hrel, (retVals_nil ρ vs).symm⟩
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨⟨gs, vs⟩, hvs, rfl⟩ := h
        have hl := eval_returnList_intG ρ E ctx rt S hrel hvs
        have hfc : failCode ρ gs = 0x11 := failCode_of_codes ρ (eraseIntGs_codes hvs)
        rw [Stmt.eval]
        simp only [hl, guards_eval, hfc]
        by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
        · simp only [hg, ↓reduceIte]
          exact ⟨.reverted rt (.panic 0x11), rfl, rfl⟩
        · simp only [hg, Bool.false_eq_true, ↓reduceIte]
          exact ⟨.returned rt (vs.map fun e => Value.int (e.eval ρ)), rfl, hrel, (retVals_ints ρ vs).symm⟩
    case ifElse c t e =>
      rw [eraseStmt] at h
      exact eval_choice ih h hrel
    case exprStmt ex =>
      cases ex
      case incDec op ret cleanup? target =>
        simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨⟨gs, _, S'⟩, he, rfl⟩ := h
        have hinc := eval_incDecExpr ρ E ctx rt S hrel he
        rw [Stmt.eval, guards_eval]
        by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
        · simp only [hg, ↓reduceIte] at hinc ⊢
          rw [hinc]
          exact ⟨.reverted rt (.panic (failCode ρ gs)), rfl, rfl⟩
        · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hinc ⊢
          obtain ⟨rt1, hev, hrel1⟩ := hinc
          rw [hev]
          exact ⟨.normal rt1, rfl, hrel1⟩

      case assignment op? cleanup? target rhs =>
        cases target
        case storageRead m x idx =>
          cases m
          case element =>
            rcases idx with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> rcases op? with _ | op <;>
              rcases cleanup? with _ | c
            all_goals first | (simp [eraseStmt] at h; done) | skip
            cases c <;> (try (simp [eraseStmt] at h; done))
            simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨k, hk, ⟨gs, v⟩, hv, ⟨gi, key⟩, hi, o, ho, cg, hcg, rfl⟩ := h
            exact eval_mapAssign ρ E ctx rt S hrel n hk hv hi ho hcg
          all_goals cases idx <;> simp only [eraseStmt] at h
          all_goals first | (simp at h; done) | skip
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨k, off, bytes⟩, hk, ⟨gs, v⟩, hv, h⟩ := h
          obtain ⟨f, hfx, rfl, rfl, rfl⟩ := fieldOf?_spec hrel.fields hk
          obtain ⟨hread, hst⟩ := hrel.field_rw hfx
          cases op? <;> cases cleanup? <;> simp only [Option.some.injEq, reduceCtorEq] at h
          case none.none =>
            subst h
            have heval := eval_erase ρ E.fields ctx rt S hrel.expr rhs gs v
              ((Expr.storageRead .header x []).orderFuel + rhs.orderFuel + 1) hv (by omega)
            have hres : Expr.resolveLValueFuel ((Expr.storageRead .header x []).orderFuel +
                rhs.orderFuel + 1) ctx rt (.storageRead .header x []) =
                .done (.ok (.storageField x, rt)) := by
              simp [Expr.orderFuel, Expr.listEvalFuel, Expr.resolveLValueFuel]
              rfl
            rw [Stmt.eval]
            simp only [Expr.eval, Expr.orderFuel] at heval hres ⊢
            generalize Expr.listEvalFuel [] + 1 + rhs.orderFuel + 1 = F at heval hres ⊢
            rw [Expr.evalFuel]
            simp only [heval, bind_exprResult, hres, bind_done_ok]
            rw [guards_eval]
            guard_cases hg : gs.any (fun g => g.eval ρ != 0)
            simp only [ResolvedLValue.write, hst v]
            exact ⟨_, rfl, hrel.writeFieldK hfx v⟩
          case some.some op c =>
            cases c <;> simp only [reduceCtorEq] at h
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨o, ho, cg, hcg, rfl⟩ := h
            simpa only [List.append_nil] using eval_compound ρ E ctx rt S hrel n (gi := [])
              (S' := fun w => { S with
                writes := S.writes.set (.lit f.slot)
                  (writeFieldK E.facts f.slot (S.writes.read (.lit f.slot)) w f.packedOffset f.packedBytes) })
              hv (fun F hF => by
                obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
                simp [Expr.resolveLValueFuel] <;> rfl)
              ho hcg hread (fun w => hst w _) (fun w => hrel.writeFieldK hfx w)
        all_goals simp [eraseStmt, eraseExpr] at h
        all_goals simp [eraseStmt, eraseExpr] at h
      all_goals
        simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨⟨gs, v⟩, he, rfl⟩ := h
        exact eval_exprStmt ρ E ctx rt S n hrel he
    case unchecked body =>
      unfold eraseStmt at h
      dsimp only at h
      split at h
      case isFalse => simp at h
      rename_i hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      cases hu : eraseUnchecked S body with
      | some b' =>
        simp only [hu, Option.orElse, Option.some.injEq] at h
        subst h
        obtain ⟨r, hr, hl⟩ := eval_unchecked ρ E ctx k body S b' hu rt hrel
        exact ⟨r, by rw [Stmt.eval]; exact hr, hl⟩
      | none =>
        simp only [hu, Option.orElse] at h
        cases hi : eraseUncheckedI S body with
        | some b' =>
          simp only [hi, Option.orElse, Option.some.injEq] at h
          subst h
          obtain ⟨r, hr, hl⟩ := eval_uncheckedI ρ E ctx k body S b' hi rt hrel
          exact ⟨r, by rw [Stmt.eval]; exact hr, hl⟩
        | none =>
          simp only [hi, Option.orElse] at h
          cases hw : eraseUncheckedW E S body with
          | some b' =>
            simp only [hw, Option.orElse, Option.some.injEq] at h
            subst h
            obtain ⟨r, hr, hl⟩ := eval_uncheckedW ρ E ctx k body S b' hw rt hrel
            exact ⟨r, by rw [Stmt.eval]; exact hr, hl⟩
          | none =>
            simp only [hw, Option.orElse] at h
            cases k with
            | zero => simp at h
            | succ j =>
              split at h
              · rename_i k' ss heq
                obtain rfl : j = k' := by omega
                obtain ⟨r, hr, hl⟩ := eval_uncheckedC ρ E ctx j (ihs j (by omega)) ss S b h rt hrel
                exact ⟨r, by rw [Stmt.eval]; exact hr, hl⟩
              · simp at h
    case memoryVarDecl ty x init =>
      cases init with
      | none =>
        simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨nw, hnw, k, hk, h⟩ := h
        split at h
        case isFalse => simp at h
        rename_i hc
        obtain ⟨hnone, hkw⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        obtain rfl := fixedWords?_spec hnw
        have hnext := hrel.next k hk
        set rt1 := (rt.allocMemory (.fixedArray (List.replicate nw (.word 0)))).1 with hrt1
        have hdecl : rt.declareMemoryLocal (.fixedArray nw .uint256) x
            (Ty.fixedArray nw .uint256).defaultValue = some (rt1.declareLocal x (.memoryRef k)) := by
          have hz := storedValue_arr ρ rt (List.replicate nw (.lit 0))
          rw [memArr_zeros] at hz
          simp [Runtime.declareMemoryLocal, Ty.defaultValue, Ty.coerceValue?, coerceList_zeros, hz,
            hrt1, Runtime.allocMemory, hnext, bind, Option.bind]
        refine ⟨.normal (rt1.declareLocal x (.memoryRef k)), ?_, ?_⟩
        · rw [Stmt.eval]
          simp only [hdecl]
          rfl
        · have hf : (rt1.declareLocal x (.memoryRef k)).locals =
              (S.scopes.declare x (.lit k)).map (frameOfT ρ ((x, .mref) :: S.tags)) := by
            have := envT_declare_fresh ρ S.tags S.scopes x .mref (.lit k) hnone
            simp only [Tag.val, WExpr.eval, Nat.mod_eq_of_lt hkw] at this
            simp only [Runtime.declareLocal, hrt1, Runtime.allocMemory, hrel.frames]
            exact this
          have hm := memRel_insert hrel.mem k (List.replicate nw (.lit 0))
          rw [memArr_zeros] at hm
          exact { hrel with frames := hf
                            mem := fun id ws h => by
                              have := hm id ws h
                              simpa [Runtime.loadMemory?, Runtime.declareLocal, hrt1,
                                Runtime.allocMemory, hnext] using this
                            next := fun k' hk' => by
                              simp only [Option.some.injEq] at hk'
                              subst hk'
                              simp [Runtime.declareLocal, hrt1, Runtime.allocMemory, hnext] }
      | some ie =>
        cases ie
        case var a =>
          by_cases hta : S.tags.get a = .tup1
          · simp only [eraseStmt, hta, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨va, hva, k, hk, h⟩ := h
            split at h
            case isFalse => simp at h
            rename_i hc
            obtain ⟨hty, hnone, hkw, hmk⟩ := hc
            simp only [Option.some.injEq] at h
            subst h
            obtain rfl := tup1Ty_spec hty
            have hnext := hrel.next k hk
            have hla : rt.lookupLocal? a = some (Tag.tup1.val (va.eval ρ)) := by
              simp [Runtime.lookupLocal?, hrel.frames, envT_lookup, hva, hta]
            have hmr : Expr.memoryRefOrValue ctx rt (.var a) =
                .done (.ok (none, some (Tag.tup1.val (va.eval ρ)), rt)) := by
              unfold Expr.memoryRefOrValue
              rw [Expr.memoryRefOrValueFuel]
              simp [Runtime.lookupMemoryRef?, hla, Expr.evalFuel, Runtime.lookupStorageBase?,
                Runtime.derefMemoryValue, Tag.val, pure, EvmCompiler.Simulation.Interaction.pure, bind,
                EvmCompiler.Simulation.Interaction.bind, liftM, monadLift, MonadLift.monadLift,
                SolI.ofExcept]
            set rt1 := (rt.allocMemory (Tag.tup1.val (va.eval ρ))).1 with hrt1
            have hdecl : rt.declareMemoryLocal (.tuple [.uint256]) x (Tag.tup1.val (va.eval ρ)) =
                some (rt1.declareLocal x (.memoryRef k)) := by
              simp [Runtime.declareMemoryLocal, Tag.val, Ty.coerceValue?, Ty.coerceTupleValues?,
                Runtime.memoryStoredValue, Runtime.memoryStoredValues, Value.isMemoryObject, hrt1,
                Runtime.allocMemory, hnext, bind, Option.bind]
            refine ⟨.normal (rt1.declareLocal x (.memoryRef k)), ?_, ?_⟩
            · rw [Stmt.eval]
              simp only [hmr, caught_done_ok, bind_done_ok]
              simp only [hdecl]
              rfl
            · have hf : (rt1.declareLocal x (.memoryRef k)).locals =
                  (S.scopes.declare x (.lit k)).map (frameOfT ρ ((x, .mref) :: S.tags)) := by
                have := envT_declare_fresh ρ S.tags S.scopes x .mref (.lit k) hnone
                simp only [Tag.val, WExpr.eval, Nat.mod_eq_of_lt hkw] at this
                simp only [Runtime.declareLocal, hrt1, Runtime.allocMemory, hrel.frames]
                exact this
              have hm := memRel_insert_other hrel.mem hmk (Tag.tup1.val (va.eval ρ))
              exact { hrel with frames := hf
                                mem := fun id ws h => by
                                  have := hm id ws h
                                  simpa [Runtime.loadMemory?, Runtime.declareLocal, hrt1,
                                    Runtime.allocMemory, hnext] using this
                                next := fun k' hk' => by
                                  simp only [Option.some.injEq] at hk'
                                  subst hk'
                                  simp [Runtime.declareLocal, hrt1, Runtime.allocMemory, hnext] }
          simp only [eraseStmt, hta, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨nw, hnw, id, hid, h⟩ := h
          split at h
          case isFalse => simp at h
          rename_i hnone
          simp only [Option.some.injEq] at h
          subst h
          have hl := hrel.expr.mrefs a id hid
          have hlt := mref?_lt hid
          have hmr : Expr.memoryRefOrValue ctx rt (.var a) = .done (.ok (some id, none, rt)) := by
            unfold Expr.memoryRefOrValue
            rw [Expr.memoryRefOrValueFuel]
            simp [Runtime.lookupMemoryRef?, hl, pure, EvmCompiler.Simulation.Interaction.pure]
          refine ⟨.normal (rt.declareLocal x (.memoryRef id)), ?_, ?_⟩
          · rw [Stmt.eval]
            simp only [hmr, caught_done_ok, bind_done_ok]
            rfl
          · have hf : (rt.declareLocal x (.memoryRef id)).locals =
                (S.scopes.declare x (.lit id)).map (frameOfT ρ ((x, .mref) :: S.tags)) := by
              have := envT_declare_fresh ρ S.tags S.scopes x .mref (.lit id) hnone
              simp only [Tag.val, WExpr.eval, Nat.mod_eq_of_lt hlt] at this
              rw [Runtime.declareLocal, hrel.frames]
              exact this
            exact { hrel with frames := hf }
        all_goals simp [eraseStmt] at h
    case memoryLocalize ty x =>
      simp only [eraseStmt] at h
      split at h
      · rename_i hs
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp hs
        have hl := hrel.expr.mrefs x id hid
        refine ⟨.normal rt, ?_, hrel⟩
        rw [Stmt.eval]
        simp only [Runtime.localizeMemoryLocal, hl]
        rfl
      · simp at h
    case storageArrayPop x =>
      simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨k, hk, rfl⟩ := h
      obtain ⟨f, hD, hkf⟩ := dynOf?_spec hrel.fields hk
      have hks : k < wordSize := hkf ▸ hD.slot
      have hsl := slot_read hrel.expr hks
      have hlt : rt.state.loadSlot k < wordSize := by rw [hsl]; exact WExpr.eval_lt _ _
      rw [Stmt.eval]
      simp only [pop_dyn hrel hk]
      by_cases h0 : rt.state.loadSlot k = 0
      · refine ⟨.reverted rt (.panic 0x31), by simp [h0]; rfl, ?_⟩
        simp only [Br.eval, WExpr.eval, BinOp.eval, ← hsl, h0, Nat.zero_mod, ↓reduceIte]
        rfl
      · refine ⟨_, by simp [h0]; rfl, ?_⟩
        simp only [Br.eval, WExpr.eval, BinOp.eval, ← hsl, h0, Nat.zero_mod, ↓reduceIte,
          Nat.mod_eq_of_lt (show (0 : Nat) < wordSize by decide), if_false]
        have hw1 := hrel.write (.bin .add (.bin .sub (S.writes.read (.lit k)) (.lit 1))
          (.lit (dynamicArrayDataSlot k))) (.lit 0)
        have hw2 := hw1.write (.lit k) (.bin .sub (S.writes.read (.lit k)) (.lit 1))
        simp only [WExpr.eval, BinOp.eval, ← hsl, Nat.mod_eq_of_lt hks, Nat.zero_mod,
          Nat.mod_mod] at hw2
        simpa [LeafRel, Nat.mod_mod, popSlot, popLen] using hw2
    case storageAlias p t =>
      simp only [eraseStmt] at h
      split at h
      · rename_i hnone
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨.normal (rt.declareLocal p (.storageRef t)), by rw [Stmt.eval]; rfl, ?_⟩
        have hf : (rt.declareLocal p (.storageRef t)).locals =
            (S.scopes.declare p (.lit 0)).map (frameOfT ρ ((p, .sref t) :: S.tags)) := by
          rw [Runtime.declareLocal, hrel.frames]
          exact envT_declare_fresh ρ S.tags S.scopes p (.sref t) (.lit 0) hnone
        exact { hrel with frames := hf }
      · split at h
        · rename_i n htag
          split at h
          · rename_i hte
            subst hte
            simp only [Option.some.injEq] at h
            subst h
            refine ⟨.normal (rt.declareLocal p (.storageRef uninitializedStorageReturnTarget)),
              by rw [Stmt.eval]; rfl, ?_⟩
            have hf : (rt.declareLocal p (.storageRef uninitializedStorageReturnTarget)).locals =
                (S.scopes.declare p (.lit 0)).map (frameOfT ρ S.tags) := by
              rw [Runtime.declareLocal, hrel.frames, ← envT_declareT ρ S.tags S.scopes p (.lit 0), htag]
              simp [Tag.val, WExpr.eval]
            exact { hrel with frames := hf }
          · simp at h
        · simp at h
    case storageAliasAssignFrom p q =>
      simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨ns, m⟩, hq, S', hS', rfl⟩ := h
      obtain ⟨-, hm, hne, -⟩ := ptr?_spec hq
      have hql := lookup_ptr hrel.frames hq
      have hbase : rt.lookupStorageBase? q = some (.slot m (ptrLayout ns)) := by
        simp [Runtime.lookupStorageBase?, hql]
      obtain ⟨ha, hS⟩ := setPtr_spec hrel.frames hm hne hS'
      refine ⟨.normal { rt with locals := S'.scopes.map (frameOfT ρ S'.tags) }, ?_, ?_⟩
      · rw [Stmt.eval]
        simp only [hbase, StorageBase.toRefValue, ha]
        rfl
      · rw [hS]
        exact { hrel with frames := rfl }
    case storageAliasAssignPath p x idx =>
      match idx, h with
      | [key], h =>
        simp only [eraseStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨k, ns⟩, hk, ⟨gs, kv⟩, he, s, hs, h⟩ := h
        split at h
        · rename_i hc
          obtain ⟨rfl, hs0⟩ := hc
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨S', hS', rfl⟩ := h
          obtain ⟨f, hf, rfl⟩ := mapSOf?_spec hrel.fields hk
          have hlit : mkHash kv (.lit f.slot) = .lit s := by
            cases hm : mkHash kv (.lit f.slot) <;> simp_all [litOf?]
          have hsv : solHash (kv.eval ρ) f.slot = s % wordSize := by
            have h1 := mkHash_eval hrel.hash kv (.lit f.slot)
            rw [hlit] at h1
            simp only [WExpr.eval, hrel.hash, Nat.mod_eq_of_lt hf.slot] at h1
            rw [h1, Nat.mod_eq_of_lt (solHash_lt _ _)]
          have hbind := bindPtr (rt := rt) hf (kv.eval_lt ρ)
          rw [hsv] at hbind
          obtain ⟨ha, hS⟩ := setPtr_spec hrel.frames (Nat.mod_lt _ (by decide)) hs0 hS'
          have hfk : Expr.orderFuel key < Expr.listEvalFuel [key] - 1 := by
            simp only [Expr.listEvalFuel]; omega
          obtain ⟨m, hm⟩ : ∃ m, Expr.listEvalFuel [key] = m + 2 :=
            ⟨Expr.listEvalFuel [key] - 2, by simp only [Expr.listEvalFuel]; omega⟩
          have hev : Expr.evalList ctx rt [key] = .done (.ok ([.word (kv.eval ρ)], rt)) := by
            rw [Expr.evalList, hm,
              evalList_one m (eval_erase ρ E.fields ctx rt S hrel.expr key [] kv (m + 1) he (by omega))]
            rfl
          refine ⟨.normal { rt with locals := S'.scopes.map (frameOfT ρ S'.tags) }, ?_, ?_⟩
          · rw [Stmt.eval]
            simp only [hev, caught_done_ok, bind_done_ok, hbind, ha]
            rfl
          · rw [hS]
            exact { hrel with frames := rfl }
        · simp at h
      | [], h => simp [eraseStmt] at h
      | _ :: _ :: _, h => simp [eraseStmt] at h
    case storageAliasFrom p q =>
      cases hr : S.ref? q with
      | none =>
        simp only [eraseStmt, hr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨ns, m⟩, hq, h⟩ := h
        obtain ⟨-, hm, hne, -⟩ := ptr?_spec hq
        have hql := lookup_ptr hrel.frames hq
        have hbase : rt.lookupStorageBase? q = some (.slot m (ptrLayout ns)) := by
          simp [Runtime.lookupStorageBase?, hql]
        have hval : (Tag.sptr ns).val ((WExpr.lit m).eval ρ) = .storageSlotRef m (ptrLayout ns) := by
          simp [Tag.val, WExpr.eval, Nat.mod_eq_of_lt hm, hne]
        have hev : Stmt.eval (n + 1) E.tbl ctx rt (.storageAliasFrom p q) =
            .done (.ok (.normal (rt.declareLocal p (.storageSlotRef m (ptrLayout ns))))) := by
          rw [Stmt.eval]
          simp only [hbase, StorageBase.toRefValue]
          rfl
        split at h
        · rename_i hnone
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨_, hev, ?_⟩
          have hf : (rt.declareLocal p (.storageSlotRef m (ptrLayout ns))).locals =
              (S.scopes.declare p (.lit m)).map (frameOfT ρ ((p, .sptr ns) :: S.tags)) := by
            rw [Runtime.declareLocal, hrel.frames, ← hval]
            exact envT_declare_fresh ρ S.tags S.scopes p (.sptr ns) (.lit m) hnone
          exact { hrel with frames := hf }
        · split at h
          · rename_i _ htag
            simp only [Option.some.injEq] at h
            subst h
            refine ⟨_, hev, ?_⟩
            have hf : (rt.declareLocal p (.storageSlotRef m (ptrLayout ns))).locals =
                (S.scopes.declare p (.lit m)).map (frameOfT ρ S.tags) := by
              rw [Runtime.declareLocal, hrel.frames, ← hval, ← htag]
              exact envT_declareT ρ S.tags S.scopes p (.lit m)
            exact { hrel with frames := hf }
          · simp at h
      | some t =>
      simp only [eraseStmt, hr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      have ht := hr
      split at h
      · rename_i hnone
        simp only [Option.some.injEq] at h
        subst h
        have hq := hrel.expr.refs q t ht
        have hbase : rt.lookupStorageBase? q = some (.field t) := by
          simp [Runtime.lookupStorageBase?, hq]
        refine ⟨.normal (rt.declareLocal p (.storageRef t)), ?_, ?_⟩
        · rw [Stmt.eval]
          simp only [hbase, StorageBase.toRefValue]
          rfl
        · have hf : (rt.declareLocal p (.storageRef t)).locals =
              (S.scopes.declare p (.lit 0)).map (frameOfT ρ ((p, .sref t) :: S.tags)) := by
            rw [Runtime.declareLocal, hrel.frames]
            exact envT_declare_fresh ρ S.tags S.scopes p (.sref t) (.lit 0) hnone
          exact { hrel with frames := hf }
      · simp at h
    case storageAliasAssign p t =>
      simp only [eraseStmt] at h
      split at h
      · rename_i hc
        obtain ⟨hsome, hocc⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp hsome
        have hp := hrel.expr.refs p t0 ht0
        have hassign : LocalEnv.assign? rt.locals p (.storageRef t) =
            some (S.scopes.map (frameOfT ρ ((p, .sref t) :: S.tags))) := by
          rw [hrel.frames]
          exact envT_assign_retag ρ S.tags p t S.scopes hocc
        refine ⟨.normal { rt with locals := S.scopes.map (frameOfT ρ ((p, .sref t) :: S.tags)) },
          ?_, { hrel with frames := rfl }⟩
        rw [Stmt.eval]
        simp only [Runtime.assignStorageRefValue?, hp, hassign]
        rfl
      · simp at h
    case yul refs body =>
      simp only [eraseStmt, Option.map_eq_some_iff] at h
      obtain ⟨S', hS', rfl⟩ := h
      exact eval_yul ρ E ctx n refs body S S' hS' rt hrel
    case revert name es =>
      simp only [eraseStmt] at h
      exact eval_revert ρ E ctx rt S n hrel h
    all_goals simp [eraseStmt] at h


end SolidCore.Refinement.Generic
