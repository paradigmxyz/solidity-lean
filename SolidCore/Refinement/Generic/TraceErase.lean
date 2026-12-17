import SolidCore.Refinement.Generic.CallSource
import SolidCore.Refinement.Generic.TraceTree

/-!
# SolidCore's functions with zero-value calls, erased to trace trees (slice 1)

`eraseFnT` erases a SolidCore function to a `TTree` (Generic/TraceTree.lean). It generalises
`eraseFnC` (Generic/CallSource.lean) in three ways, and only these:

* the call is a `CALL` of a non-view interface function (`callStmtT?`), sending the literal value
  0, with no gas option and no `try` clause, whose input is a selector and `uint256` word
  arguments (the request's input: the selector's 4 bytes, then each argument's 32 big-endian bytes,
  `OByte.byteOf` of its word, as `abi.encodeWithSelector` lays them out) and which returns one
  `uint256`;
* the call may follow storage writes (the sent state: the request is sent with `Writes.store ρ ws`),
  but no logs, and the call may be anywhere in a statement list at the top of nested blocks, not
  only first;
* the code after the call is erased like the code before it, so a second call may follow; it is
  erased from a fresh symbolic state (no writes, no logs) over the **resumed valuation**
  (`Val.resumed`), which reads the storage the call's answer leaves.

Soundness of the fresh state rests on two checks at each call (`SymState.callSafe`):

* every local in scope reads no storage (`WExpr.storageFree`): a local computed from the storage
  before the call would read the answer's storage after it; such a function is refused;
* no logs before the call and no memory objects (slice 1);
* the caller word and the environment's facts read no storage and only kept arguments
  (`factsSafe`);
* the call is fresh (`frAfter`): since the function's entry or the end of the previous call
  statement, only statements that leave SolidCore's sent world in step with the symbolic state:
  local declarations (`localStmt`), word local declarations with an initializer and word
  assignments to locals (`keepStmt`, such as the type checker's `amount = uintCleanup256(amount)`),
  which change no state, and assignments to storage
  fields (`keepStmt`), after which SolidCore rebuilds the sent world from its state (its storage
  the symbolic writes, sent as the call node's `ws`);
* each argument word reads no storage and only kept arguments, like the locals (`argsSafe`).

The call node keeps the argument words the locals still name (`argBound`, at least the function's
parameters, which every fact of `argFacts` is about), then the answer's size word and first word,
which the returned local and the decoder's check read.

What is not erased (refused): calls inside `if`/loops/modifiers/internal calls, calls with
non-`uint256` or guarded arguments, value, gas, `try`, a dynamic return, a call after any other
statement since the last fresh position (compound storage assignments, logs, `if`), and more than
two calls on a path (`eraseFnT1`).

The run theorem (SolidCore folds a call of such a function under a strategy as `TTree.eval` with
the strategy's callee) is the next file; it follows `CallSourceRun.source_runC`, call by call.
-/

namespace SolidCore.Refinement.Generic
open SolidCore.Solidity.Source SolidCore.Refinement

/-! ## The checks at a call -/

/-- A word that reads no storage. -/
def WExpr.storageFree : WExpr → Bool
  | .lit _ | .arg _ | .caller => true
  | .init _ | .sinit _ => false
  | .un _ a => a.storageFree
  | .bin _ a b => a.storageFree && b.storageFree
  | .sel c a b => c.storageFree && a.storageFree && b.storageFree
  | .hash a b => a.storageFree && b.storageFree

/-- One more than the largest argument index a word reads (0 when it reads none). -/
def WExpr.argBound : WExpr → Nat
  | .arg i => i + 1
  | .lit _ | .caller | .init _ => 0
  | .sinit k => k.argBound
  | .un _ a => a.argBound
  | .bin _ a b => max a.argBound b.argBound
  | .sel c a b => max c.argBound (max a.argBound b.argBound)
  | .hash a b => max a.argBound b.argBound

def Scopes.argBound (sc : Scopes) : Nat :=
  (sc.map fun L => (L.map fun p => p.2.argBound).foldr max 0).foldr max 0

/-- What a call needs of the symbolic state before it: no logs, no memory objects, a caller word
and locals that read no storage. -/
def SymState.callSafe (S : SymState) : Bool :=
  S.logs.isEmpty && S.mem.isEmpty && S.caller.storageFree &&
    S.scopes.all (fun L => L.all fun p => p.2.storageFree)

/-- Facts that survive a call keeping `m` arguments: each reads no storage and only those arguments. -/
def factsSafe (K : Facts) (m : Nat) : Bool :=
  K.all fun p => p.1.storageFree && decide (p.1.argBound ≤ m)

/-! ## Branches with calls -/

/-- A statement's outcome with calls: branch trees, branches on words, and call nodes whose
continuation is read over the resumed valuation. -/
inductive TBr where
  | br (b : Br)
  | ite (c : WExpr) (a b : TBr)
  | call (r : CReq) (ws : Writes) (n : Nat) (k : TBr)
  deriving DecidableEq, Repr

def TBr.mapS (g : SymState → SymState) : TBr → TBr
  | .br b => .br (b.mapS g)
  | .ite c a b => .ite c (a.mapS g) (b.mapS g)
  | .call r ws n k => .call r ws n (k.mapS g)

/-- Run `f` on the state of every normal end of a branch tree. -/
def brBindT : Br → (SymState → Option TBr) → Option TBr
  | .leaf (.normal S), f => f S
  | .leaf l, _ => some (.br (.leaf l))
  | .ite c t e, f => do
    let t' ← brBindT t f
    let e' ← brBindT e f
    some (.ite c t' e')

/-- Run `f` on the state of every normal end, after the calls on its path. -/
def TBr.bind : TBr → (SymState → Option TBr) → Option TBr
  | .br b, f => brBindT b f
  | .ite c a b, f => do
    let a' ← a.bind f
    let b' ← b.bind f
    some (.ite c a' b')
  | .call r ws n k, f => do
    let k' ← k.bind f
    some (.call r ws n k')

/-- The trace tree of a branch tree with calls, its ends as `brTree` reads them. -/
def TBr.toTree (fn : FunctionDef) (K : Facts) : TBr → Option TTree
  | .br b => (brTree fn K b).map .tree
  | .ite c a b => do
    let a' ← a.toTree fn K
    let b' ← b.toTree fn K
    some (.ite c a' b')
  | .call r ws n k => (k.toTree fn K).map (.call r ws n)

/-! ## The erasure -/

/-- Argument types that are all `uint256`. -/
def uintTys : List Ty → Bool
  | [] => true
  | .uint256 :: ts => uintTys ts
  | _ => false

theorem uintTys_spec : ∀ {tys : List Ty}, uintTys tys = true → tys = List.replicate tys.length .uint256
  | [], _ => rfl
  | t :: ts, h => by
    cases t <;> simp only [uintTys, Bool.false_eq_true] at h
    rw [List.length_cons, List.replicate_succ, ← uintTys_spec h]

/-- The external call of slice 1: a `CALL` of a target word, with the literal value 0, no gas
option, no code check, a selector and `uint256` arguments, one `uint256` result and no `catch`. -/
def callStmtT? : Stmt → Option (Expr × Nat × List Expr × String × Stmt)
  | .tryExternalCall .call tgt (.encode .withSelector (some (.word sel)) [] tys args) (.word 0) none false
      false [⟨x, .uint256, false⟩] [.uint 256] succ [] =>
    if uintTys tys && tys.length == args.length then some (tgt, sel, args, x, succ) else none
  | _ => none

/-- The target word a request names: the call's target without an address mask (`and t (2^160-1)`),
since a `CALL` reads only the low 160 bits of its target, as solar's module sends it. -/
def stripAddr : WExpr → WExpr
  | .bin .and e (.lit m) => if m = 2 ^ 160 - 1 then e else .bin .and e (.lit m)
  | e => e

/-- The argument words of a call: each reads no storage and only the `m` kept arguments. -/
def argsSafe (vs : List WExpr) (m : Nat) : Bool :=
  vs.all fun v => v.storageFree && decide (v.argBound ≤ m)

/-- A right side the erasure reads only as a word (`eraseStmt`'s word assignment): not a hash
(`bytes32`), an `int` cleanup or a bare local (either may assign a typed local). -/
def wordRhs : Expr → Bool
  | .keccak256 _ => false
  | .castOp .intCleanup _ _ => false
  | .var _ => false
  | _ => true

/-- A statement after which the next call is as fresh as before it: a declaration of a word local
with an initializer (`uint256 p = …`) or an assignment of a word to a local (no state changes), or
an assignment to a storage field (SolidCore then sends the world it rebuilds from its state, whose
storage the symbolic writes describe). -/
def keepStmt : Stmt → Bool
  | .varDecl ty _ (some _) => wordTy ty
  | .assign (.var _) e => wordRhs e
  | .assign (.storage _) _ => true
  | _ => false

/-- A success body that changes no state: local declarations only. -/
def succLocal : Stmt → Bool
  | .block ss => ss.all localStmt
  | s => localStmt s

/-- Where a statement is: whether it is fresh, and how many argument words a call there keeps (the
parameters, then the size word and first word of each earlier answer on the path). -/
structure TPos where
  fr : Bool
  na : Nat
  deriving DecidableEq, Repr

def frNode (rec : TPos → Stmt → TPos) (p : TPos) (s : Stmt) : TPos :=
  if localStmt s || keepStmt s then p
  else match callStmtT? s with
    | some (_, _, _, _, succ) => rec ⟨true, p.na + 2⟩ succ
    | none => ⟨false, p.na⟩

/-- Whether the next statement may make a call: `fr` holds when every statement since the function's
entry or the end of the last call statement was a local declaration (`localStmt`) or a word
assignment to a local (`keepStmt`), which change no state, so the call is sent with the world
SolidCore last adopted (or built at entry), or an assignment to a storage field (`keepStmt`), after
which SolidCore rebuilds the world it sends from its state. After a call statement the next
statement is as fresh as the end of its success body, which starts fresh (the adopted world); any
other statement leaves it not fresh. The kept-argument count grows by two at each call (the
restriction on what a call keeps is the check `Scopes.argBound ≤ m` at the call itself, on the
locals as they are there, assigned or not). Syntactic, with fuel. -/
def frAfter : Nat → TPos → Stmt → TPos
  | 0, p, _ => ⟨false, p.na⟩
  | f + 1, p, .block ss => ss.foldl (frAfter f) p
  | f + 1, p, s => frNode (frAfter f) p s

theorem frAfter_node {f : Nat} {p : TPos} {s : Stmt} (hs : ∀ ss, s ≠ .block ss) :
    frAfter (f + 1) p s = frNode (frAfter f) p s := by
  cases s <;> first | rfl | exact absurd rfl (hs _)

/-- A statement list with calls, statement by statement, the freshness flag threaded by `fa`. -/
def eraseSeqT (fT : TPos → Stmt → SymState → Option TBr) (fa : TPos → Stmt → TPos) :
    TPos → List Stmt → SymState → Option TBr
  | _, [], S => some (.br (.leaf (.normal S)))
  | fr, s :: rest, S => do
    let b ← fT fr s S
    b.bind (eraseSeqT fT fa (fa fr s) rest)

/-- A statement that is not a block, with `rec` erasing a call's success body: the call node of a
call statement of slice 1 where the statement is fresh, else the call-free erasure. -/
def eraseNodeT (E : EraseEnv) (f : Nat) (rec : TPos → Stmt → SymState → Option TBr) (p : TPos)
    (s : Stmt) (S : SymState) : Option TBr :=
  match callStmtT? s with
  | some (tgt, sel, args, x, succ) =>
    -- the argument words kept: the parameters and the earlier answers' size and first words
    let m := p.na
    if S.callSafe ∧ sel < 2 ^ 32 ∧ S.tags.get x = .word ∧ S.caller.argBound ≤ m ∧ factsSafe E.facts m ∧
        p.fr = true ∧ Scopes.argBound S.scopes ≤ m then
      match eraseExpr E.fields S tgt, eraseExprs E.fields S args with
      | some ([], t), some ([], vs) =>
        if argsSafe vs m then
          let S' : SymState :=
            { S with scopes := [(x, .arg (m + 1))] :: S.scopes, writes := [], logs := [] }
          match rec ⟨true, m + 2⟩ succ S' with
          | some k =>
            some (.call ⟨false, stripAddr t, .lit 0, selBytes sel ++ vs.flatMap wordOBytes⟩ S.writes m
              (.ite (.bin .lt (.arg m) (.lit 32)) (.br (.leaf (.reverted .empty))) (k.mapS SymState.pop)))
          | none => none
        else none
      | _, _ => none
    else none
  | none => (eraseStmt E (f + 1) s S).map .br

/-- A statement with calls at the top of nested blocks, with fuel; a call is erased only where the
statement is fresh (`TPos.fr`, see `frAfter`), keeping `TPos.na` argument words. -/
def eraseStmtT (E : EraseEnv) : Nat → TPos → Stmt → SymState → Option TBr
  | 0, _, _, _ => none
  | f + 1, p, .block ss, S => do
    let b ← eraseSeqT (eraseStmtT E f) (frAfter f) p ss S.push
    some (b.mapS SymState.pop)
  | f + 1, p, s, S => eraseNodeT E f (eraseStmtT E f) p s S

theorem eraseStmtT_node {E : EraseEnv} {f : Nat} {p : TPos} {s : Stmt} {S : SymState}
    (hs : ∀ ss, s ≠ .block ss) : eraseStmtT E (f + 1) p s S = eraseNodeT E f (eraseStmtT E f) p s S := by
  cases s <;> first | rfl | exact absurd rfl (hs _)

/-- The argument checks of a trace tree, as `paramGuardsC`. -/
def paramGuardsT : List Nat → Nat → TTree → TTree
  | [], _, t => t
  | m :: ms, i, t =>
    if m < wordSize - 1 then
      .ite (.bin .gt (.arg i) (.lit m)) (.tree (.halt false [] [] [])) (paramGuardsT ms (i + 1) t)
    else if 0 < m - wordSize ∧ m - wordSize < 256 then
      .ite (sextGuard (m - wordSize) (.arg i)) (.tree (.halt false [] [] []))
        (paramGuardsT ms (i + 1) t)
    else if 0 < m - 2 * wordSize ∧ m - 2 * wordSize < 32 then
      .ite (bnGuard (m - 2 * wordSize) (.arg i)) (.tree (.halt false [] [] []))
        (paramGuardsT ms (i + 1) t)
    else paramGuardsT ms (i + 1) t

/-- **The trace tree of an external call of `fn`**: its argument checks, then its body with calls. -/
def eraseFnT (E : EraseEnv) (fuel : Nat) (fn : FunctionDef) : Option TTree :=
  match widthsOf fn.params fn.paramAbiCleanups with
  | none => none
  | some ws =>
    if fn.returns.all wordBinding then do
      let b ← eraseStmtT { E with facts := argFacts ws 0 } fuel ⟨true, fn.params.length⟩ fn.body (initState fn)
      let t ← b.toTree fn (argFacts ws 0)
      some (paramGuardsT ws 0 t)
    else none

/-- Slice 1: the trace tree, with at most two calls on a path and every call a zero-value `CALL`. -/
def eraseFnT1 (E : EraseEnv) (fuel : Nat) (fn : FunctionDef) : Option TTree :=
  match eraseFnT E fuel fn with
  | some t => if t.depth ≤ 2 ∧ t.valueZero = true then some t else none
  | none => none

theorem eraseFnT1_limits {E : EraseEnv} {fuel : Nat} {fn : FunctionDef} {t : TTree}
    (h : eraseFnT1 E fuel fn = some t) : t.depth ≤ 2 ∧ t.valueZero = true := by
  unfold eraseFnT1 at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

end SolidCore.Refinement.Generic
