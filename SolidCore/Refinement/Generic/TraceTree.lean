import SolidCore.Refinement.Generic.CallTree

/-!
# The trace node of the generic source stage (slice 1)

`CTree` (Generic/CallTree.lean) allows one external call per path, and its continuation reads the
storage from before the call. `TTree` is the call-trace form (docs/CALL_TRACE_DESIGN.md §5):

* any number of calls on a path, each `call r ws n k` continuing with a `TTree` `k`, so a second
  call may follow the first (`depth` counts them; slice 1 admits `depth ≤ 2`);
* the callee (`TCallee`) answers from the history of earlier calls, the request and the caller's
  storage when it is sent (`Writes.store ρ ws`, the sent state), with a success flag, return data and
  **the caller's storage after the call** (the resumed state, which a reentrant callee may have
  changed);
* the continuation reads the resumed state: `Val.resumed` replaces the storage by the answer's and
  appends the answer's words to the arguments, as `Val.withAns` does;
* a failure anywhere after a call rolls the whole frame back (`rollback`: the storage from before
  the frame, no logs), and a failed call bubbles its return data (`bubbleRes`), as Solidity does
  without `try`.

`TTree.reqs`: the requests a call sends, in order, each with its sent storage.
`TTree.valueZero`: every call is a `CALL` with the literal value 0 (slice 1);
`TTree.agreeP_sound`: two trees that agree give the same result and send the same requests from
the same sent storage, for every callee and history.
-/

namespace SolidCore.Refinement.Generic

/-! ## Answers and the resumed valuation -/

/-- A callee's answer: its success, return data and the caller's storage after it. -/
structure TAns where
  ok : Bool
  data : List Nat
  store : Nat → Nat

def TAns.c (a : TAns) : CAns := ⟨a.ok, a.data⟩

/-- What the callee answers, given the earlier requests and answers, the request and the caller's
storage when it is sent. -/
abbrev TCallee := List (CReqV × TAns) → CReqV → (Nat → Nat) → TAns

/-- The valuation of a call's continuation: the call's `n` argument words, then the answer's
words; **the storage the answer leaves**; the same hash and caller. -/
def Val.resumed (ρ : Val) (n : Nat) (a : TAns) : Val :=
  { ρ with args := (List.range n).map (fun i => ρ.args.getD i 0) ++ ansWords a.c, store := a.store }

@[simp] theorem resumed_store (ρ : Val) (n : Nat) (a : TAns) : (ρ.resumed n a).store = a.store := rfl
@[simp] theorem resumed_hash (ρ : Val) (n : Nat) (a : TAns) : (ρ.resumed n a).hash = ρ.hash := rfl
@[simp] theorem resumed_caller (ρ : Val) (n : Nat) (a : TAns) : (ρ.resumed n a).caller = ρ.caller := rfl

theorem resumed_arg (ρ : Val) (n : Nat) (a : TAns) {i : Nat} (hi : i < n) :
    (ρ.resumed n a).args.getD i 0 = ρ.args.getD i 0 :=
  getD_append_range ρ n _ i hi

/-! ## Trace trees -/

inductive TTree where
  /-- A path with no further external call. -/
  | tree (t : Tree)
  | ite (c : WExpr) (a b : TTree)
  /-- The external call `r`, sent with the storage after the writes `ws`; on success the trace
  tree `k` over the resumed valuation with `n` argument words. -/
  | call (r : CReq) (ws : Writes) (n : Nat) (k : TTree)
  deriving DecidableEq, Repr

/-- A failure after a call rolls the frame back: the storage `ρ` started from, no logs. -/
def rollback (ρ : Val) (R : Res) : Res :=
  if R.success then R else { R with logs := [], store := ρ.store }

/-- The result of a call when the callee answers as `A`, from the history `h`. -/
def TTree.eval (A : TCallee) : List (CReqV × TAns) → Val → TTree → Res
  | _, ρ, .tree t => t.eval ρ
  | h, ρ, .ite c a b => if c.eval ρ = 0 then b.eval A h ρ else a.eval A h ρ
  | h, ρ, .call r ws n k =>
    if (A h (r.eval ρ) (Writes.store ρ ws)).ok then
      rollback ρ (k.eval A (h ++ [(r.eval ρ, A h (r.eval ρ) (Writes.store ρ ws))])
        (ρ.resumed n (A h (r.eval ρ) (Writes.store ρ ws))))
    else bubbleRes ρ (A h (r.eval ρ) (Writes.store ρ ws)).c

/-- The requests the call sends, in order, each with the storage it is sent from. -/
def TTree.reqs (A : TCallee) : List (CReqV × TAns) → Val → TTree → List (CReqV × (Nat → Nat))
  | _, _, .tree _ => []
  | h, ρ, .ite c a b => if c.eval ρ = 0 then b.reqs A h ρ else a.reqs A h ρ
  | h, ρ, .call r ws n k =>
    (r.eval ρ, Writes.store ρ ws) ::
      (if (A h (r.eval ρ) (Writes.store ρ ws)).ok then
        k.reqs A (h ++ [(r.eval ρ, A h (r.eval ρ) (Writes.store ρ ws))])
          (ρ.resumed n (A h (r.eval ρ) (Writes.store ρ ws)))
      else [])

/-! ## Slice 1's limits -/

/-- The most calls on a path. -/
def TTree.depth : TTree → Nat
  | .tree _ => 0
  | .ite _ a b => max a.depth b.depth
  | .call _ _ _ k => k.depth + 1

theorem TTree.reqs_length_le (A : TCallee) : ∀ (T : TTree) (h : List (CReqV × TAns)) (ρ : Val),
    (T.reqs A h ρ).length ≤ T.depth
  | .tree _, _, _ => Nat.zero_le _
  | .ite c a b, h, ρ => by
    simp only [TTree.reqs, TTree.depth]
    split
    · exact Nat.le_trans (TTree.reqs_length_le A b h ρ) (Nat.le_max_right _ _)
    · exact Nat.le_trans (TTree.reqs_length_le A a h ρ) (Nat.le_max_left _ _)
  | .call r ws n k, h, ρ => by
    simp only [TTree.reqs, TTree.depth, List.length_cons]
    split
    · have := TTree.reqs_length_le A k (h ++ [(r.eval ρ, A h (r.eval ρ) (Writes.store ρ ws))])
        (ρ.resumed n (A h (r.eval ρ) (Writes.store ρ ws)))
      omega
    · simp

/-- Every call is a `CALL` (not static) with the literal value 0. -/
def TTree.valueZero : TTree → Bool
  | .tree _ => true
  | .ite _ a b => a.valueZero && b.valueZero
  | .call r _ _ k => (r.static == false) && (r.value == .lit 0) && k.valueZero

/-- **Every request of a zero-value tree is a `CALL` sending no value.** -/
theorem TTree.valueZero_reqs (A : TCallee) : ∀ (T : TTree), T.valueZero = true →
    ∀ (h : List (CReqV × TAns)) (ρ : Val) e, e ∈ T.reqs A h ρ → e.1.value = 0 ∧ e.1.static = false
  | .tree _, _, _, _, _, he => by simp [TTree.reqs] at he
  | .ite c a b, hv, h, ρ, e, he => by
    simp only [TTree.valueZero, Bool.and_eq_true] at hv
    simp only [TTree.reqs] at he
    split at he
    · exact TTree.valueZero_reqs A b hv.2 h ρ e he
    · exact TTree.valueZero_reqs A a hv.1 h ρ e he
  | .call r ws n k, hv, h, ρ, e, he => by
    simp only [TTree.valueZero, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hs, hz⟩, hk⟩ := hv
    simp only [TTree.reqs, List.mem_cons] at he
    rcases he with rfl | he
    · simp [CReq.eval, hs, hz, WExpr.eval]
    · split at he
      · exact TTree.valueZero_reqs A k hk _ _ e he
      · simp at he

/-! ## Comparing trace trees -/

/-- Whether two trace trees agree: the same structure, with branch words, requests, writes at each
call and plain trees that `Tree.agree` relates. -/
def TTree.agreeP : TTree → TTree → Bool
  | .tree a, .tree b => Tree.agree a b
  | .ite c a b, .ite c' a' b' =>
    Tree.agree (condTree c) (condTree c') && TTree.agreeP a a' && TTree.agreeP b b'
  | .call r ws n k, .call r' ws' n' k' =>
    (r.static == r'.static) && (n == n') && Tree.agree (reqTree r) (reqTree r') &&
      Tree.agree (wsTree ws) (wsTree ws') && TTree.agreeP k k'
  | _, _ => false

/-- **Agreeing trace trees give every call the same result and send the same requests from the
same storage**, for every callee and history. -/
theorem TTree.agreeP_sound (A : TCallee) : ∀ {T1 T2 : TTree}, TTree.agreeP T1 T2 = true →
    ∀ (h : List (CReqV × TAns)) (ρ : Val), T1.eval A h ρ = T2.eval A h ρ ∧ T1.reqs A h ρ = T2.reqs A h ρ
  | .tree a, .tree b, hag, _, ρ => by
    simp only [TTree.agreeP] at hag
    exact ⟨Tree.eval_of_agree hag ρ, rfl⟩
  | .ite c a b, .ite c' a' b', hag, h, ρ => by
    simp only [TTree.agreeP, Bool.and_eq_true] at hag
    obtain ⟨⟨hc, ha⟩, hb⟩ := hag
    have hz := condTree_zero hc ρ
    by_cases h0 : c.eval ρ = 0
    · have h0' : c'.eval ρ = 0 := hz.mp h0
      simp only [TTree.eval, TTree.reqs, h0, h0', ↓reduceIte]
      exact TTree.agreeP_sound A hb h ρ
    · have h0' : ¬ c'.eval ρ = 0 := fun e => h0 (hz.mpr e)
      simp only [TTree.eval, TTree.reqs, h0, h0', ↓reduceIte]
      exact TTree.agreeP_sound A ha h ρ
  | .call r ws n k, .call r' ws' n' k', hag, h, ρ => by
    simp only [TTree.agreeP, Bool.and_eq_true, beq_iff_eq] at hag
    obtain ⟨⟨⟨⟨hs, hn⟩, hr⟩, hw⟩, hk⟩ := hag
    subst hn
    have er := reqTree_eval hs hr ρ
    have ew := wsTree_eval hw ρ
    simp only [TTree.eval, TTree.reqs, er, ew]
    refine ⟨?_, ?_⟩
    · split
      · rw [(TTree.agreeP_sound A hk _ _).1]
      · rfl
    · congr 1
      split
      · exact (TTree.agreeP_sound A hk _ _).2
      · rfl
  | .tree _, .ite _ _ _, hag, _, _ => by simp [TTree.agreeP] at hag
  | .tree _, .call _ _ _ _, hag, _, _ => by simp [TTree.agreeP] at hag
  | .ite _ _ _, .tree _, hag, _, _ => by simp [TTree.agreeP] at hag
  | .ite _ _ _, .call _ _ _ _, hag, _, _ => by simp [TTree.agreeP] at hag
  | .call _ _ _ _, .tree _, hag, _, _ => by simp [TTree.agreeP] at hag
  | .call _ _ _ _, .ite _ _ _, hag, _, _ => by simp [TTree.agreeP] at hag

/-- A tree with no call evaluates as its plain tree, sending nothing. -/
theorem TTree.eval_tree (A : TCallee) (h : List (CReqV × TAns)) (ρ : Val) (t : Tree) :
    (TTree.tree t).eval A h ρ = t.eval ρ ∧ (TTree.tree t).reqs A h ρ = [] := ⟨rfl, rfl⟩

/-- info: 'SolidCore.Refinement.Generic.TTree.agreeP_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TTree.agreeP_sound

/-- info: 'SolidCore.Refinement.Generic.TTree.valueZero_reqs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TTree.valueZero_reqs

end SolidCore.Refinement.Generic
