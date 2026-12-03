import SolidCore.Refinement.Trace.ReplayFold
import SolidCore.Refinement.Generic.TraceStage

/-!
# SolidCore's answers under a run's strategy

Under the run's strategy `σ_r P` (`Trace.runStrategy`), SolidCore's history follows the run's
(`Trace.replay_complete`), so each answer SolidCore adopts is what it sees of the run's outcome
(`TOut.seen`). This file reads that back as the trace stage's answers (`ansAt rs`):

* `toutAns`: the trace answer of an outcome; `toTAns_ofResponse`: SolidCore's answers are those of
  what it sees of them;
* `callOuts_histOf`: the outcomes of a transcript's calls are its call answers, read back;
* `seen_agree`: what SolidCore sees of a call's outcome agrees with the outcome (flag, data and, on
  success, storage), when the outcome's data are bytes and it creates nothing.
-/

namespace SolidCore.Refinement.Generic
open SolidCore.Solidity SolidCore.Solidity.Source EvmCompiler.Simulation SolidCore.Refinement
open SolidCore.Refinement.Trace

/-- Two answers agree as the oracle hypothesis sees them: the flag, the data, and on success the
storage after the call. -/
def ansAgreeT (a b : TAns) : Prop := a.ok = b.ok ∧ a.data = b.data ∧ (a.ok = true → a.store = b.store)

/-- The trace answer of an outcome: a child's success, data and the storage it leaves; a failure
with no data when no child ran. -/
def toutAns : TOut → TAns
  | .child ok data post _ => ⟨ok, data, fun k => storageIn post (k % wordSize) % wordSize⟩
  | .noChild _ => ⟨false, [], fun _ => 0⟩

theorem toTAns_ofResponse (resp : CallResponse) : toTAns resp = toutAns (TOut.ofResponse resp) := rfl

/-- The outcomes of a history's calls. -/
def callOuts (H : Hist) : List TOut :=
  H.filterMap fun e => if e.1.kind.isCreate then none else some e.2.2

/-- **The outcomes of a transcript's calls are its call answers, read back.** -/
theorem callOuts_histOf : ∀ h : List Interaction.Exchange,
    callOuts (histOf h) = (callAnswers h).map TOut.ofResponse
  | [] => rfl
  | ⟨.resource _, _⟩ :: rest => callOuts_histOf rest
  | ⟨.external _ (.call r), a⟩ :: rest => by
    simp only [histOf, callAnswers, callOuts, List.filterMap_cons, TReq.ofCall_not_create,
      Bool.false_eq_true, ↓reduceIte, List.map_cons]
    exact congrArg _ (callOuts_histOf rest)
  | ⟨.external _ (.create r), a⟩ :: rest => by
    simp only [histOf, callAnswers, callOuts, List.filterMap_cons, TReq.ofCreate_create, ↓reduceIte]
    exact callOuts_histOf rest

/-- **The trace stage's answers of a transcript are its call outcomes'.** -/
theorem ansAt_histOf (h : List Interaction.Exchange) (k : Nat) :
    ansAt (callAnswers h) k = ((callOuts (histOf h))[k]?.map toutAns).getD ⟨false, [], fun _ => 0⟩ := by
  rw [callOuts_histOf]
  unfold ansAt
  rw [List.getElem?_map]
  cases (callAnswers h)[k]? <;> rfl

theorem bytes_roundtrip {data : List Nat} (hb : ∀ b ∈ data, b < 256) :
    byteArrayToBytes (bytesToByteArray data) = data := by
  simp only [byteArrayToBytes, SolidCore.Refinement.CallNode.toList_eq_data, bytesToByteArray, List.map_map]
  conv => rhs; rw [← List.map_id data]
  apply List.map_congr_left
  intro b hbm
  simp [Nat.mod_eq_of_lt (hb b hbm)]

/-- **What SolidCore sees of a call's outcome agrees with the outcome**, when the outcome creates
nothing and its data are bytes. -/
theorem seen_agree {r : TReq} (hr : r.kind.isCreate = false) (src : World') {o : TOut}
    (hb : ∀ ok data post created, o = .child ok data post created → created = none ∧ ∀ b ∈ data, b < 256) :
    ansAgreeT (toutAns (TOut.seen r src o)) (toutAns o) := by
  unfold TOut.seen
  rw [hr]
  cases o with
  | child ok data post created =>
    obtain ⟨-, hbytes⟩ := hb ok data post created rfl
    refine ⟨rfl, ?_, fun _ => rfl⟩
    show byteArrayToBytes (bytesToByteArray data) = data
    exact bytes_roundtrip hbytes
  | noChild why =>
    simp only [Bool.false_eq_true, ↓reduceIte, TOut.ofResponse, TOut.toResponse, toutAns]
    exact ⟨rfl, by simp [byteArrayToBytes, SolidCore.Refinement.CallNode.toList_eq_data], fun h => by simp at h⟩

/-- info: 'SolidCore.Refinement.Generic.seen_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seen_agree

/-- info: 'SolidCore.Refinement.Generic.ansAt_histOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ansAt_histOf

theorem ansAgreeT.refl (a : TAns) : ansAgreeT a a := ⟨rfl, rfl, fun _ => rfl⟩

theorem ansAgreeT.trans {a b c : TAns} (h1 : ansAgreeT a b) (h2 : ansAgreeT b c) : ansAgreeT a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun h => (h1.2.2 h).trans (h2.2.2 (h1.1 ▸ h))⟩

theorem ansAgreeT.symm {a b : TAns} (h : ansAgreeT a b) : ansAgreeT b a :=
  ⟨h.1.symm, h.2.1.symm, fun hb => (h.2.2 (h.1 ▸ hb)).symm⟩

/-- The trace answer of the k-th call outcome of a history, a failure past them. -/
def histAns (H : Hist) (k : Nat) : TAns := ((callOuts H)[k]?.map toutAns).getD ⟨false, [], fun _ => 0⟩

/-- The outcomes of a run's calls create nothing and carry bytes. -/
def OutsOk (P : Hist) : Prop :=
  ∀ e ∈ P, e.1.kind.isCreate = false → ∀ ok data post c, e.2.2 = .child ok data post c →
    c = none ∧ ∀ b ∈ data, b < 256

/-- **A history that follows a run's answers its calls as the run did**, index by index. -/
theorem follows_histAns : ∀ {H P : Hist}, Follows H P → OutsOk P → ∀ k, ansAgreeT (histAns H k) (histAns P k)
  | [], [], _, _, k => ansAgreeT.refl _
  | (r, s, o) :: H, (r', s', o') :: P, hf, hok, k => by
    obtain ⟨rfl, -, ho, hf'⟩ := hf
    have hok' : OutsOk P := fun e he => hok e (List.mem_cons_of_mem _ he)
    have ih := follows_histAns hf' hok'
    unfold OutAgree at ho
    subst ho
    cases hk : r.kind.isCreate with
    | true =>
      have e1 : callOuts ((r, s, TOut.seen r s o') :: H) = callOuts H := by simp [callOuts, hk]
      have e2 : callOuts ((r, s', o') :: P) = callOuts P := by simp [callOuts, hk]
      unfold histAns; rw [e1, e2]; exact ih k
    | false =>
      have e1 : callOuts ((r, s, TOut.seen r s o') :: H) = TOut.seen r s o' :: callOuts H := by
        simp [callOuts, hk]
      have e2 : callOuts ((r, s', o') :: P) = o' :: callOuts P := by simp [callOuts, hk]
      cases k with
      | zero =>
        unfold histAns; rw [e1, e2]
        exact seen_agree hk s fun ok data post c he => hok _ List.mem_cons_self hk ok data post c he
      | succ k => unfold histAns; rw [e1, e2]; exact ih k
  | [], _ :: _, hf, _, _ => hf.elim
  | _ :: _, [], hf, _, _ => hf.elim

/-- **SolidCore's answers under a run's strategy are the run's**: when the source's transcript `h` has
a history that follows the run's whole history `P` (`Trace.replay_complete`), its `k`-th call answer agrees
with the run's `k`-th call outcome. -/
theorem ansAt_follows {h : List Interaction.Exchange} {P : Hist} (hf : Follows (histOf h) P) (hok : OutsOk P)
    (k : Nat) : ansAgreeT (ansAt (callAnswers h) k) (histAns P k) := by
  rw [ansAt_histOf]
  exact follows_histAns hf hok k

/-- info: 'SolidCore.Refinement.Generic.ansAt_follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ansAt_follows

end SolidCore.Refinement.Generic
