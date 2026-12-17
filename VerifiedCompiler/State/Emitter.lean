import VerifiedCompiler.State.Execution

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Emit

/-! Simultaneous assignment. The destination vector has no duplicates.
    The first real store encounters write protection even if the assigned
    value equals the old value. A later rollback may not erase this test. -/

def mask (dirty : Bool) (t : Tree) := if dirty then Tree.ask frozen fault t else t
def guarded (d : Bool) (z : Chart) := {z with tree:=mask d z.tree}

theorem collapse (dirty : Bool) (t : Tree) (a : Input) :
   (mask true (mask dirty t)).eval a = (mask true t).eval a := by
   cases dirty <;> simp only [mask,Bool.false_eq_true,ite_true,ite_false,Tree.eval]
   split <;> rfl

def send (u : Loc) : Piece := (push u.2).join (inst (storeAt u.1) 22100)
def flush : Layout → Piece
  | [] => blank
  | k::ks => (send k).join (flush ks)
def after (s : Registers) : Layout → Stack → Registers
  | k::ks, x::xs => after (put s k x) ks xs
  | _,_ => s

theorem flushAligned (l : Layout) : Exact (flush l) := by
   induction l with
   | nil => exact Align.empty
   | cons u _ ih =>
     exact ((goodPush _).join (goodInst (storeAt u.1) 22100
        (by cases u.1 <;> decide))).join ih

theorem untouched {k : Loc} {ks : Layout} (miss : k ∉ ks) (s : Registers) (xs : Stack) :
    after s ks xs k = s k := by
   induction ks generalizing xs s with
   | nil => rfl
   | cons h tl ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [List.mem_cons,not_or] at miss
        rw [after,ih miss.2,put,ite_eq_right miss.1]

theorem allWritten {ks : Layout} (unique : ks.Nodup) (s : Registers) (xs : Stack)
     (len : xs.length = ks.length) : ks.map (after s ks xs) = xs := by
  induction ks generalizing xs s with
  | nil =>
    rw [List.length_nil] at len
    rw [List.eq_nil_of_length_eq_zero len]
    rfl
  | cons k ks go =>
    obtain _|⟨x,xs⟩ := xs
    · simp at len
    simp only [List.length_cons,Nat.succ.injEq] at len
    obtain ⟨free,nd⟩ := List.nodup_cons.mp unique
    rw [after,List.map_cons,untouched free,go nd _ _ len]
    simp only [put,ite_true]

variable {o : Start} {cfg : Config} (c : Schedule cfg)
   {pre post : Bytes} {a xs r : Stack} {s : Registers} {z : Chart}
include c

theorem commitOne {u : Loc} {x : Signal} (mem : u ∈ o.layout) (room : xs.length+2 ≤ 1024)
     (tail : RunsAt cfg o (pcAt (pre++(send u).bytes) post xs a) (put s u x) z) :
    RunsAt cfg o (pcAt pre ((send u).bytes++post) (x::xs) a) s
      (goal (send u) (guarded true z)) := by
  obtain ⟨t,w⟩ := u
  let p := push w
  let q := inst (storeAt t) 22100
  rw [send, Piece.join, ←List.append_assoc] at tail
  have h := guardWrite c (p:=⟨pre++p.bytes,post,xs,a⟩) (x:=x) (s:=s) mem room tail
  have u := lit (o:=o) (s:=s) (xs:=x::xs) (a:=a) c w (by simp; omega)
      pre (q.bytes++post) z.write h
  change RunsAt _ _ _ _ (goal p (goal q (guarded true z))) at u
  rw [before] at u
  simpa only [p,q,send,Piece.join,List.append_assoc] using u

theorem commitAll (ks : Layout) (inside : ks ⊆ o.layout)
     (len : xs.length = ks.length) (fit : (xs++r).length+1 ≤ 1024)
     (tail : RunsAt cfg o (pcAt (pre++(flush ks).bytes) post r a) (after s ks xs) z) :
    RunsAt cfg o (pcAt pre ((flush ks).bytes++post) (xs++r) a) s
      (goal (flush ks) (guarded (!ks.isEmpty) z)) := by
  induction ks generalizing xs s pre with
  | nil =>
    cases xs with
    | nil =>
       simpa only [flush,blank,List.append_nil,List.nil_append,goal,guarded,
         List.isEmpty_nil,Bool.not_true,mask,Bool.false_eq_true,ite_false,Nat.zero_add,
         after] using tail
    | cons => simp at len
  | cons u ks ih =>
    obtain _|⟨x,xs⟩ := xs
    · simp at len
    simp only [List.length_cons,Nat.succ.injEq] at len
    simp only [List.cons_append,List.length_cons] at fit
    rw [flush,Piece.join,←List.append_assoc,after] at tail
    have sub := ih (fun _ h => inside (List.mem_cons_of_mem _ h)) len
          (pre:=pre++(send u).bytes) (s:=put s u x) (by omega) tail
    have first := commitOne c (pre:=pre) (s:=s) (x:=x)
        (u:=u) (inside List.mem_cons_self) (by omega) sub
    simp only [flush, Piece.join, List.append_assoc, List.cons_append] at first ⊢
    refine weaken first ?_ ?_
    · simp [goal,guarded,Budget.Fits,Nat.add_assoc]
    exact collapse _ _ _

end Emit
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Emit

/-! A terminal stages response words, snapshots the entire right-hand
    side, flushes the selected keys, then returns or reverts. A panic
    word remains on the operand stack below the staged stores. -/
def outArgs : Exit → Stack
  | .give ys => ys
  | _ => []

def rest : Exit → Stack
  | .panic x => [x]
  | _ => []

theorem alignedLast (x : Exit) : Exact x.part := by
  cases x with
  | refuse => exact alignedReject
  | give _ => exact ((goodPush _).join (goodPush 0)).join (goodInst 0xf3 _ (by decide))
  | panic _ =>
    exact (goodPush 32).join ((goodInst 0x52 _ (by decide)).join (
      ((goodPush magic).join (goodPush 0)).join ((goodInst 0x52 _ (by decide)).join
        (((goodPush 36).join (goodPush 28)).join (goodInst 0xfd _ (by decide))))))

def terminal (l ks : Layout) (ys : Stack) (x : Exit) :=
  (output l 0 (outArgs x)).join
    ((stage l (ys ++ rest x)).join ((flush ks).join x.part))

def terminalValid (l : Layout) (ys : Stack) (x : Exit) :=
   prepared l (outArgs x) && readyArgs l (ys ++ rest x) &&
    decide ((ys ++ rest x).length + 1 ≤ 1024)

theorem terminalExact (l ks : Layout) (ys : Stack) (x : Exit) :
    Exact (terminal l ks ys x) :=
  (memoryAligned l _ _).join ((stageAligned l _).join ((flushAligned ks).join (alignedLast x)))

def spec (p : Piece) (t : Tree) := Chart.mk t ⟨p.gas,p.steps⟩

def Finishes (c : Config) (o : Start) (p : Piece) (t : Tree) :=
   ∀ (pre post : Bytes), RunsAt c o (pcAt pre (p.bytes++post) [] [])
       (initial o.layout) (spec p t)

variable {o : Start} {cfg : Config} (c : Schedule cfg)
include c

theorem endOf (x : Exit) (s : Registers) (pre post : Bytes)
    (n : (outArgs x).length ≤ 2048) :
    RunsAt cfg o (pcAt pre (x.part.bytes++post) (rest x) (outArgs x)) s
      (returnAt o.layout s x) := by
  cases x with
  | refuse => exact refused c
  | give ys => exact returns c n
  | panic y => exact failed c y

theorem finish (ok : o.layout.Valid) (x : Exit) {ks : Layout} {ys : Stack}
    (sub : ks ⊆ o.layout) (len : ys.length = ks.length)
    (ready : terminalValid o.layout ys x = true) :
    Finishes cfg o (terminal o.layout ks ys x)
      (mask (!ks.isEmpty) (.halt (onExit o.layout (after (initial o.layout) ks ys) x))) := by
  simp only [terminalValid,prepared,Bool.and_eq_true,decide_eq_true_eq] at ready
  obtain ⟨⟨⟨mem,room⟩,values⟩,fit⟩ := ready
  intro pre post
  let p := output o.layout 0 (outArgs x)
  let q := stage o.layout (ys++rest x)
  let r := flush ks
  let s := initial o.layout
  let t := returnAt o.layout (after s ks ys) x
  have last := endOf (o:=o) c x (after s ks ys) (((pre++p.bytes)++q.bytes)++r.bytes) post room
  have stores := commitAll c (o:=o) (xs:=ys) (a:=outArgs x) (z:=t)
    (s:=s) (r:=rest x) ks sub len fit last
  have args := stageAll (a:=outArgs x) c ok _ values _ _ _ stores
  have prep := record (a:=[]) c ok (outArgs x)
      (by simpa only [List.length_nil,Nat.zero_add] using room) mem pre _ _ args
  simpa only [terminal,Piece.join,List.append_assoc,p,q,r,s,t,goal,guarded,spec,
    List.length_nil,returnAt,Exit.budget] using prep

end Emit
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Emit

/-! Lower the state-vector representation at a leaf. When the path wrote
    any slot, its normally observable writes are staged together. On a
    failure path there is no surviving poststate, but a single write
    remains mandatory. The verifier needs no information about a later
    processor, optimizer, oracle or supplied target. -/
def slots (l : Layout) (dirty : Bool) (x : Exit) : Layout :=
   if dirty then match x with
     | .give _ => l
     | _ => l.take 1
   else []

def fields (l : Layout) (dirty : Bool) (x : Exit) : Stack :=
   if dirty then match x with
     | .give ys => ys.tail.take l.length
     | _ => [.literal 0]
   else []

def cleanup (l : Layout) : Exit → Exit
  | .give xs => .give (xs.tail.drop l.length)
  | x => x

def shape (l : Layout) (d : Bool) : Exit → Bool
  | .give (.literal x::xs) =>
     decide (x = 0 ∧ l.length ≤ xs.length ∧
       (d = false → xs.take l.length = l.map (initial l)))
  | .give _ => false
  | _ => true

def safeEnd (l : Layout) (d : Bool) (x : Exit) : Bool :=
   (!d || !l.isEmpty) && shape l d x &&
   terminalValid l (fields l d x) (cleanup l x)

def endpoint (l : Layout) (d : Bool) (x : Exit) : Piece :=
    terminal l (slots l d x) (fields l d x) (cleanup l x)

theorem scope (l : Layout) (d : Bool) (x : Exit) : slots l d x ⊆ l := by
   cases d <;> cases x <;> simp [slots,List.take_subset]

theorem permission {l : Layout} {d : Bool} {x : Exit} (h : safeEnd l d x = true) :
    (! (slots l d x).isEmpty) = d := by
  have ok := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
  cases d <;> cases l <;> cases x <;> first | rfl | contradiction

theorem countTransfers {l : Layout} {d : Bool} {x : Exit} (h : safeEnd l d x = true) :
    (fields l d x).length = (slots l d x).length := by
  obtain ⟨ok,shapeOk⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1
  cases d with
  | false => rfl
  | true =>
    cases x with
    | refuse | panic => cases l <;> first | rfl | contradiction
    | give xs =>
       cases xs with
       | nil => contradiction
       | cons v vs =>
         cases v <;> try contradiction
         have n := (of_decide_eq_true shapeOk).2.1
         simp only [fields,slots,ite_true,List.tail_cons,List.length_take,Nat.min_eq_left n]

theorem vector {l : Layout} {d : Bool} {x : Exit} (ok : l.Valid) (h : safeEnd l d x = true) :
    onExit l (after (initial l) (slots l d x) (fields l d x)) (cleanup l x) = x := by
  have shapeOk := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
  have count := countTransfers h
  cases x with
  | refuse | panic => rfl
  | give xs =>
    obtain _|⟨v,vs⟩ := xs
    · contradiction
    cases v <;> try contradiction
    next w =>
      obtain ⟨rfl,_,idle⟩ := of_decide_eq_true shapeOk
      simp only [cleanup,List.tail_cons,onExit]
      cases d with
      | false =>
         simp only [slots,fields,Bool.false_eq_true,ite_false,after,←idle rfl,List.take_append_drop]
      | true =>
         simp only [slots,fields,ite_true,List.tail_cons] at count ⊢
         rw [allWritten ok.1 _ _ count,List.take_append_drop]

theorem readyEnd {cfg : Config} (k : Schedule cfg) {o : Start}
    (ok : o.layout.Valid) {d : Bool} {x : Exit} (h : safeEnd o.layout d x = true) :
    Finishes cfg o (endpoint o.layout d x) (mask d (.halt x)) := by
  have result := finish k ok _ (scope _ _ _) (countTransfers h) ((Bool.and_eq_true _ _).mp h).2
  rw [permission h,vector ok h] at result
  exact result

end Emit
end LedgerVM

end
