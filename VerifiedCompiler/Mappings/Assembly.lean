import VerifiedCompiler.Mappings.Parse

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace MapEmit

open Emit
open Language.Variable (mapPreimage)

/-! Reclaim both scratch words, then append any further return values
    with the ordinary memory expansion charge. The original slot digest
    has already been consumed by the last access. -/

def replacePart (high : Bool) : Piece :=
  (push (if high then 32 else 0)).join (inst 0x52 3)

def appendPart (i : Nat) : Stack → Piece
  | [] => blank
  | _::xs => ((push (pointer i)).join (write i)).join (appendPart (i+1) xs)

def stageData : Stack → Piece
  | [] => blank
  | [_] => replacePart false
  | _::_::xs => ((replacePart false).join (replacePart true)).join (appendPart 2 xs)

theorem replaceFits (flag : Bool) : Exact (replacePart flag) :=
  (goodPush _).join (goodInst _ _ (by decide))

theorem appended (i : Nat) (xs : Stack) : Exact (appendPart i xs) := by
  induction xs generalizing i with
  | nil => exact Align.empty
  | cons x xs ih => exact ((goodPush _).join (goodInst 0x52 _ (by decide))).join (ih (i+1))

theorem dataFits (xs : Stack) : Exact (stageData xs) := by
  match xs with
  | [] => exact Align.empty
  | [_] => exact replaceFits _
  | _::_::xs => exact ((replaceFits false).join (replaceFits true)).join (appended 2 xs)

variable {c : Config} {o : Start} {s : Registers} {xs ys : Stack} (k : Keyed.Tariff c)
include k

theorem storeHead (v w x : Signal) (high : Bool) (fit : xs.length+2 < 1024) :
    Block c o s (replacePart high) (x::xs) xs [v,w] (if high then [v,x] else [x,w]) := by
  refine (lit k.toSchedule _ (by simp;omega)).join ?_
  intro pre post z next
  exact Keyed.overwrite k.toSchedule (p:=⟨pre,post,xs,[v,w]⟩) x high
     (v:=v) (w:=w) rfl fit next

theorem storeTail (xs : Stack) (cap : ys.length+xs.length ≤ 2048)
    (room : xs.length+1 < 1024) :
    Block c o s (appendPart ys.length xs) xs [] ys (ys++xs) := by
  induction xs generalizing ys with
  | nil => rw [List.append_nil];exact stay
  | cons x xs go =>
     rw [List.length_cons] at cap room
     have step := go (ys:=ys++[x]) (by simp;omega) (by omega)
     rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at step
     exact ((lit k.toSchedule _ (by simp;omega)).join
       (remember k.toSchedule x (by omega) (by omega))).join step

def expandResult (a b : Signal) : Stack → Stack
  | [] => [a,b]
  | [x] => [x,b]
  | x::y::xs => x::y::xs

theorem saveWords (a b : Signal) (xs : Stack) (room : xs.length+1 < 1024) :
    Block c o s (stageData xs) xs [] [a,b] (expandResult a b xs) := by
  match xs with
  | [] => exact stay
  | [x] => exact storeHead k a b x false (by decide)
  | x::y::xs =>
     simp only [List.length_cons] at room
     exact ((storeHead k a b x false (by simp;omega)).join
       (storeHead k x b y true (by omega))).join
       (storeTail k xs (ys:=[x,y]) (by simp;omega) (by omega))

/-- A rejection needs no memory expansion even in a frame that has
already used both scratch words. -/
theorem emptyFailure (j : Journal) (f : Frame) (a b : Bytes) (g : Nat) (u v : Word) :
    instruction c j (place (stamped f [u,v]) a (0xfd::b) [0,0] g) =
      .ok (.done ⟨.reverted,[],j,g,0⟩) := by
  rw [headStep k.toBook _ _ _ _ _ _ 0xfd _ _ _ k.rv (by decide) (by decide)]
  let st := place (stamped f [u,v]) a (0xfd::b) [0,0] g
  change (withMemory j st 0 0 0 fun q =>
    .ok (.done ⟨.reverted,readBytes q.memory 0 0,j,q.gas,0⟩)) = _
  have no : 0+memoryCharge st.memory 0 0 = 0 := by
    simp [memoryCharge,requiredWords]
  have ok : expand st.memory 0 0 = .ok st.memory := by
    have len : st.memory.length = 64 := byteCount _
    simp [expand,requiredWords,memoryWords,len]
  simp only [withMemory,no,Nat.not_lt_zero,↓reduceIte,ok,Bind.bind,Except.bind,Nat.sub_zero]
  rfl

def finalOp (offset size : Word) (op : Byte) : Piece :=
   ((push size).join (push offset)).join (inst op 0)

variable {pre post : Bytes}

theorem emitSeal (off amount : Word) (op : Byte) (x : Exit)
    (terminal : ∀ prefixBytes,
      RunsAt c o (pcAt prefixBytes (op::post) [.literal off,.literal amount] xs) s
        ⟨.halt (onExit o.layout s x),⟨0,1⟩⟩) :
    RunsAt c o (pcAt pre ((finalOp off amount op).bytes++post) [] xs) s
       (spec (finalOp off amount op) (.halt (onExit o.layout s x))) := by
  have staged := (lit (xs:=[]) (a:=xs) (s:=s) (o:=o) k.toSchedule amount (by decide)).join
    (lit k.toSchedule off (by simp))
  have result := staged pre (op::post) _ (terminal _)
  simpa only [spec,finalOp,Piece.join,goal,inst,List.append_assoc,List.cons_append,List.nil_append] using result

theorem cancel (a b : Signal) :
    RunsAt c o (pcAt pre ((finalOp 0 0 0xfd).bytes++post) [] [a,b]) s
       (spec (finalOp 0 0 0xfd) (.halt (onExit o.layout s .refuse))) := by
  apply emitSeal k
  intro here j live n g hn _
  obtain _|n := n
  · contradiction
  rw [atPC]
  have hit := emptyFailure k j o.frame here post g (a.eval o.args) (b.eval o.args)
  refine ⟨_,run_done n hit,?_,live.survives,(Nat.le_refl _),(Nat.le_refl _),fun _ => (Nat.le_refl _),?_⟩
  · rfl
  intro hx;contradiction

def payload : Exit → Stack
  | .refuse => []
  | .panic x => [.literal magic,x]
  | .give xs => xs

def ending : Exit → Piece
  | .refuse => finalOp 0 0 0xfd
  | .panic _ => finalOp 28 36 0xfd
  | .give [] => inst 0 0
  | .give xs => WordVM.reply xs.length

def respond (x : Exit) := (stageData (payload x)).join (ending x)

omit k in
theorem placed (x : Exit) : Exact (respond x) := by
  refine (dataFits _).join ?_
  match x with
  | .give [] => exact goodInst 0 _ (by decide)
  | .give (_::_) =>
    exact ((goodPush _).join (goodPush _)).join (goodInst 0xf3 _ (by decide))
  | .refuse | .panic _ =>
    exact ((goodPush _).join (goodPush _)).join (goodInst 0xfd _ (by decide))

theorem epilogue (a b : Signal) (x : Exit) (room : (payload x).length+1 < 1024) :
    RunsAt c o (pcAt pre ((ending x).bytes++post) [] (expandResult a b (payload x))) s
       (spec (ending x) (.halt (onExit o.layout s x))) := by
   match x with
   | .refuse => exact cancel k a b
   | .give [] => exact emptyReturn k.toFees (p:=⟨pre,post,[],[a,b]⟩) (by simp)
   | .give [v] =>
      apply emitSeal k 0 32 0xf3
      intro here
      exact Keyed.emit k.toSchedule (p:=⟨here,post,[],[v,b]⟩) (z:=v) (v:=b) rfl (by simp)
   | .give (v::w::tail) =>
      exact Emit.returns k.toSchedule (a:=v::w::tail) (by change (v::w::tail).length+1<1024 at room;omega)
   | .panic e =>
      apply emitSeal k 28 36 0xfd
      intro here
      exact Keyed.direct k.toSchedule ⟨here,post,[],[.literal magic,e]⟩ e (by simp) rfl

theorem reply (a b : Signal) (x : Exit) (room : (payload x).length+1 < 1024) :
    RunsAt c o (pcAt pre ((respond x).bytes++post) (payload x) [a,b]) s
       (spec (respond x) (.halt (onExit o.layout s x))) := by
   have last := epilogue k (o:=o) (s:=s)
     (pre:=pre++(stageData (payload x)).bytes) (post:=post) a b x room
   have stored := saveWords k a b _ room pre ((ending x).bytes++post) _ last
   simpa only [respond,spec,goal,Piece.join,List.append_assoc] using stored
end MapEmit
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace MapEmit

open Emit
open Language.Variable (mapPreimage)

/-! The sentinel for static permission is discharged at one actual
SSTORE. Even a path that will later panic first attempts the store.
A reverted store cannot discard a protection fault. -/

def drive (d : Bool) : Piece := if d then locate.join (inst 0x55 22100) else blank
def beforeStore (d : Bool) (x : Signal) (s : Stack) := if d then x::s else s
def afterStore (d : Bool) (s : Registers) (w : Word) (x : Signal) :=
   if d then put s (false,w) x else s

theorem sends (d : Bool) : Exact (drive d) := by
  cases d
  · exact Align.empty
  exact alignedLocate.join (goodInst _ _ (by decide))

variable {c : Config} {o : Start} {base w : Word} {s : Registers} {xs : Stack}
    {pre post : Bytes} {z : Chart} (k : Keyed.Tariff c) (h : Scope o base w)
include k h

theorem ship (d : Bool) (x : Signal) (room : xs.length+3 ≤ 1024)
    (tail : RunsAt c o (pcAt (pre++(drive d).bytes) post xs (mapPreimage base))
        (afterStore d s w x) z) :
    RunsAt c o (pcAt pre ((drive d).bytes++post) (beforeStore d x xs) (mapPreimage base)) s
      (goal (drive d) (guarded d z)) := by
   cases d with
   | false =>
      simpa only [drive,blank,beforeStore,afterStore,Bool.false_eq_true,ite_false,
         List.append_nil,List.nil_append,goal,guarded,mask,Nat.zero_add] using tail
   | true =>
      let q := inst 0x55 22100
      simp only [drive,ite_true,Piece.join,←List.append_assoc,afterStore] at tail
      have written := guardWrite k.toSchedule (p:=⟨pre++locate.bytes,post,xs,mapPreimage base⟩)
         (x:=x) (s:=s) h.home (by change xs.length+2 ≤ 1024;omega) tail
      have stepped := atKey k h (s:=s) (xs:=x::xs) (by simpa using room)
        pre (q.bytes++post) z.write written
      change RunsAt _ _ _ _ (goal locate (goal q (guarded true z))) at stepped
      rw [before] at stepped
      simpa only [q,beforeStore,drive,ite_true,Piece.join,List.append_assoc] using stepped

def initStack (d : Bool) (x : Signal) (ret : Exit) := beforeStore d x (payload ret)
def terminal (d : Bool) (x : Signal) (ret : Exit) :=
  (stage (initStack d x ret)).join ((drive d).join (respond ret))

omit k h in
theorem terminalExact (d : Bool) (x : Signal) (ret : Exit) : Exact (terminal d x ret) :=
   (stages _).join ((sends d).join (placed ret))

theorem finish (d : Bool) (x : Signal) (ret : Exit)
    (ready : admitted (initStack d x ret) = true)
    (room : (payload ret).length+3 ≤ 1024) :
    RunsAt c o (pcAt pre ((terminal d x ret).bytes++post) [] (mapPreimage base))
      (initial o.layout) (spec (terminal d x ret)
        (mask d (.halt (onExit o.layout (afterStore d (initial o.layout) w x) ret)))) := by
   let p := stage (initStack d x ret)
   let q := drive d
   let r := respond ret
   let s := initial o.layout
   let t := spec r (.halt (onExit o.layout (afterStore d s w x) ret))
   have last := reply (o:=o) (s:=afterStore d s w x) (pre:=(pre++p.bytes)++q.bytes)
     (post:=post) k (Language.readIndex 0) (.literal base) ret (by omega)
   have act := ship (o:=o) (pre:=pre++p.bytes) (post:=r.bytes++post) (s:=s)
     (z:=t) k h d x room last
   have all := prep k h _ ready pre (q.bytes++(r.bytes++post)) _ act
   simpa only [p,q,r,s,t,spec,terminal,Piece.join,List.append_assoc,goal,guarded,initStack] using all

def value : Exit → Signal
  | .give (_::v::_) => v
  | _ => .literal 0

def result : Exit → Exit
  | .give (_::_::out) => .give out
  | x => x

def shape (d : Bool) : Exit → Bool
  | .give (.literal a::v::_) => decide (a = 0 ∧ (d = false → v = ref 0))
  | .give _ => false
  | _ => true

def admittedEnd (d : Bool) (x : Exit) : Bool :=
  shape d x && admitted (initStack d (value x) (result x)) &&
    decide ((payload (result x)).length+3 ≤ 1024)

omit k in
theorem recover {d : Bool} {x : Exit} (ok : shape d x = true) :
    onExit o.layout (afterStore d (initial o.layout) w (value x)) (result x) = x := by
  cases x with
  | refuse | panic => rfl
  | give xs =>
    obtain _|⟨head,_|⟨v,tail⟩⟩ := xs
    · contradiction
    · cases head <;> contradiction
    cases head <;> try contradiction
    next code =>
      obtain ⟨rfl,stand⟩ := of_decide_eq_true ok
      have eq : afterStore d (initial o.layout) w v (false,w) = v := by
         cases d
         · exact h.slot.trans (stand rfl).symm
         simp [afterStore,put]
      simp only [result,value,onExit]
      have row : o.layout.map (afterStore d (initial o.layout) w v) = [v] := by
        rw [h.atSlot,Keyed.layout] at eq ⊢
        rw [List.map_cons,List.map_nil,eq]
      rw [row]
      rfl

theorem atEnd {d : Bool} {x : Exit} (valid : admittedEnd d x = true) :
    RunsAt c o (pcAt pre ((terminal d (value x) (result x)).bytes++post) [] (mapPreimage base))
      (initial o.layout) (spec (terminal d (value x) (result x)) (mask d (.halt x))) := by
   simp only [admittedEnd,Bool.and_eq_true] at valid
   have last := finish (pre:=pre) (post:=post) k h d (value x) (result x) valid.1.2
       (of_decide_eq_true valid.2)
   rw [recover h valid.1.1] at last
   exact last
end MapEmit
end LedgerVM

end
