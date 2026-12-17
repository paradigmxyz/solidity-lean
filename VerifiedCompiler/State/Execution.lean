import VerifiedCompiler.State.Effects

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Emit

/-! A continuation rule for linking generated code. The check on a
    complete production image is not an obligation of this emitter.
    Prefix and suffix bytes are universally quantified. -/
def goal (p : Piece) (z : Chart) : Chart :=
   ⟨z.tree,⟨p.gas + z.bound.gas,p.steps + z.bound.steps⟩⟩

def pcAt (pre post : Bytes) (stk out : Stack) : Machine :=
   ⟨⟨pre,post,stk⟩,out⟩

def Block (c : Config) (o : Start) (s : Registers) (p : Piece) (xs ys : Stack)
    (a b : Stack) : Prop :=
   ∀ (pre post : Bytes) (z : Chart),
     RunsAt c o (pcAt (pre++p.bytes) post ys b) s z →
     RunsAt c o (pcAt pre (p.bytes++post) xs a) s (goal p z)

variable {c : Config} {o : Start} {s : Registers} {p q : Piece}
  {xs ys us a b d : Stack}

theorem before (p q : Piece) (z : Chart) :
    goal p (goal q z) = goal (p.join q) z := by
  simp [Piece.join, goal, Nat.add_assoc]

theorem Block.join (i : Block c o s p xs ys a b) (j : Block c o s q ys us b d) :
    Block c o s (p.join q) xs us a d := by
   intro pre post z tail
   simp only [Piece.join,List.append_assoc] at tail ⊢
   have last := j (pre++p.bytes) post z (by rw [List.append_assoc]; exact tail)
   have full := i pre (q.bytes++post) _ last
   rw [before] at full
   exact full

def showStack (o : Start) (xs : Stack) := xs.map (Signal.eval o.args)
def memory (o : Start) (xs : Stack) := stamped o.frame (showStack o xs)

theorem atPC (o : Start) (pre post : Bytes) (xs a : Stack) (g : Nat) :
   o.point (pcAt pre post xs a) g =
     place (memory o a) pre post (showStack o xs) g := by
   simp only [Start.point,pcAt,Machine.frame,Cursor.frame,Machine.memory,setEnv,
      cur,materialize,memory,showStack,Start.args,atEntry,Start.pin,Start.environment]
   rfl

theorem charge {r : Result} {g : Nat} {b : Budget}
    (h : Trim b g r) (p : Piece) :
    Trim ⟨p.gas+b.gas,p.steps+b.steps⟩ (g+p.gas) {r with work:=r.work+p.steps} := by
  obtain ⟨time,limit,bound,fault⟩ := h
  exact ⟨by dsimp;omega,Nat.le_trans limit (Nat.le_add_right _ _),
    fun ne => by have := bound ne;dsimp;omega, fault⟩

theorem attach {m m' : Machine} {z : Chart} (p : Piece)
    (step : ∀ (j : Journal) (g : Nat), Path c j p.steps
      (o.point m (g+p.gas)) (o.point m' g))
    (last : RunsAt c o m' s z) :
    RunsAt c o m s (goal p z) := by
  intro j live n g hn hg
  change p.steps + z.bound.steps ≤ n at hn
  change p.gas + z.bound.gas ≤ g at hg
  obtain ⟨r,hit,t,w,b⟩ := last j live (n-p.steps) (g-p.gas) (by omega) (by omega)
  have done := (step j (g-p.gas)).continueRun _ hit
  have paid := charge b p
  rw [Nat.sub_add_cancel (show p.steps ≤ n by omega),
    Nat.sub_add_cancel (show p.gas ≤ g by omega)] at done
  rw [Nat.sub_add_cancel (show p.gas ≤ g by omega)] at paid
  exact ⟨_,done,t,w,paid⟩

theorem ordinary (run : Runs c (memory o a) p (showStack o xs) (showStack o ys)) :
    Block c o s p xs ys a a := by
  intro pre post z next
  refine attach p ?_ next
  intro j g
  rw [atPC, atPC]
  exact run j pre post g

def blank : Piece := ⟨[],0,0⟩

theorem stay : Block c o s blank xs xs a a := by
   intro pre post z next
   have keep : goal blank z = z := by
     cases z; simp [blank,goal]
   rw [keep]
   simpa only [blank,List.append_nil,List.nil_append] using next

@[simp] theorem count (o : Start) (s : Stack) : (showStack o s).length = s.length :=
    List.length_map _

theorem liftStack {x : Signal} {y : Signal} (same : x.eval o.args = y.eval o.args)
   (h : Block c o s p xs (x::ys) a b) : Block c o s p xs (y::ys) a b := by
  intro pre post z next
  apply h
  intro j live n g hn hg
  simp only [atPC,showStack,List.map_cons,same]
  simpa only [atPC,showStack,List.map_cons] using next j live n g hn hg

variable (k : Schedule c)
include k

theorem lit (x : Word) (room : xs.length < 1024) :
    Block c o s (push x) xs (.literal x::xs) a a :=
  ordinary (pushRuns k x (by rw [count];exact room))

def readKey (u : Loc) : Piece := (push u.2).join (inst (readAt u.1) 2100)

theorem fetch {u : Loc} (mem : u ∈ o.layout) (room : xs.length < 1024) :
   Block c o s (readKey u) xs (s u::xs) a a := by
  rcases u with ⟨t,w⟩
  refine (lit k w room).join ?_
  intro pre post z last
  exact load k (p:=⟨pre,post,xs,a⟩) mem room last

theorem fromArg (i : Fin 65536) (user : i.val < bottom) (room : xs.length+1 < 1024) :
    Block c o s (Signal.emit (.arg i)) xs (.arg i::xs) a a := by
  refine ordinary ?_
  have same : o.args i.val = Tape.args (memory o a).environment.input i.val := by
    have small : i.val < cap := Nat.lt_trans user (by decide)
    have absent : ¬window i.val := fun h => Nat.not_le_of_lt user h.1
    change input o.pin o.environment i.val = _
    rw [input,ite_eq_right absent,image,ite_eq_left small]
    rfl
  simp only [showStack,List.map_cons,Signal.eval,same]
  exact value k (memory o a) (.arg i) _ (by rw [List.length_map];exact room)

theorem amount (room : xs.length < 1024) :
    Block c o s (inst 0x34 2) xs (coin::xs) a a := by
  refine ordinary ?_
  intro j pre post g
  exact .cons (Gate.payment k.toPrices j (memory o a) pre post g _
     (by rw [count];exact room)) .nil

theorem size (room : xs.length < 1024) :
    Block c o s (inst 0x36 2) xs (width::xs) a a := by
  refine ordinary ?_
  intro j pre post g
  exact .cons (Fused.cdSize k.toFused j (memory o a) pre post g _
     (by rw [count];exact room)) .nil

theorem peek (room : xs.length+1 < 1024) :
    Block c o s ((push 0).join (inst 0x35 3)) xs (headWord::xs) a a := by
  refine (lit k 0 (by omega)).join (ordinary ?_)
  intro j pre post g
  exact .cons (Gate.calldata k.toPrices j (memory o a) pre post g _
     (by rw [List.length_map];omega)) .nil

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

/-! Compile virtual input registers to ABI word loads, environment
    opcodes, or reads of declared state slots. No direct instruction
    tests static mode; that special guard is handled by a real store. -/
def inputPart (l : Layout) (i : Fin 65536) : Piece :=
    if i.val < bottom then (Signal.arg i).emit
    else if i.val < top then
      match l[i.val-bottom]? with
      | some slot => readKey slot
      | none => blank
    else if i.val = cap then inst 0x34 2
    else if i.val = cap+1 then inst 0x36 2
    else (push 0).join (inst 0x35 3)

def present (l : Layout) (i : Fin 65536) : Bool :=
   decide (i.val < bottom ∨ top < i.val ∨ i.val < bottom+l.length)

theorem inputAligned (l : Layout) (i : Fin 65536) : Exact (inputPart l i) := by
   unfold inputPart
   split
   · exact soundEncoding _
   split
   · split
     next key eq =>
       clear eq
       exact (goodPush _).join (goodInst (readAt key.1) 2100
           (by cases key.1 <;> decide))
     exact Align.empty
   split
   · exact goodInst _ _ (by decide)
   split
   · exact goodInst _ _ (by decide)
   exact (goodPush _).join (goodInst _ _ (by decide))

variable {c : Config} {o : Start} {xs a : Stack}
theorem register (k : Schedule c) (ok : o.layout.Valid) (i : Fin 65536)
    (existsSlot : present o.layout i = true) (room : xs.length+1 < 1024) :
    Block c o (initial o.layout) (inputPart o.layout i) xs (.arg i::xs) a a := by
  have e := of_decide_eq_true (show decide (i.val < bottom ∨ top < i.val ∨
     i.val < bottom + o.layout.length) = true from existsSlot)
  unfold inputPart
  split
  next h => exact fromArg k _ h room
  next h =>
    split
    next hi =>
       have topBound := ok.2
       have fit : i.val-bottom < o.layout.length := by omega
       rw [List.getElem?_eq_getElem fit]
       let slot := o.layout[i.val-bottom]
       have mem : slot ∈ o.layout := List.getElem_mem fit
       apply liftStack _ (fetch (o:=o) (a:=a) (s:=initial o.layout) k mem (xs:=xs) (by omega))
       exact (first ok mem o.journal o.environment).trans (by
          change field o.journal o.owner slot = input o.pin o.environment i.val
          rw [input,ite_eq_left (show window i.val from ⟨by omega,by omega⟩)]
          simp only [Start.pin,start,ite_eq_right (show i.val ≠ top by omega),
            List.getElem?_eq_getElem fit,Option.map_some,Option.getD_some]
          rfl)
    next hi =>
       have topBound := ok.2
       unfold capacity at topBound
       split
       next eq =>
         have v : Signal.arg i = coin := congrArg Signal.arg (Fin.ext eq)
         rw [v];exact amount k (by omega)
       next n =>
         split
         next eq =>
           have v : Signal.arg i = width := congrArg Signal.arg (Fin.ext eq)
           rw [v];exact size k (by omega)
         next m =>
           have v : Signal.arg i = headWord := congrArg Signal.arg
               (Fin.ext (by simp;unfold cap top bottom at *;omega))
           rw [v];exact peek k room

def term (l : Layout) : Signal → Piece
 | .arg i => inputPart l i
 | .literal x => push x
 | .unary k x => (term l x).join (inst k.code k.gas)
 | .binary k x y => ((term l y).join (term l x)).join (inst k.code k.gas)
 | .triple k x y z => (((term l z).join (term l y)).join (term l x)).join (inst k.code k.gas)

def supported (l : Layout) : Signal → Bool
 | .arg i => present l i
 | .literal _ => true
 | .unary _ x => supported l x
 | .binary _ x y => supported l x && supported l y
 | .triple _ x y z => supported l x && supported l y && supported l z

theorem aligned (l : Layout) (e : Signal) : Exact (term l e) := by
  induction e with
  | arg i => exact inputAligned _ _
  | literal x => exact goodPush x
  | unary k x ix => exact ix.join (goodInst k.code _ (by cases k <;> decide))
  | binary k x y ix iy => exact (iy.join ix).join (goodInst k.code _ (by cases k <;> decide))
  | triple k x y z ix iy iz =>
    exact ((iz.join iy).join ix).join (goodInst k.code _ (by cases k <;> decide))

theorem expression (k : Schedule c) (ok : o.layout.Valid) (e : Signal)
    (refs : supported o.layout e = true) (room : xs.length+e.depth < 1024) :
    Block c o (initial o.layout) (term o.layout e) xs (e::xs) a a := by
  induction e generalizing xs with
  | arg i => exact register k ok i refs room
  | literal x => exact lit k x (by omega)
  | unary op x ix =>
      have := depth_pos x
      simp only [Signal.depth] at room
      refine (ix refs room).join (ordinary ?_)
      exact Runs.pure _ (Unary.acts k op _ _ (by simp;omega))
  | binary op x y ix iy =>
      obtain ⟨xok,yok⟩ := (Bool.and_eq_true _ _).mp refs
      have := depth_pos x
      simp only [Signal.depth] at room
      refine ((iy (xs:=xs) yok (by omega)).join
        (ix xok (by simp;omega))).join (ordinary ?_)
      exact Runs.pure _ (Binary.acts k op _ _ _ (by simp;omega))
  | triple op x y z ix iy iz =>
      simp only [supported,Bool.and_eq_true] at refs
      obtain ⟨⟨xok,yok⟩,zok⟩ := refs
      have := depth_pos x
      simp only [Signal.depth] at room
      refine (((iz (xs:=xs) zok (by omega)).join
        (iy yok (by simp;omega))).join (ix xok (by simp;omega))).join (ordinary ?_)
      exact Runs.pure _ (Triple.acts k op _ _ _ _ (by simp;omega))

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

/-! Evaluate all return fields and staged right-hand sides while
    the old state is still available. Only then may the backend
    commit any cell. Thus aliases and swaps preserve the old values. -/
variable {c : Config} {o : Start} {s : Registers} {a xs : Stack}

theorem remember (k : Schedule c) (x : Signal) (room : a.length < 2048)
    (fit : xs.length + 2 < 1024) :
    Block c o s (write a.length) (.literal (pointer a.length)::x::xs) xs a (a++[x]) := by
  intro pre post z next
  have edge : commit (pcAt pre ((write a.length).bytes++post)
        (.literal (pointer a.length)::x::xs) a) =
       some ⟨pcAt (pre++(write a.length).bytes) post xs (a++[x]),(write a.length).gas⟩ := by
     simp only [pcAt,commit,write,inst,List.cons_append,List.nil_append,remove,
       List.length_cons,List.length_nil,List.take_succ_cons,List.take_zero,beq_self_eq_true,
       ite_true,List.drop_succ_cons,List.drop_zero,Option.bind_eq_bind,Option.bind_some,
       guard,room,fit,and_self,Option.pure_def]
  exact LedgerVM.advance (edge:=⟨_,_⟩)
     (Walk.stored k o.frame (writeMemory edge o.pin)) next

def putResult (l : Layout) (n : Nat) (x : Signal) : Piece :=
   ((term l x).join (push (pointer n))).join (write n)
def output (l : Layout) (n : Nat) : Stack → Piece
 | [] => blank
 | x::xs => (putResult l n x).join (output l (n+1) xs)
def feasible (l : Layout) (n : Nat) (x : Signal) : Bool :=
   supported l x && decide (n + x.depth < 1024)
def prepared (l : Layout) (xs : Stack) :=
   xs.all (feasible l 0) && decide (xs.length ≤ 2048)

theorem memoryAligned (l : Layout) (n : Nat) (es : Stack) : Exact (output l n es) := by
  induction es generalizing n with
  | nil => exact Align.empty
  | cons x xs go =>
    exact (((aligned l x).join (goodPush _)).join (goodInst 0x52 _ (by decide))).join (go (n+1))

theorem record (k : Schedule c) (ok : o.layout.Valid) (es : Stack)
    (cap : a.length + es.length ≤ 2048) (valid : es.all (feasible o.layout 0) = true) :
    Block c o (initial o.layout) (output o.layout a.length es) [] [] a (a++es) := by
   induction es generalizing a with
   | nil =>
      rw [List.append_nil]
      exact stay
   | cons x es go =>
      rw [List.length_cons] at cap
      simp only [List.all_cons,Bool.and_eq_true,feasible,decide_eq_true_eq] at valid
      obtain ⟨⟨ref,depth⟩,tail⟩ := valid
      have h := go (a:=a++[x]) (by simp;omega) tail
      rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at h
      exact (((expression k ok x (xs:=[]) ref depth).join (lit k _ (by simp))).join
        (remember k x (by omega) (by decide))).join h

def stage (l : Layout) : Stack → Piece
   | [] => blank
   | x::xs => (stage l xs).join (term l x)
def readyArgs (l : Layout) : Stack → Bool
   | [] => true
   | x::xs => feasible l xs.length x && readyArgs l xs

theorem stageAligned (l : Layout) (es : Stack) : Exact (stage l es) := by
  induction es with
  | nil => exact Align.empty
  | cons x xs ih => exact ih.join (aligned _ _)

theorem stageAll (k : Schedule c) (ok : o.layout.Valid) (es : Stack)
    (valid : readyArgs o.layout es = true) :
    Block c o (initial o.layout) (stage o.layout es) [] es a a := by
  induction es with
  | nil => exact stay
  | cons x xs go =>
    obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp valid
    obtain ⟨refs,depth⟩ := (Bool.and_eq_true _ _).mp head
    exact (go rest).join (expression k ok x refs (of_decide_eq_true depth))

theorem exits {pre post : Bytes} {x : Exit}
    (endProg : Ends c (memory o a) x.part (showStack o xs)
      (x.outcome o.args).ok (x.outcome o.args).bytes) :
    RunsAt c o (pcAt pre (x.part.bytes++post) xs a) s (returnAt o.layout s x) := by
  intro j live n g hn hg
  change x.part.steps ≤ n at hn
  change x.part.gas ≤ g at hg
  have ends := endProg j pre post (g-x.part.gas) (n-x.part.steps)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hg] at ends
  rw [atPC]
  refine ⟨_,ends,?_,live.survives,?_⟩
  · change inspect _ _ _ = some ((onExit o.layout s x).outcome o.args)
    rw [packExit,Start.args,←withJournal live]
    change inspect o.layout o.owner
      ⟨if (x.outcome o.args).ok then .success else .reverted,
         (x.outcome o.args).bytes,j,g-x.part.gas,x.part.steps⟩ = _
    change _ = some (encode o.layout (conclude (field j o.owner) (x.outcome o.args)))
    cases hm : (x.outcome o.args).ok <;> simp only [inspect,conclude,hm,Bool.false_eq_true,↓reduceIte]
  refine ⟨(Nat.le_refl _),Nat.sub_le _ _,fun _ => Nat.le_of_eq (Nat.sub_add_cancel hg).symm,?_⟩
  dsimp only
  split <;> intro h <;> contradiction

variable {pre post : Bytes}
theorem returns (k : Schedule c) (room : a.length ≤ 2048) :
    RunsAt c o (pcAt pre ((reply a.length).bytes++post) [] a) s
      (returnAt o.layout s (.give a)) := by
  have hit := WordVM.complete (stk:=[]) k o.frame (showStack o a)
     (by rwa [count]) (by decide)
  rw [count] at hit
  exact exits (x:=.give a) hit

theorem refused (k : Schedule c) :
    RunsAt c o (pcAt pre (reject.bytes++post) [] []) s
      (returnAt o.layout s .refuse) := by
  refine exits (x:=.refuse) ?_
  intro j pre tail g fuel
  exact Gate.fails k.toPrices j (memory o []) pre tail g fuel []
    (by decide) (by simp [memory,showStack,stamped,flatten])

theorem failed (k : Schedule c) (x : Signal) :
    RunsAt c o (pcAt pre (spill.bytes++post) [x] []) s
      (returnAt o.layout s (.panic x)) :=
   exits (x:=.panic x) (spilled k (memory o []) (x.eval o.args) []
      (by decide) (by simp [memory,showStack,stamped,flatten]))

end Emit
end LedgerVM

end
