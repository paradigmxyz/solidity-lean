import VerifiedCompiler.Mappings.Nested

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Atlas

open Reaching (Trail Active choose)
open Keyed (ScanCell layout good stopped)
open Language (Shape)

/-! The lookup table is universal: every digest used, even off the
source program's reachable paths, must have a verified equation in
the same environment. There is no trusted inference of slots. -/

def trace (path : List Stamp) (hints : List Shape) : Nat → Trail → ScanCell
  | 0,_,_,_ => none
  | n+1,t,v,m =>
    let go := trace path hints n t
    match one m with
    | some e => (go v e.next).map (Chart.next e.gas)
    | none =>
      match m.atPC.post.head? with
      | some 0x00 => stopped v m
      | some 0x54 => reading go v m
      | some 0x55 => writing go v m
      | some 0x20 => issue path hints t go v m
      | some 0x52 => Keyed.save go v m
      | some 0xf3 => finish v m
      | some 0xfd => cancel v m
      | _ => do
        let r ← Locate.choice m.atPC
        guard (portable r.guard)
        choose (fun t => trace path hints n t v) t m.output r

theorem correct {c o w} (t : Keyed.Tariff c) {path} (single : Start.layout o = [(false,w home)])
    (ok : ∀ item ∈ path, TrueAt o w item) (hints : List Shape) (n : Nat) {g : Trail} (live : Active (environment o w) g) :
    Valid c o w (trace path hints n g) := by
  have mem : (false,w home) ∈ o.layout := by simp [single]
  induction n generalizing g with
  | zero =>
    intro v s m z _ _ h
    contradiction
  | succ n ih =>
    intro v s m z hv free h
    rw [trace] at h
    split at h
    next e hit =>
       obtain ⟨_,hr,rfl⟩ := Option.map_eq_some_iff.mp h
       exact linearized t.toSchedule w hit (ih live hv free hr)
    next =>
       split at h
       · exact halted t.toFees single hv free h
       · exact loaded t.toSchedule mem (ih live) hv free h
       · exact saved t.toSchedule mem (ih live) hv free h
       · exact granted t ok live (ih live) hv free h
       · exact savedPair t.toFees (ih live) hv free h
       · exact finished t.toFees single hv free h
       · exact cancelled t.toFees hv free h
       obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp h
       simp only [guard,Option.bind_eq_bind,Option.pure_def] at rest
       split at rest
       next pass =>
         exact crossed t.toSchedule w pass hr live _ (fun new e => ih new hv free e) rest
       contradiction

def analyze (path : List Stamp) (hints : List Shape) (n : Nat) (code : Bytes) :=
  trace path hints n [] (ref 0) (Harvest.root code)

theorem machine {c} (t : Keyed.Tariff c) {n code z path hints}
    (checked : analyze path hints n code = some z) (state : Journal) (e : Env) (w : Input)
    (loc : ∀ item ∈ path, TrueAt ⟨layout (w home),state,{environment:=e,code:=[],gas:=0}⟩ w item)
    (fuel g : Nat) (hn : z.bound.steps ≤ fuel) (hg : z.bound.gas ≤ g) :
    ∃ r, run fuel c state {environment:=e,code:=code,gas:=g} = .ok r ∧
      More z.bound g r (layout (w home)) state e.address (z.tree.eval (atEntry (layout (w home)) state e)) := by
  let o : Start := ⟨layout (w home),state,{environment:=e,code:=[],gas:=0}⟩
  have atZero : initial (layout (w home)) (false,w home) = ref 0 := by
    simp [initial,layout]
  exact correct (o:=o) (path:=path) (w:=w) t rfl loc hints n (g:=[]) trivial (m:=Harvest.root code)
    atZero (by decide) checked state (entered (good (w home)) e state) fuel g hn hg

open Language (readIndex readIndexValue)

/-- Solidity layout, inside out. No injectivity premise on Keccak. -/
def cell (base : Word) (a : Input) : Nat → Word
  | 0 => base
  | n+1 => Keccak.hash (wordBytes (a n) ++ wordBytes (cell base a n))

def witness (base : Word) (e : Env) (rank : Nat) : Input :=
   fun i => cell base (Tape.args e.input) (rank-(i-home))

theorem address (base : Word) (e : Env) (rank : Nat) :
    witness base e rank home = cell base (Tape.args e.input) rank := by
  simp only [witness,Nat.sub_self,Nat.sub_zero]

def stamp (base : Word) (rank i : Nat) : Stamp :=
   ⟨i,[readIndex (rank-(i+1)), if i+1 = rank then .literal base else symbol (i+1)]⟩

def directory (base : Word) (rank : Nat) := (List.range rank).map (stamp base rank)

theorem recorded {n : Nat} (width : home+n ≤ top) (base : Word) (e : Env)
    (l : Layout) (journal : Journal) :
    ∀ item ∈ directory base n,
     TrueAt ⟨l,journal,{environment:=e,code:=[],gas:=0}⟩ (witness base e n) item := by
  intro item hi
  obtain ⟨i,ix,rfl⟩ := List.mem_map.mp hi
  have bound := List.mem_range.mp ix
  let o : Start := ⟨l,journal,{environment:=e,code:=[],gas:=0}⟩
  let w := witness base e n
  let j := n-(i+1)
  unfold home top bottom at width
  have room : j < bottom := by unfold j bottom;omega
  have free : portable (readIndex j) = true := by
    have out : ¬mark j := by unfold mark;omega
    simp [readIndex,room,portable,out]
  have key := original o w free
  rw [show o.args = atEntry l journal e by rfl,readIndexValue l journal e j room] at key
  have val : (if i+1 = n then Signal.literal base else symbol (i+1)).eval (environment o w) =
      cell base (Tape.args e.input) j := by
    by_cases last : i+1 = n
    · rw [ite_eq_left last, show j = 0 by unfold j;omega, Signal.eval,cell]
    · rw [ite_eq_right last,marked _ _ _ (by unfold bottom top;omega)]
      change witness base e n (home+(i+1)) = _
      simp only [witness,Nat.add_sub_cancel_left,j]
  refine ⟨by change home+i < top;unfold home top bottom;omega,?_⟩
  change Keccak.hash (flatten ([readIndex j,if i+1 = n then Signal.literal base else symbol (i+1)].map (Signal.eval (environment o w)))) =
    witness base e n (home+i)
  simp only [List.map_cons,List.map_nil,key,val,flatten,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,witness,Nat.add_sub_cancel_left,show n-i = j+1 by unfold j;omega]
  rfl
open Persistent (invoke)
open Language.Variable (Models model)

def atCell (base : Word) (rank : Nat) (a : Input) := cell base a rank

theorem follows {c m rank base hs fuel t ds}
    (k : Keyed.Tariff c) (width : home+rank ≤ top)
    (legal : Language.eligible (layout 0) ds = true)
    (code : analyze (directory base rank) hs fuel (Image.target m).code = some t)
    (room : t.bound.Fits m.reserve)
    (eq : ∀ l w (e : Env), e.input.length < 2^256 →
       (Language.program (layout 0) ds).eval (atEntry l w e) = t.tree.eval (atEntry l w e)) :
    Language.Variable.Models c m (Language.Variable.model (atCell base rank) ds) := by
  intro w e n g live enough
  obtain ⟨len,n0,g0⟩ := enough
  obtain ⟨r,h,view,saved,cost⟩ := machine k code w e (witness base e rank)
    (recorded width base e _ w) n g (Nat.le_trans room.2 n0) (Nat.le_trans room.1 g0)
  rw [address] at view
  refine ⟨settled w r,?_,settles live ⟨?_,saved,cost.grow room⟩⟩
  · rw [invoke,live.1,SolarTV.EVM.State.execute,h]
    rfl
  rw [←Language.Variable.dynamic legal w e len]
  exact view.trans (congrArg some (eq _ w e len).symm)
end Atlas
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace MultiEmit

open Emit
open MapEmit (locate fetch leaf gen stage supports admitted)

/-! General theorem for a two-word scratch buffer. Existing code
    generation for expressions and branches is shared unchanged.
    The only address premise is an equality *at this call*. -/

abbrev Pair := Signal × Signal
def contents (x : Pair) : Stack := [x.1,x.2]

structure Scope (o : Start) (base : Pair) (w : Word) : Prop where
  atSlot : o.layout = Keyed.layout w
  physical : Keccak.hash (flatten ((contents base).map (Signal.eval o.args))) = w

section
variable {base : Pair} {w : Word} {c : Config} {o : Start} {xs : Stack} {s : Registers}
  (k : Keyed.Tariff c) (h : Scope o base w)

theorem Scope.valid (q : Scope o base w) : o.layout.Valid := by
  rw [q.atSlot]; exact Keyed.good _

theorem Scope.home (q : Scope o base w) : (false,w) ∈ o.layout := by
  rw [q.atSlot];simp [Keyed.layout]

theorem Scope.slot (q : Scope o base w) :
    initial o.layout (false,w) = ref 0 := by
  rw [q.atSlot];simp [initial,Keyed.layout]

include k h

theorem atKey (room : xs.length+2 ≤ 1024) :
    Block c o s locate xs (.literal w :: xs) (contents base) (contents base) := by
  refine ((lit k.toSchedule 64 (by omega)).join (lit k.toSchedule 0 (by simp;omega))).join ?_
  intro pre post z tail
  exact Keyed.digest k (p:=⟨pre,post,xs,contents base⟩) room (by change 2 < 2048;decide)
    h.physical tail

theorem stored (room : xs.length+2 ≤ 1024) :
    Block c o s MapEmit.fetch xs (s (false,w)::xs) (contents base) (contents base) := by
  refine (atKey k h room).join ?_
  intro pre post z tail
  exact LedgerVM.load k.toSchedule (p:=⟨pre,post,xs,contents base⟩)
      h.home (by change xs.length < 1024;omega) tail

theorem fromRegister (i : Fin 65536) (needed : present (Keyed.layout 0) i = true)
    (room : xs.length+2 < 1024) :
    Block c o (initial o.layout) (leaf i) xs (.arg i::xs) (contents base) (contents base) := by
  rw [leaf]
  simp only [present,Keyed.layout,List.length_cons,List.length_nil] at needed
  split
  next atRef =>
    have exactSlot : initial o.layout (false,w) = .arg i := by
      rw [h.slot]
      have e : i = ⟨bottom,by decide⟩ := Fin.ext atRef
      rw [e];rfl
    rw [←exactSlot]
    exact MultiEmit.stored k h (Nat.le_of_lt room)
  next away =>
    have a : i.val < bottom ∨ top < i.val := by have := of_decide_eq_true needed;omega
    have same : inputPart [] i = inputPart o.layout i := by
      rcases a with small|big
      · rw [inputPart,ite_eq_left small,inputPart,ite_eq_left small]
      have upper : ¬i.val < top := by omega
      have lower : ¬i.val < bottom := by unfold top at big;unfold bottom;omega
      simp only [inputPart,ite_eq_right lower,ite_eq_right upper]
    rw [same]
    exact Emit.register k.toSchedule h.valid _ (by simp [present,h.atSlot,Keyed.layout];omega) (by omega)

theorem expression (e : Signal)
    (refs : Emit.supported (Keyed.layout 0) e = true) (room : xs.length+e.depth+1 < 1024) :
    Block c o (initial o.layout) (gen e) xs (e::xs) (contents base) (contents base) := by
  induction e generalizing xs with
  | arg i => exact fromRegister k h i refs room
  | literal x => exact lit k.toSchedule x (by omega)
  | unary op x ix =>
      have := depth_pos x
      simp only [Signal.depth] at room
      refine (ix refs room).join (ordinary ?_)
      exact Runs.pure _ (Unary.acts k.toSchedule op _ _ (by simp;omega))
  | binary op x y ix iy =>
      obtain ⟨xok,yok⟩ := (Bool.and_eq_true _ _).mp refs
      have := depth_pos x
      simp only [Signal.depth] at room
      refine ((iy (xs:=xs) yok (by omega)).join
        (ix xok (by simp;omega))).join (ordinary ?_)
      exact Runs.pure _ (Binary.acts k.toSchedule op _ _ _ (by simp;omega))
  | triple op x y z ix iy iz =>
      simp only [Emit.supported,Bool.and_eq_true] at refs
      obtain ⟨⟨xok,yok⟩,zok⟩ := refs
      have := depth_pos x
      simp only [Signal.depth] at room
      refine (((iz (xs:=xs) zok (by omega)).join
        (iy yok (by simp;omega))).join (ix xok (by simp;omega))).join (ordinary ?_)
      exact Runs.pure _ (Triple.acts k.toSchedule op _ _ _ _ (by simp;omega))

theorem prep (es : Stack) (valid : admitted es = true) :
    Block c o (initial o.layout) (stage es) [] es (contents base) (contents base) := by
  induction es with
  | nil => exact stay
  | cons x xs go =>
    obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp valid
    obtain ⟨refs,depth⟩ := (Bool.and_eq_true _ _).mp head
    exact (go rest).join (expression k h x refs (of_decide_eq_true depth))
end

section
open Emit
open MapEmit (drive beforeStore afterStore locate terminal initStack stage admitted payload
  respond reply shape value result admittedEnd)

variable {c : Config} {o : Start} {base : Pair} {w : Word} {s : Registers} {xs : Stack}
    {pre post : Bytes} {z : Chart} (k : Keyed.Tariff c) (h : Scope o base w)
include k h

theorem ship (d : Bool) (x : Signal) (room : xs.length+3 ≤ 1024)
    (tail : RunsAt c o (pcAt (pre++(drive d).bytes) post xs (contents base))
        (afterStore d s w x) z) :
    RunsAt c o (pcAt pre ((drive d).bytes++post) (beforeStore d x xs) (contents base)) s
      (goal (drive d) (guarded d z)) := by
   cases d with
   | false =>
      simpa only [drive,blank,beforeStore,afterStore,Bool.false_eq_true,ite_false,
         List.append_nil,List.nil_append,goal,guarded,mask,Nat.zero_add] using tail
   | true =>
      let q := inst 0x55 22100
      simp only [drive,ite_true,Piece.join,←List.append_assoc,afterStore] at tail
      have written := guardWrite k.toSchedule (p:=⟨pre++locate.bytes,post,xs,contents base⟩)
         (x:=x) (s:=s) h.home (by change xs.length+2 ≤ 1024;omega) tail
      have stepped := atKey k h (s:=s) (xs:=x::xs) (by simpa using room)
        pre (q.bytes++post) z.write written
      change RunsAt _ _ _ _ (goal locate (goal q (guarded true z))) at stepped
      rw [before] at stepped
      simpa only [q,beforeStore,drive,ite_true,Piece.join,List.append_assoc] using stepped

theorem finish (d : Bool) (x : Signal) (ret : Exit)
    (ready : admitted (initStack d x ret) = true)
    (room : (payload ret).length+3 ≤ 1024) :
    RunsAt c o (pcAt pre ((terminal d x ret).bytes++post) [] (contents base))
      (initial o.layout) (spec (terminal d x ret)
        (mask d (.halt (onExit o.layout (afterStore d (initial o.layout) w x) ret)))) := by
   let p := stage (initStack d x ret)
   let q := drive d
   let r := respond ret
   let s := initial o.layout
   let t := spec r (.halt (onExit o.layout (afterStore d s w x) ret))
   have last := MapEmit.reply (o:=o) (s:=afterStore d s w x) (pre:=(pre++p.bytes)++q.bytes)
     (post:=post) k base.1 base.2 ret (by omega)
   have act := ship (o:=o) (pre:=pre++p.bytes) (post:=r.bytes++post) (s:=s)
     (z:=t) k h d x room last
   have all := prep k h _ ready pre (q.bytes++(r.bytes++post)) _ act
   simpa only [p,q,r,s,t,spec,MapEmit.terminal,Piece.join,List.append_assoc,goal,guarded,initStack] using all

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
      simp only [result,MapEmit.value,onExit]
      have row : o.layout.map (afterStore d (initial o.layout) w v) = [v] := by
        rw [h.atSlot,Keyed.layout] at eq ⊢
        rw [List.map_cons,List.map_nil,eq]
      rw [row]
      rfl

theorem atEnd {d : Bool} {x : Exit} (valid : admittedEnd d x = true) :
    RunsAt c o (pcAt pre ((terminal d (value x) (result x)).bytes++post) [] (contents base))
      (initial o.layout) (spec (terminal d (value x) (result x)) (mask d (.halt x))) := by
   simp only [admittedEnd,Bool.and_eq_true] at valid
   have last := finish (pre:=pre) (post:=post) k h d (value x) (result x) valid.1.2
       (of_decide_eq_true valid.2)
   rw [recover h valid.1.1] at last
   exact last
end

section
open Emit
open MapEmit (physical alignment admittedEnd gen supports aligned)

def Executes (base : Pair) (c : Config) (o : Start) (pc : Nat) (p : Piece) (t : Tree) :=
   ∀ pre post, List.length pre = pc → Align.Aligned pre →
      RunsAt c o (pcAt pre (p.bytes++post) [] (contents base)) (initial o.layout) (spec p t)

variable {base : Pair} {w : Word}
variable {c : Config} {o : Start} {pc : Nat} {v : Signal} {x y : Tree}
    {p q : Piece} {pre post : Bytes} {d : Bool}

variable (k : Schedule c)
include k

theorem left (len : pre.length = pc) (aligned : Align.Aligned pre)
    (small : dest pc p < 65536) (zero : v.eval o.args = 0)
    (run : Executes base c o (pc+4) p x) :
    RunsAt c o (pcAt pre ((forks pc p q).bytes++post) [v] (contents base))
      (initial o.layout) (spec (forks pc p q) x) := by
  let r := flag (dest pc p)
  have t := run (pre++r.bytes) (0x5b::(q.bytes++post))
     (by simp [len,r]) (aligned.join (flagGood _))
  have z : Block c o (initial o.layout) r [v] [] (contents base) (contents base) := by
     refine ordinary ?_
     simp only [showStack,List.map_cons,List.map_nil,zero]
     exact flagZero k (memory o (contents base)) _ small (by decide)
  have rj := z pre _ _ t
  rw [show (forks pc p q).bytes++post =
      r.bytes ++ (p.bytes ++ (0x5b::(q.bytes++post))) by
        simp only [forks,front,r,Piece.join,List.append_assoc,List.cons_append]]
  refine weaken rj ?_ rfl
  change 13+p.gas ≤ 13+max p.gas (1+q.gas) ∧ 2+p.steps ≤ 2+max p.steps (1+q.steps)
  omega

theorem right (len : pre.length = pc) (aligned : Align.Aligned pre)
    (small : dest pc p < 65536) (nz : v.eval o.args ≠ 0)
    (body : Exact p) (run : Executes base c o (dest pc p+1) q x) :
    RunsAt c o (pcAt pre ((forks pc p q).bytes++post) [v] (contents base))
      (initial o.layout) (spec (forks pc p q) x) := by
  let pre' := pre++(front pc p).bytes
  have aligned' : Align.Aligned pre' := aligned.join ((flagGood _).join body)
  have pos : pre'.length = dest pc p := by
    simp only [pre',front,dest,Piece.join,List.length_append,len,flagLen,Nat.add_assoc]
  have last := run (pre'++label.bytes) post (by simp [pos,label,inst])
     (aligned'.join (goodInst 0x5b 1 (by decide)))
  have lab : Block c o (initial o.layout) label [] [] (contents base) (contents base) :=
      ordinary (goLabel k _ (by simp))
  have t := lab pre' _ _ last
  let jump : Piece := ⟨(front pc p).bytes,13,2⟩
  have u : RunsAt c o (pcAt pre ((forks pc p q).bytes++post) [v] (contents base))
        (initial o.layout) (goal jump (goal label (spec q x))) := by
    apply attach jump _ t
    intro j g
    rw [atPC,atPC]
    have step := goRight k j (memory o (contents base)) g [] (v.eval o.args) nz pre
      (q.bytes++post) p (by decide) aligned body len small
    simpa only [forks,List.append_assoc,List.cons_append,showStack,List.map_cons,List.map_nil,
      jump,label,inst,List.nil_append,pre'] using step
  refine weaken u ?_ rfl
  change 13+(1+q.gas) ≤ 13+max p.gas (1+q.gas) ∧ 2+(1+q.steps) ≤ 2+max p.steps (1+q.steps)
  omega

omit k in
theorem decideBranch (toll : Keyed.Tariff c) (ok : Scope o base w) (admitted : supports 0 v = true)
    (body : Exact p) (small : dest (pc+(gen v).bytes.length) p < 65536)
    (yes : Executes base c o (dest (pc+(gen v).bytes.length) p+1) q (mask d x))
    (no : Executes base c o (pc+(gen v).bytes.length+4) p (mask d y)) :
    Executes base c o pc ((gen v).join
       (forks (pc+(gen v).bytes.length) p q)) (mask d (.ask v x y)) := by
  intro pre post len prior
  let t := gen v
  let f := forks (pc+t.bytes.length) p q
  have length : (pre++t.bytes).length = pc+t.bytes.length := by simp [len]
  have valid : Align.Aligned (pre++t.bytes) := prior.join (aligned _)
  have transition : RunsAt c o (pcAt (pre++t.bytes) (f.bytes++post) [v] (contents base))
       (initial o.layout) (spec f (mask d (.ask v x y))) := by
    by_cases zero : v.eval o.args = 0
    · refine weaken (left (q:=q) (post:=post) toll.toSchedule length valid small zero no) ⟨(Nat.le_refl _),(Nat.le_refl _)⟩ ?_
      simp only [spec,select,ite_eq_left zero]
    refine weaken (right (post:=post) toll.toSchedule length valid small zero body yes) ⟨(Nat.le_refl _),(Nat.le_refl _)⟩ ?_
    simp only [spec,select,ite_eq_right zero]
  obtain ⟨refs,depth⟩ := (Bool.and_eq_true _ _).mp admitted
  have r := expression (xs:=[]) toll ok v refs
     (of_decide_eq_true depth) pre (f.bytes++post) _ transition
  simpa only [Piece.join,List.append_assoc,t,f,goal,spec] using r

omit k

theorem compileTree {c : Config} {o : Start} {base : Pair} {w : Word} (sched : Keyed.Tariff c)
    (ok : Scope o base w) (t : Tree) (pc : Nat) (d : Bool)
    (sized : pc + (physical t pc d).piece.bytes.length ≤ 24576)
    (scope : (physical t pc d).fits = true) :
    Executes base c o pc (physical t pc d).piece (mask d t) := by
   induction t generalizing pc d with
   | halt x =>
     intro pre post _ _
     exact atEnd sched ok scope
   | ask v yes no iy ino =>
     rw [MapEmit.physical] at sized scope ⊢
     split at sized
     next h =>
       rw [ite_eq_left h] at scope ⊢
       obtain ⟨rfl' ,rfl''⟩ := h
       subst v;subst yes
       intro pre post len aligned
       have carried := ino pc true sized scope pre post len aligned
       refine weaken carried ⟨(Nat.le_refl _),(Nat.le_refl _)⟩ ?_
       cases d
       · rfl
       exact (collapse true no o.args).symm
     next h =>
       rw [ite_eq_right h] at scope ⊢
       dsimp only at sized scope ⊢
       let front := gen v
       let here := pc + front.bytes.length
       let a := physical no (here+4) d
       let b := physical yes (dest here a.piece + 1) d
       have bound : here + (forks here a.piece b.piece).bytes.length ≤ 24576 := by
         simp only [Piece.join,List.length_append] at sized
         unfold here
         rw [Nat.add_assoc]
         exact sized
       rw [distance] at bound
       obtain ⟨⟨feasibleV,validA⟩,validB⟩ := (by
         simpa only [Bool.and_eq_true] using scope :
           (supports 0 v = true ∧ a.fits = true) ∧ b.fits = true)
       have fitsA : here+4+a.piece.bytes.length ≤ 24576 := by unfold dest at bound;omega
       have fitsB : dest here a.piece + 1 + b.piece.bytes.length ≤ 24576 := bound
       have branch : dest here a.piece < 65536 := by omega
       exact decideBranch sched ok feasibleV (alignment _ _ _) branch
         (iy _ _ fitsB validB) (ino _ _ fitsA validA)
end

section
open Emit
open MapEmit (prime locate replacePart storeHead)
open Language (readIndex readIndexValue)
open Atlas (cell)

/-- Rank minus one. Start with [calldata[0], base]. Each additional
    level costs one real KECCAK256, two in-place stores and a key
    load. No hash constant is supplied to the code generator. -/
def beginAt (base : Word) : Nat → Piece
  | 0 => prime base
  | n+1 =>
    ((((beginAt base n).join locate).join (replacePart true)).join
        (readIndex (n+1)).emit).join (replacePart false)

theorem prefixAligned (base : Word) (n : Nat) : Exact (beginAt base n) := by
  induction n with
  | zero => exact MapEmit.alignedStart _
  | succ n h =>
    exact (((h.join MapEmit.alignedLocate).join (MapEmit.replaceFits true)).join
         (soundEncoding _)).join (MapEmit.replaceFits false)

def scratch (base : Word) (e : Env) (n : Nat) : Pair :=
   (readIndex n,.literal (cell base (Tape.args e.input) n))

theorem derived (o : Start) (base : Word) (n : Nat) (room : n < bottom) :
    Keccak.hash (flatten ((contents (scratch base o.environment n)).map (Signal.eval o.args))) =
    cell base (Tape.args o.environment.input) (n+1) := by
  have key : (readIndex n).eval o.args = Tape.args o.environment.input n :=
     readIndexValue o.layout o.journal o.environment n room
  simp only [contents,scratch,List.map_cons,List.map_nil,key,Signal.eval,flatten,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,cell]

variable {c : Config} {o : Start} {s : Registers} (k : Keyed.Tariff c)
include k

theorem takeHash (base : Word) (n : Nat) (room : n < bottom) :
    let t := contents (scratch base o.environment n)
    Block c o s locate [] [.literal (cell base (Tape.args o.environment.input) (n+1))] t t := by
   intro t
   refine ((lit k.toSchedule 64 (by decide)).join (lit k.toSchedule 0 (by decide))).join ?_
   intro pre post z more
   exact Keyed.digest k (p:=⟨pre,post,[],t⟩) (by change 0 + 2 ≤ 1024; decide) (by change 2 < 2048;decide)
      (derived o base n room) more

theorem param (n : Nat) (room : n < bottom) (xs : Stack) :
    Block c o s (readIndex n).emit [] [readIndex n] xs xs := by
  rw [readIndex,dite_eq_left room]
  exact Emit.fromArg k.toSchedule _ room (by decide)

theorem init (ok : o.layout.Valid) (base : Word) (n : Nat) (room : n < bottom) :
    Block c o (initial o.layout) (beginAt base n) [] [] [] (contents (scratch base o.environment n)) := by
  induction n with
  | zero =>
      have valid : (Language.Variable.mapPreimage base).all (feasible o.layout 0) = true := by
        simp [Language.Variable.mapPreimage,readIndex,feasible,Emit.supported,present,Signal.depth,bottom]
      exact Emit.record k.toSchedule ok (a:=[]) (Language.Variable.mapPreimage base)
        (by change 0+2 ≤ 2048;decide) valid
  | succ n ih =>
      let x := scratch base o.environment n
      let addr := Signal.literal (cell base (Tape.args o.environment.input) (n+1))
      have hi := Nat.lt_of_succ_lt room
      have a := (ih hi).join (takeHash k base n hi)
      have b := a.join (storeHead k x.1 x.2 addr true (by decide))
      have d := b.join (param k (n+1) room [x.1,addr])
      exact d.join (storeHead k x.1 addr _ false (by decide))

omit k
open MapEmit (physical)
def build (base : Word) (n : Nat) (t : Tree) : Artifact :=
   let root := beginAt base n
   let body := physical t root.bytes.length false
   ⟨root.join body.piece,body.fits⟩

theorem execution (toll : Keyed.Tariff c) {t : Tree} (base : Word) (n : Nat) (room : n < bottom)
    (fit : (build base n t).fits = true) (bound : (build base n t).piece.bytes.length ≤ 24576)
    (state : Journal) (e : Env) (fuel g : Nat)
    (enough : (build base n t).piece.steps ≤ fuel) (funded : (build base n t).piece.gas ≤ g) :
    let w := cell base (Tape.args e.input) (n+1)
    ∃ r, run fuel c state {environment:=e,code:=(build base n t).piece.bytes,gas:=g} = .ok r ∧
      More (budget (build base n t).piece) g r (Keyed.layout w) state e.address
      (t.eval (atEntry (Keyed.layout w) state e)) := by
  intro w
  let o : Start := ⟨Keyed.layout w,state,{environment:=e,code:=[],gas:=0}⟩
  have h : Scope o (scratch base e n) w := ⟨rfl,derived o base n room⟩
  let m := (physical t (beginAt base n).bytes.length false).piece
  have hi : (beginAt base n).bytes.length + m.bytes.length ≤ 24576 := by
    rw [←List.length_append]
    exact bound
  have step := compileTree toll h t (beginAt base n).bytes.length false hi fit
     (beginAt base n).bytes [] rfl (prefixAligned base n)
  rw [List.append_nil] at step
  have run0 := init toll h.valid base n room [] m.bytes _ step
  exact run0 state (entered h.valid e state) fuel g enough funded
end

end MultiEmit
end LedgerVM

end
