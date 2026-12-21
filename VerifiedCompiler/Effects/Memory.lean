import VerifiedCompiler.Effects.Machine

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

/-! General overwrite and read of a word inside already expanded
    memory. Bytes on *both* sides of the interval are preserved. -/

theorem middleCopy (before after old fresh : Bytes) (size : old.length = fresh.length) :
    writeBytes (before++old++after) before.length fresh = before++fresh++after := by
  apply List.ext_getElem
  · simp [size]
  intro i hi hj
  simp only [Execution.writeBytes,List.getElem_mapIdx]
  by_cases lt : i < before.length
  · simp [List.getElem_append_left,lt,Nat.not_le_of_lt lt,
            ]
  have low := Nat.le_of_not_gt lt
  by_cases inside : i-before.length < fresh.length
  · have bound : i < (before++fresh).length := by simp;omega
    simp [low,show i < before.length + fresh.length by omega,List.getElem_append_left inside,
       List.getElem?_eq_getElem inside]
  have bound : (before++fresh).length ≤ i := by simp;omega
  have bound' : (before++old).length ≤ i := by simp;omega
  simp only [ite_eq_right (show ¬(before.length ≤ i ∧ i < before.length + fresh.length) by omega),
    List.getElem_append_right bound,List.getElem_append_right bound',List.length_append,size]

theorem middle (a rest : List Word) (x y : Word) :
    writeBytes (flatten (a++x::rest)) (32*a.length) (wordBytes y) = flatten (a++y::rest) := by
   have h := middleCopy (flatten a) (flatten rest) (wordBytes x) (wordBytes y) (by simp)
   rw [byteCount] at h
   simpa only [flatten,List.flatMap_append,List.flatMap_cons,List.append_assoc] using h

theorem ptr (n : Nat) (cap : n < 2048) : (pointer n).toNat = 32*n := by
   simp [pointer,Tape.writeAt,Series.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 32*n < 2^256 by omega)]

variable {c : Config} (k : Schedule c)
include k

theorem replace (j : Journal) (f : Frame) (a b : Bytes) (g : Nat)
    (xs ys : List Word) (s : List Word) (old x : Word)
    (fit : s.length+2 ≤ 1024) (limit : (xs++old::ys).length ≤ 2048) :
    instruction c j (place (stamped f (xs++old::ys)) a (0x52::b)
      (pointer xs.length::x::s) (g+3)) =
      .ok (.next j (place (stamped f (xs++x::ys)) (a++[0x52]) b s g)) := by
  rw [headStep k.toBook j _ a b _ (g+3) 0x52 _ _ _ k.ms (by simp) (by simp;omega)]
  let u := place (stamped f (xs++old::ys)) a (0x52::b) (pointer xs.length::x::s) (g+3)
  change (withMemory j u 3 (pointer xs.length).toNat 32 fun q => SolarTV.EVM.State.next j
    {q with memory:=writeBytes q.memory (pointer xs.length).toNat (wordBytes x)} s) = _
  simp only [List.length_append,List.length_cons] at limit
  rw [ptr _ (by omega)]
  have n : u.memory.length = 32*(xs++old::ys).length := byteCount _
  have same : requiredWords u.memory (32*xs.length) 32 = memoryWords u.memory := by
    simp [requiredWords,memoryWords,n];omega
  have charge : 3+memoryCharge u.memory (32*xs.length) 32 = 3 := by
    rw [memoryCharge,same,Nat.sub_self]
  have add : expand u.memory (32*xs.length) 32 = .ok (flatten (xs++old::ys)) := by
    simp [expand,same,memoryWords,n,show ¬32*(xs.length+(ys.length+1)) > 65536 by omega]
    rfl
  simp only [withMemory,charge,show ¬ u.gas < 3 by change ¬g+3<3;omega,
    ↓reduceIte,add,Bind.bind,Except.bind,middle]
  simp [u,place,SolarTV.EVM.State.next,stamped]
theorem buffer {o : Start} {s : Registers} {z : Chart}
    (pre post : Bytes) (xs ys stk : Stack) (old v : Signal)
    (room : stk.length+2 ≤ 1024) (bound : (xs++old::ys).length ≤ 2048)
    (tail : RunsAt c o ((⟨pre,post,stk,xs++v::ys⟩ : Site).after 0x52 []) s z) :
    RunsAt c o ((⟨pre,post,stk,xs++old::ys⟩ : Site).onOp 0x52
       [.literal (pointer xs.length),v]) s (z.next 3) := by
  apply LedgerVM.advance (edge:=⟨_,3⟩) _ tail
  intro j gas
  refine .cons ?_ .nil
  let α := fun (x : Signal) => (substReg o.pin x).eval (image o.environment)
  have step := replace k j o.frame pre post gas (xs.map α) (ys.map α) (stk.map α)
    (α old) (α v) (by simpa using room) (by simpa using bound)
  rw [List.length_map] at step
  simpa only [edgeAt,stamped,Site.onOp,Site.after,Machine.frame,Cursor.frame,Machine.memory,
     setEnv,cur,List.cons_append,List.nil_append,useStack,showAt,List.map_append,
     List.map_cons,List.map_nil,List.map_map,Function.comp_def,substReg,Signal.eval,
     Start.environment,α] using! step
omit k

theorem peek (xs ys : List Word) (w : Word) :
  readWord (flatten (xs++w::ys)) (32*xs.length) = w := by
    simpa only [flatten,List.flatMap_cons,List.flatMap_append] using
      Flex.afterPrefix (flatten xs) w (flatten ys) _ (byteCount xs)

theorem readAtWord (fee : Fees c) (j : Journal) (f : Frame) (a b : Bytes) (g : Nat)
    (xs ys : List Word) (s : List Word) (old : Word)
    (fit : s.length+1 ≤ 1024) (limit : (xs++old::ys).length ≤ 2048) :
    instruction c j (place (stamped f (xs++old::ys)) a (0x51::b)
      (pointer xs.length::s) (g+3)) =
      .ok (.next j (place (stamped f (xs++old::ys)) (a++[0x51]) b (old::s) g)) := by
  rw [headStep fee.toBook j _ a b _ (g+3) 0x51 _ _ _ fee.memRead (by simp) (by simp;omega)]
  let u := place (stamped f (xs++old::ys)) a (0x51::b) (pointer xs.length::s) (g+3)
  change (withMemory j u 3 (pointer xs.length).toNat 32 fun q => SolarTV.EVM.State.next j
    q (readWord q.memory (pointer xs.length).toNat::s)) = _
  simp only [List.length_append,List.length_cons] at limit
  rw [ptr _ (by omega)]
  have n : u.memory.length = 32*(xs++old::ys).length := byteCount _
  have same : requiredWords u.memory (32*xs.length) 32 = memoryWords u.memory := by
    simp [requiredWords,memoryWords,n];omega
  have charge : 3+memoryCharge u.memory (32*xs.length) 32 = 3 := by
    rw [memoryCharge,same,Nat.sub_self]
  have add : expand u.memory (32*xs.length) 32 = .ok (flatten (xs++old::ys)) := by
    simp [expand,same,memoryWords,n,show ¬32*(xs.length+(ys.length+1)) > 65536 by omega]
    rfl
  simp only [withMemory,charge,show ¬ u.gas < 3 by change ¬g+3<3;omega,
    ↓reduceIte,add,Bind.bind,Except.bind,peek]
  simp [u,place,SolarTV.EVM.State.next,stamped]
theorem inspectWord (price : Fees c) {o : Start} {s : Registers} {z : Chart}
    (pre post : Bytes) (xs ys stk : Stack) (old : Signal)
    (room : stk.length+1 ≤ 1024) (bound : (xs++old::ys).length ≤ 2048)
    (tail : RunsAt c o ((⟨pre,post,stk,xs++old::ys⟩ : Site).after 0x51 [old]) s z) :
    RunsAt c o ((⟨pre,post,stk,xs++old::ys⟩ : Site).onOp 0x51
       [.literal (pointer xs.length)]) s (z.next 3) := by
  apply LedgerVM.advance (edge:=⟨_,3⟩) _ tail
  intro j gas
  refine .cons ?_ .nil
  let α := fun (x : Signal) => (substReg o.pin x).eval (image o.environment)
  have step := readAtWord price j o.frame pre post gas (xs.map α) (ys.map α) (stk.map α)
    (α old) (by simpa using room) (by simpa using bound)
  rw [List.length_map] at step
  simpa only [edgeAt,stamped,Site.onOp,Site.after,Machine.frame,Cursor.frame,Machine.memory,
     setEnv,cur,List.cons_append,List.nil_append,useStack,showAt,List.map_append,
     List.map_cons,List.map_nil,List.map_map,Function.comp_def,substReg,Signal.eval,
     Start.environment,α] using! step
section
variable {o : Start} {a : Input} {s : Store Word} {t : Trace}

def atMem (front back : Bytes) (stk data : Stack) : Site := ⟨front,back,stk,data⟩

theorem edited (price : Fees c) {pre post : Bytes} {xs ys stk : Stack} {old v : Signal}
    (room : stk.length+2 ≤ 1024) (bound : (xs++old::ys).length ≤ 2048)
    (tail : Models c o a ((atMem pre post stk (xs++v::ys)).after 0x52 []) s t) :
    Models c o a ((atMem pre post stk (xs++old::ys)).onOp 0x52
       [.literal (pointer xs.length),v]) s (t.add 3) := by
  intro fields
  obtain ⟨z,hz,y,r⟩ := tail fields
  refine ⟨z.next 3,congrArg (Budget.next 3) hz,y,?_⟩
  let u := substReg a
  simp only [setEnv,cur,useStack,atMem,Site.after,List.nil_append,List.map_append,
     List.map_cons] at r
  have seg := buffer price.toSchedule (o:=o) (s:=frozenState s) (z:=z)
     pre post (xs.map u) (ys.map u) (stk.map u) (u old) (u v) (by simpa using room)
     (by simpa using bound) r
  rw [List.length_map] at seg
  simpa only [setEnv,cur,useStack,atMem,Site.onOp,List.cons_append,
     List.nil_append,List.map_append,List.map_cons,List.map_nil,substReg,u] using seg

theorem inspected (price : Fees c) {pre post : Bytes} {xs ys stk : Stack} {old : Signal}
    (room : stk.length+1 ≤ 1024) (bound : (xs++old::ys).length ≤ 2048)
    (tail : Models c o a ((atMem pre post stk (xs++old::ys)).after 0x51 [old]) s t) :
    Models c o a ((atMem pre post stk (xs++old::ys)).onOp 0x51
       [.literal (pointer xs.length)]) s (t.add 3) := by
  intro fields
  obtain ⟨z,hz,y,r⟩ := tail fields
  refine ⟨z.next 3,congrArg (Budget.next 3) hz,y,?_⟩
  let u := substReg a
  simp only [setEnv,cur,useStack,atMem,Site.after,List.cons_append,List.nil_append,
     List.map_append,List.map_cons] at r
  have seg := inspectWord price (o:=o) (s:=frozenState s) (z:=z)
     pre post (xs.map u) (ys.map u) (stk.map u) (u old) (by simpa using room)
     (by simpa using bound) r
  rw [List.length_map] at seg
  simpa only [setEnv,cur,useStack,atMem,Site.onOp,List.cons_append,
     List.nil_append,List.map_append,List.map_cons,List.map_nil,substReg,u] using seg
end
structure Cut where
  front : Stack
  word : Signal
  back : Stack

def slice (offset : Word) (xs : Stack) : Option Cut := do
  let i := offset.toNat / 32
  let v::tail := xs.drop i | none
  let kept := xs.take i
  guard (offset = pointer kept.length ∧ xs.length ≤ 2048)
  return ⟨kept,v,tail⟩

theorem windowAt {i s m} (ok : slice i s = some m) :
    s = m.front ++ m.word :: m.back ∧ i = pointer m.front.length ∧ s.length ≤ 2048 := by
   simp only [slice,guard,Option.bind_eq_bind,Option.pure_def] at ok
   split at ok
   next v tail h =>
     split at ok
     next condition =>
       cases ok
       exact ⟨(List.take_append_drop (i.toNat/32) s).symm.trans (by rw [h]),condition⟩
     cases ok
   cases ok
def reuse (loop : WalkStep) (m : Machine) : Option Trace := do
   let op::tail := m.atPC.post | none
   let .literal i::rest := m.atPC.stk | none
   let a ← slice i m.output
   if op = 0x52 then
     let x::ys := rest | none
     guard (ys.length+2 ≤ 1024)
     let p := atMem m.atPC.pre tail ys (a.front++x::a.back)
     return (← loop (p.after 0x52 [])).add 3
   guard (op = 0x51 ∧ rest.length+1 ≤ 1024)
   let p := atMem m.atPC.pre tail rest m.output
   return (← loop (p.after 0x51 [a.word])).add 3

theorem reuseLaw (price : Fees c) {m : Machine} {loop : WalkStep}
   {t : Trace} {o : Start} {s : Store Word} {a : Input}
   (ih : ∀ {u v}, loop u = some v → Models c o a u s v)
   (hit : reuse loop m = some t) : Models c o a m s t := by
   obtain ⟨⟨pre,_|⟨op,post⟩,stk⟩,out⟩ := m
   · cases hit
   simp only [reuse,Option.bind_eq_bind,guard,Option.pure_def] at hit
   split at hit
   next _ i rest =>
     obtain ⟨q,ok,passed⟩ := Option.bind_eq_some_iff.mp hit
     obtain ⟨front,word,back⟩ := q
     obtain ⟨rfl,rfl,valid⟩ := windowAt ok
     split at passed
     next isStore =>
       subst op
       split at passed
       next x xs =>
         split at passed
         next available =>
           simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at passed
           obtain ⟨r,step,rfl⟩ := passed
           exact edited price available valid (ih step)
         cases passed
       cases passed
     next =>
       split at passed
       next validOp =>
         obtain ⟨rfl,room⟩ := validOp
         simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at passed
         obtain ⟨r,step,rfl⟩ := passed
         exact inspected price room valid (ih step)
       cases passed
   cases hit
end EffectTree
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

/-! Aligned accesses beyond the current high-water mark.
    The data and the meter are both extended. An intervening gap must
    be filled with zero bytes; old memory is never reset. -/

def expandPrice (n i : Nat) := 3 + (memoryCost (i+1) - memoryCost n)

def pad (m : List Word) (i : Nat) : List Word := m ++ List.replicate (i-m.length) 0

theorem flatZeros (n : Nat) : flatten (List.replicate n 0) = List.replicate (32*n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change wordBytes 0 ++ flatten (List.replicate n 0) = _
    rw [ih,show wordBytes 0 = List.replicate 32 0 by decide +kernel,
      List.replicate_append_replicate]
    congr 1
    omega

theorem padding (m : List Word) {i : Nat} (hi : m.length ≤ i) :
    (pad m i).length = i := by simp [pad,hi]

theorem nextWords (m : List Word) {i : Nat} (hi : m.length ≤ i) :
    requiredWords (flatten m) (32*i) 32 = i+1 := by
  simp [requiredWords,memoryWords,byteCount];omega

theorem expandCost (m : List Word) {i : Nat} (hi : m.length ≤ i) :
    3+memoryCharge (flatten m) (32*i) 32 = expandPrice m.length i := by
  simp [memoryCharge,nextWords m hi,memoryWords,byteCount,expandPrice]

theorem paddedMemory (m : List Word) {i : Nat} (hi : m.length ≤ i) (cap : i < 2048) :
    expand (flatten m) (32*i) 32 = .ok (flatten (pad m i) ++ List.replicate 32 0) := by
  rw [expand,nextWords m hi]
  simp only [show ¬32*(i+1)>65536 by omega, ↓reduceIte,byteCount]
  have flat : flatten (pad m i) = flatten m ++ flatten (List.replicate (i-m.length) 0) :=
     List.flatMap_append
  rw [flat,flatZeros,List.append_assoc,List.replicate_append_replicate]
  rw [show 32*(i+1)-32*m.length = 32*(i-m.length)+32 by omega]

theorem afterWrite (m : List Word) {i : Nat} (hi : m.length ≤ i) (v : Word) :
   writeBytes (flatten (pad m i) ++ List.replicate 32 0) (32*i) (wordBytes v) =
      flatten (pad m i ++ [v]) := by
  have same := Series.tailCopy (flatten (pad m i)) (List.replicate 32 0) (wordBytes v) (by simp)
  rw [byteCount,padding m hi] at same
  simpa only [flatten,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using same
variable {c : Config}

theorem setExpanded (k : Schedule c) (j : Journal) (f : Frame) (a b : Bytes) (g : Nat)
    (m s : List Word) (x : Word) {i : Nat}
    (fit : s.length+2 ≤ 1024) (hi : m.length ≤ i) (limit : i < 2048) :
    instruction c j (place (stamped f m) a (0x52::b)
      (pointer i::x::s) (g+expandPrice m.length i)) =
      .ok (.next j (place (stamped f (pad m i ++ [x])) (a++[0x52]) b s g)) := by
  rw [headStep k.toBook j _ a b _ _ 0x52 _ _ _ k.ms (by simp) (by simp;omega)]
  let u := place (stamped f m) a (0x52::b) (pointer i::x::s) (g+expandPrice m.length i)
  change (withMemory j u 3 (pointer i).toNat 32 fun q => SolarTV.EVM.State.next j
    {q with memory:=writeBytes q.memory (pointer i).toNat (wordBytes x)} s) = _
  rw [ptr i limit]
  have charge : 3+memoryCharge u.memory (32*i) 32 = expandPrice m.length i := expandCost m hi
  have add : expand u.memory (32*i) 32 =
      .ok (flatten (pad m i) ++ List.replicate 32 0) := paddedMemory m hi limit
  simp only [withMemory,charge,show ¬ u.gas < expandPrice m.length i by change ¬g+expandPrice m.length i < expandPrice m.length i;omega,
    ↓reduceIte,add,Bind.bind,Except.bind,afterWrite m hi]
  simp [u,place,SolarTV.EVM.State.next,stamped]

theorem getExpanded (k : Fees c) (j : Journal) (f : Frame) (a b : Bytes) (g : Nat)
    (m s : List Word) {i : Nat}
    (fit : s.length+1 ≤ 1024) (hi : m.length ≤ i) (limit : i < 2048) :
    instruction c j (place (stamped f m) a (0x51::b)
      (pointer i::s) (g+expandPrice m.length i)) =
      .ok (.next j (place (stamped f (pad m i ++ [0])) (a++[0x51]) b (0::s) g)) := by
  rw [headStep k.toBook j _ a b _ _ 0x51 _ _ _ k.memRead (by simp) (by simp;omega)]
  let u := place (stamped f m) a (0x51::b) (pointer i::s) (g+expandPrice m.length i)
  change (withMemory j u 3 (pointer i).toNat 32 fun q => SolarTV.EVM.State.next j
    q (readWord q.memory (pointer i).toNat::s)) = _
  rw [ptr i limit]
  have charge : 3+memoryCharge u.memory (32*i) 32 = expandPrice m.length i := expandCost m hi
  have add : expand u.memory (32*i) 32 =
      .ok (flatten (pad m i) ++ List.replicate 32 0) := paddedMemory m hi limit
  have read : readWord (flatten (pad m i) ++ List.replicate 32 0) (32*i) = 0 := by
    have x := peek (pad m i) [] 0
    simpa only [padding m hi,flatten,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
       List.append_nil,show wordBytes 0 = List.replicate 32 0 by decide +kernel] using x
  simp only [withMemory,charge,show ¬ u.gas < expandPrice m.length i by change ¬g+expandPrice m.length i < expandPrice m.length i;omega,
    ↓reduceIte,add,Bind.bind,Except.bind,read]
  simp [u,place,SolarTV.EVM.State.next,stamped,flatten]
  decide +kernel
def gap (xs : Stack) (i : Nat) := xs ++ List.replicate (i-xs.length) (.literal 0 : Signal)

theorem gapLaw (f : Signal → Word) (zero : f (.literal 0) = 0) (xs : Stack) (i : Nat) :
  (gap xs i).map f = pad (xs.map f) i := by
  simp only [pad,gap,List.length_map,List.map_append,List.map_replicate,zero]

variable {o : Start} {s : Store Word} {t : Trace} {a : Input}

theorem paddedStore (k : Fees c) {pre post : Bytes} {xs stk : Stack} {v : Signal} {i : Nat}
    (room : stk.length+2 ≤ 1024) (hi : xs.length ≤ i) (limit : i < 2048)
    (tail : Models c o a ((atMem pre post stk (gap xs i ++ [v])).after 0x52 []) s t) :
    Models c o a ((atMem pre post stk xs).onOp 0x52
       [.literal (pointer i),v]) s (t.add (expandPrice xs.length i)) := by
  intro fields
  obtain ⟨z,hz,y,r⟩ := tail fields
  refine ⟨z.next (expandPrice xs.length i),congrArg (Budget.next _) hz,y,?_⟩
  apply LedgerVM.advance (edge:=⟨_,expandPrice xs.length i⟩) _ r
  intro j gas
  refine .cons ?_ .nil
  let α := fun (x : Signal) => x.eval (input a o.environment)
  have step := setExpanded k.toSchedule j o.frame pre post gas (xs.map α) (stk.map α)
    (α v) (by simpa using room) (by simpa using hi) limit
  rw [List.length_map,←gapLaw α rfl] at step
  simpa only [atMem,edgeAt,stamped,Site.onOp,Site.after,Machine.frame,Cursor.frame,
     Machine.memory,pinned,setEnv,cur,List.cons_append,List.nil_append,useStack,showAt,
     List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,twice,substReg,
     Signal.eval,Start.environment,α,instanceOf] using! step
theorem paddedLoad (k : Fees c) {pre post : Bytes} {xs stk : Stack} {i : Nat}
    (room : stk.length+1 ≤ 1024) (hi : xs.length ≤ i) (limit : i < 2048)
    (tail : Models c o a ((atMem pre post stk (gap xs i ++ [.literal 0])).after 0x51 [.literal 0]) s t) :
    Models c o a ((atMem pre post stk xs).onOp 0x51
       [.literal (pointer i)]) s (t.add (expandPrice xs.length i)) := by
  intro fields
  obtain ⟨z,hz,y,r⟩ := tail fields
  refine ⟨z.next (expandPrice xs.length i),congrArg (Budget.next _) hz,y,?_⟩
  apply LedgerVM.advance (edge:=⟨_,expandPrice xs.length i⟩) _ r
  intro j gas
  refine .cons ?_ .nil
  let α := fun (x : Signal) => x.eval (input a o.environment)
  have step := getExpanded k j o.frame pre post gas (xs.map α) (stk.map α)
    (by simpa using room) (by simpa using hi) limit
  rw [List.length_map,←gapLaw α rfl] at step
  simpa only [atMem,edgeAt,stamped,Site.onOp,Site.after,Machine.frame,Cursor.frame,
     Machine.memory,pinned,setEnv,cur,List.cons_append,List.nil_append,useStack,showAt,
     List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,twice,substReg,
     Signal.eval,Start.environment,α,instanceOf] using! step
def extend (loop : WalkStep) (m : Machine) : Option Trace := do
   let op::tail := m.atPC.post | none
   let .literal offset::rest := m.atPC.stk | none
   let i := offset.toNat/32
   let xs := m.output
   guard (offset = pointer i ∧ xs.length ≤ i ∧ i < 2048)
   let price := expandPrice xs.length i
   if op = 0x52 then
     let x::ys := rest | none
     guard (ys.length+2 ≤ 1024)
     let p := atMem m.atPC.pre tail ys (gap xs i ++ [x])
     return (← loop (p.after 0x52 [])).add price
   guard (op = 0x51 ∧ rest.length+1 ≤ 1024)
   let p := atMem m.atPC.pre tail rest (gap xs i ++ [.literal 0])
   return (← loop (p.after 0x51 [.literal 0])).add price

theorem expanded (price : Fees c) {m : Machine} {loop : WalkStep}
   (ih : ∀ {u v}, loop u = some v → Models c o a u s v)
   (hit : extend loop m = some t) : Models c o a m s t := by
   obtain ⟨⟨pre,_|⟨op,post⟩,stk⟩,out⟩ := m
   · cases hit
   simp only [extend,Option.bind_eq_bind,guard,Option.pure_def] at hit
   split at hit
   next _ off rest =>
     split at hit
     next ok =>
       generalize off.toNat / 32 = i at hit ok
       obtain ⟨rfl,hi,limit⟩ := ok
       simp only [Option.bind_some] at hit
       split at hit
       next isStore =>
         subst op
         split at hit
         next x xs =>
           split at hit
           next available =>
             simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at hit
             obtain ⟨r,step,rfl⟩ := hit
             exact paddedStore price available hi limit (ih step)
           cases hit
         cases hit
       next =>
         split at hit
         next validOp =>
           obtain ⟨rfl,room⟩ := validOp
           simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at hit
           obtain ⟨r,step,rfl⟩ := hit
           exact paddedLoad price room hi limit (ih step)
         cases hit
     cases hit
   cases hit
/-! This partition is checked against the actual offset, length
    and *complete* memory, not just a prefix selected by a prover. -/

theorem readSlice (a b d : List Word) :
    readBytes (flatten (a++b++d)) (32*a.length) (32*b.length) = flatten b := by
   have ra := byteCount a
   have rb := byteCount b
   have shaped : flatten (a++b++d) = flatten a ++ (flatten b ++ flatten d) := by
      simp only [flatten,List.flatMap_append,List.append_assoc]
   rw [shaped,←ra,←rb]
   refine List.ext_getElem (by simp [readBytes]) ?_
   intro i hi hj
   simp only [Execution.readBytes,List.getElem_map,List.getElem_range,
      List.getElem?_append_right (Nat.le_add_right (flatten a).length i),Nat.add_sub_cancel_left,
      List.getElem?_append_left hj,List.getElem?_eq_getElem hj,Option.getD_some]

theorem keepWindow {m : List Byte} {i n l : Nat} (len : m.length = 32*l)
    (cap : l ≤ 2048) (bounds : i+n ≤ 32*l) :
    requiredWords m i n = memoryWords m ∧ expand m i n = .ok m := by
   have same : requiredWords m i n = memoryWords m := by
      simp [requiredWords,memoryWords,len]
      omega
   refine ⟨same,?_⟩
   simp [expand,same,memoryWords,len,show ¬32*l > 65536 by omega]

theorem pointerSize (n : Nat) (cap : n ≤ 2048) : (pointer n).toNat = 32*n := by
   simp [pointer,Tape.writeAt,Series.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 32*n < 2^256 by omega)]
structure Span where
  before : Stack
  inside : Stack
  after : Stack

def cover (start size : Word) (memory : Stack) : Option Span := do
  let n := start.toNat/32
  let m := size.toNat/32
  let a := memory.take n
  let b := (memory.drop n).take m
  guard (start = pointer a.length ∧ size = pointer b.length ∧ memory.length ≤ 2048)
  return ⟨a,b,(memory.drop n).drop m⟩

theorem covered {i n v p} (ok : cover i n v = some p) :
    v = p.before ++ p.inside ++ p.after ∧
    i = pointer p.before.length ∧ n = pointer p.inside.length ∧ v.length ≤ 2048 := by
  simp only [cover,guard,Option.bind_eq_bind,Option.pure_def] at ok
  split at ok
  next h =>
    cases ok
    exact ⟨by rw [List.append_assoc,List.take_append_drop,List.take_append_drop],h⟩
  cases ok
end EffectTree
end LedgerVM

end
