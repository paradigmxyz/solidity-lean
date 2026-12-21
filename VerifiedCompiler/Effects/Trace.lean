import VerifiedCompiler.Effects.Memory

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

open Gate
open Keyed (hashInfo)
variable {c : Config} (k : Keyed.Tariff c)
include k

theorem hashWindow (j : Journal) (f : Frame) (a b : Bytes) (s lo xs hi : List Word)
    (g : Nat) (room : s.length+2 ≤ 1024) (bound : (lo++xs++hi).length ≤ 2048) :
    instruction c j (place (stamped f (lo++xs++hi)) a (0x20::b)
      (pointer lo.length::pointer xs.length::s) (g+(30+6*xs.length))) =
      .ok (.next j (place (stamped f (lo++xs++hi)) (a++[0x20]) b (Keccak.hash (flatten xs)::s) g)) := by
  let u := place (stamped f (lo++xs++hi)) a (0x20::b) (pointer lo.length::pointer xs.length::s) (g+(30+6*xs.length))
  have hd : instruction c j u = decodeHead c j u 0x20 hashInfo := by
    have atpc : (a++(0x20::b))[a.length]? = some 0x20 := by simp
    have within : ¬a.length ≥ (a++(0x20::b)).length := by simp
    have old : c.fork.atLeast .amsterdam = false := by rw [k.fork]; rfl
    rw [onByte]
    simp only [u,place,within,↓reduceIte,atpc,Option.getD_some,
        show (0x20:Byte).toNat = 32 by decide,k.hash]
    rw [splitDecoder]
    simp only [hashInfo,List.length_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      old,Bool.false_and]
    apply ite_eq_right
    intro h
    rw [Bool.or_eq_true] at h
    rcases h with h|h <;> have := of_decide_eq_true h <;> omega
  rw [hd]
  change (withMemory j u (30+6*(((pointer xs.length).toNat+31)/32)) (pointer lo.length).toNat
    (pointer xs.length).toNat fun q => SolarTV.EVM.State.next j q
      (Keccak.hash (readBytes q.memory (pointer lo.length).toNat (pointer xs.length).toNat)::s)) = _
  simp only [List.length_append] at bound
  rw [pointerSize lo.length (by omega),pointerSize xs.length (by omega)]
  have len : u.memory.length = 32*(lo++xs++hi).length := byteCount _
  obtain ⟨same,add⟩ := keepWindow (i:=32*lo.length) (n:=32*xs.length) len
     (by simpa only [List.length_append] using bound) (by simp;omega)
  have gas : ¬u.gas < 30+6*xs.length := by simp [u,place]
  have yes : readBytes u.memory (32*lo.length) (32*xs.length) = flatten xs := readSlice lo xs hi
  simp only [withMemory,show (32*xs.length+31)/32 = xs.length by omega,memoryCharge,
      same,Nat.sub_self,Nat.add_zero,gas,↓reduceIte,add,Bind.bind,Except.bind,yes]
  simp [u,place,SolarTV.EVM.State.next,stamped]
omit k
open Keyed (Tariff)

variable {o : Start} {a : Input} {s : Store Word} {t : Trace}

theorem scanned (fee : Tariff c) {r : Name} {pre post : Bytes}
    {stk lo xs hi : Stack}
    (room : Room (atMem pre post stk (lo++xs++hi)) r = true)
    (fit : stk.length+2 ≤ 1024) (cap : (lo++xs++hi).length ≤ 2048)
    (tail : Models c o (bind a r (hash xs a o.environment))
       ((atMem pre post stk (lo++xs++hi)).after 0x20 [.arg r]) s t) :
    Models c o a ((atMem pre post stk (lo++xs++hi)).onOp 0x20
      [.literal (pointer lo.length),.literal (pointer xs.length)]) s (t.digest xs r) := by
  intro seen
  obtain ⟨z,hz,y,go⟩ := tail seen
  rw [renew room] at go
  refine ⟨z.next (30+6*xs.length),congrArg (Budget.next (30+6*xs.length)) hz,y,?_⟩
  apply LedgerVM.advance (edge:=⟨_,30+6*xs.length⟩) _ go
  intro j gas
  refine .cons ?_ .nil
  let α := fun (x : Signal) => x.eval (input a o.environment)
  have st := hashWindow fee j o.frame pre post (stk.map α) (lo.map α) (xs.map α) (hi.map α)
    gas (by simpa using fit) (by simpa using cap)
  simpa only [atMem,here,edgeAt,stamped,Site.onOp,Site.after,Machine.frame,Cursor.frame,
     Machine.memory,pinned,setEnv,cur,List.cons_append,List.nil_append,useStack,showAt,
     List.map_append,List.map_cons,List.map_nil,List.length_map,List.map_map,
     Function.comp_def,twice,substReg,Signal.eval,Start.environment,α,instanceOf,hash] using! st

theorem resultStep (fee : Fees c) (j : Journal) (f : Frame) (a b : Bytes)
   (s lo xs hi : List Word) (g : Nat)
   (cap : (lo++xs++hi).length ≤ 2048) (room : s.length+2 ≤ 1024) :
    instruction c j (place (stamped f (lo++xs++hi)) a (0xf3::b)
      (pointer lo.length::pointer xs.length::s) g) =
      .ok (.done ⟨.success,flatten xs,j,g,0⟩) := by
  rw [headStep fee.toBook j _ a b _ _ 0xf3 _ _ _ fee.rt (by simp) (by simp;omega)]
  let u := place (stamped f (lo++xs++hi)) a (0xf3::b)
      (pointer lo.length::pointer xs.length::s) g
  change (withMemory j u 0 (pointer lo.length).toNat (pointer xs.length).toNat fun q =>
    .ok (.done ⟨.success,readBytes q.memory (pointer lo.length).toNat
       (pointer xs.length).toNat,j,q.gas,0⟩)) = _
  have len : u.memory.length = 32*(lo++xs++hi).length := byteCount _
  obtain ⟨same,add⟩ := keepWindow (i:=32*lo.length) (n:=32*xs.length) len cap (by simp;omega)
  have yes : readBytes u.memory (32*lo.length) (32*xs.length) = flatten xs := readSlice lo xs hi
  simp only [List.length_append] at cap
  rw [pointerSize lo.length (by omega),pointerSize xs.length (by omega)]
  simp only [withMemory,memoryCharge,same,Nat.sub_self,Nat.zero_add,Nat.not_lt_zero,↓reduceIte,
        add,Bind.bind,Except.bind,yes,Nat.sub_zero]
  rfl

theorem rejectStep (fee : Fees c) (j : Journal) (f : Frame) (a b : Bytes)
   (s mem : List Word) (g : Nat)
   (cap : mem.length ≤ 2048) (room : s.length+2 ≤ 1024) :
    instruction c j (place (stamped f mem) a (0xfd::b) (0::0::s) g) =
      .ok (.done ⟨.reverted,[],j,g,0⟩) := by
  rw [headStep fee.toBook j _ a b _ _ 0xfd _ _ _ fee.rv (by simp) (by simp;omega)]
  let u := place (stamped f mem) a (0xfd::b) (0::0::s) g
  change (withMemory j u 0 0 0 fun q =>
    .ok (.done ⟨.reverted,readBytes q.memory 0 0,j,q.gas,0⟩)) = _
  have len : u.memory.length = 32*mem.length := byteCount _
  obtain ⟨same,add⟩ := keepWindow (i:=0) (n:=0) len cap (by omega)
  simp only [withMemory,memoryCharge,same,Nat.sub_self,Nat.zero_add,Nat.not_lt_zero,↓reduceIte,
        add,Bind.bind,Except.bind,Nat.sub_zero]
  rfl
def endWith (x : Exit) : Trace := ⟨.finish x,⟨0,1⟩⟩

theorem near {m : Machine} {x : Exit}
    (law : RunsAt c o (setEnv a m) (frozenState s)
       ⟨.halt (onExit o.layout (frozenState s) (retag a x)),⟨0,1⟩⟩) :
    Models c o a m s (endWith x) := by
   intro _
   refine ⟨_,rfl,?_,law⟩
   change (onExit _ _ (retag _ _)).outcome _ = _
   rw [packExit,fixedExit,concrete]
   rfl

theorem stopped (fee : Fees c) {p : Site} (room : p.remaining.length ≤ 1024) :
    Models c o a (p.onOp 0 []) s (endWith (.give [])) :=
  near (emptyReturn fee (p:=here a p) (by simpa only [here,preserveStack] using room))

theorem returned (fee : Fees c) {pre post : Bytes} {lo xs hi stk : Stack}
    (room : stk.length+2 ≤ 1024) (cap : (lo++xs++hi).length ≤ 2048) :
    Models c o a ((atMem pre post stk (lo++xs++hi)).onOp 0xf3
       [.literal (pointer lo.length),.literal (pointer xs.length)]) s (endWith (.give xs)) := by
  apply near
  intro j live n g hn _
  obtain _|n := n
  · cases hn
  let α := fun x => Signal.eval (input a o.environment) x
  have step := resultStep fee j o.frame pre post (stk.map α) (lo.map α)
      (xs.map α) (hi.map α) g (by simpa using cap) (by simpa using room)
  have hit : instruction c j (o.point (setEnv a ((atMem pre post stk (lo++xs++hi)).onOp 0xf3
         [.literal (pointer lo.length),.literal (pointer xs.length)])) g) =
       .ok (.done ⟨.success,flatten (xs.map α),j,g,0⟩) := by
     rw [Start.point,pinned]
     simpa only [atMem,Site.onOp,Machine.frame,Machine.memory,Cursor.frame,
        stamped,cur,setEnv,useStack,showAt,List.cons_append,List.nil_append,List.map_cons,List.length_map,
        List.map_map,List.map_append,Function.comp_def,Start.environment,substReg,Signal.eval,instanceOf,
        α] using! step
  refine ⟨_,run_done n hit,?_,live.survives,(Nat.le_refl _),(Nat.le_refl _),fun _ => (Nat.le_refl _),?_⟩
  · change _ = some ((onExit o.layout (frozenState s) (retag a (.give xs))).outcome o.args)
    rw [packExit,fixedExit,Start.args,←withJournal live]
    rfl
  intro h;contradiction
theorem rejected (fee : Fees c) {p : Site}
    (room : p.remaining.length+2 ≤ 1024) (cap : p.output.length ≤ 2048) :
    Models c o a (p.onOp 0xfd [.literal 0,.literal 0]) s (endWith .refuse) := by
  apply near
  intro j live n g hn _
  obtain _|n := n
  · cases hn
  let α := fun x => Signal.eval (input a o.environment) x
  have step := rejectStep fee j o.frame p.pre p.suffix (p.remaining.map α)
     (p.output.map α) g (by simpa using cap) (by simpa using room)
  have hit : instruction c j (o.point (setEnv a (p.onOp 0xfd [.literal 0,.literal 0])) g) =
       .ok (.done ⟨.reverted,[],j,g,0⟩) := by
     rw [Start.point,pinned]
     simpa only [Site.onOp,Machine.frame,Machine.memory,Cursor.frame,
        stamped,cur,setEnv,useStack,showAt,List.cons_append,List.nil_append,List.map_cons,
        List.map_map,Function.comp_def,Start.environment,substReg,Signal.eval,instanceOf,α] using! step
  refine ⟨_,run_done n hit,?_,live.survives,(Nat.le_refl _),(Nat.le_refl _),fun _ => (Nat.le_refl _),?_⟩
  · rfl
  intro h;contradiction

theorem reported (fee : Fees c) {p : Site} {x : Signal}
    (room : p.remaining.length+2 ≤ 1024)
    (data : p.output = [.literal magic,x]) :
    Models c o a (p.onOp 0xfd [.literal 28,.literal 36]) s (endWith (.panic x)) := by
   apply near
   exact Keyed.direct fee.toSchedule (here a p) (substReg a x)
      (by simpa only [here,preserveStack] using room) (by rw [here,data];rfl)
def done (m : Machine) : Option Trace := do
   let op::_ := m.atPC.post | none
   if op = 0 then
      guard (m.atPC.stk.length ≤ 1024)
      return endWith (.give [])
   let .literal i::.literal n::stk := m.atPC.stk | none
   guard (stk.length+2 ≤ 1024)
   if op = 0xf3 then
      let p ← cover i n m.output
      return endWith (.give p.inside)
   guard (op = 0xfd)
   if i = 0 ∧ n = 0 then
      guard (m.output.length ≤ 2048)
      return endWith .refuse
   let [.literal sig,v] := m.output | none
   guard (i = 28 ∧ n = 36 ∧ sig = magic)
   return endWith (.panic v)

theorem exitLaw (fee : Fees c) {m} (ok : done m = some t) : Models c o a m s t := by
  obtain ⟨⟨pre,_|⟨op,post⟩,stk⟩,out⟩ := m
  · cases ok
  simp only [done,guard,Option.bind_eq_bind,Option.pure_def] at ok
  split at ok
  next h =>
    subst op
    split at ok
    next room =>
      cases ok
      exact stopped fee (p:=⟨pre,post,stk,out⟩) room
    cases ok
  split at ok
  next _ i n tail =>
    split at ok
    next room =>
      simp only [Option.bind_some] at ok
      split at ok
      next h =>
        subst op
        obtain ⟨⟨lo,xs,hi⟩,entry,someEq⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨rfl,rfl,rfl,small⟩ := covered entry
        cases someEq
        exact returned fee room small
      split at ok
      next isAbort =>
        subst op
        simp only [Option.bind_some] at ok
        split at ok
        next small =>
          obtain ⟨rfl,rfl⟩ := small
          split at ok
          next length =>
            cases ok
            exact rejected fee (p:=⟨pre,post,tail,out⟩) room length
          cases ok
        split at ok
        next tag v =>
          split at ok
          next yes =>
            obtain ⟨rfl,rfl,rfl⟩ := yes
            cases ok
            exact reported fee (p:=⟨pre,post,tail,[.literal magic,v]⟩) room rfl
          cases ok
        cases ok
      cases ok
    cases ok
  cases ok
def digestAt (r : Name) (loop : WalkStep) (m : Machine) : Option Trace := do
  let 0x20::post := m.atPC.post | none
  let .literal i::.literal n::stk := m.atPC.stk | none
  let p := atMem m.atPC.pre post stk m.output
  guard (stk.length+2 ≤ 1024 ∧ Room p r = true)
  let part ← cover i n m.output
  return (← loop (p.after 0x20 [.arg r])).digest part.inside r

theorem digested (fee : Keyed.Tariff c) {m : Machine} {loop : WalkStep} {r : Name}
   (ih : ∀ {u v b}, loop u = some v → Models c o b u s v)
   (ok : digestAt r loop m = some t) : Models c o a m s t := by
  obtain ⟨⟨pre,post,stk⟩,ys⟩ := m
  simp only [digestAt,guard,Option.pure_def,Option.bind_eq_bind] at ok
  split at ok
  next tail =>
    split at ok
    next _ i n rest =>
      split at ok
      next ready =>
        obtain ⟨fit,room⟩ := ready
        simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at ok
        obtain ⟨⟨lo,xs,hi⟩,h,part,step,rfl⟩ := ok
        obtain ⟨rfl,rfl,rfl,small⟩ := covered h
        exact scanned fee room fit small (ih step)
      cases ok
    cases ok
  cases ok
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

/-! One instruction step is charged even for a dead store. At no
    point does the lifter consult the suggested source or any slot
    labels from the compiler. Residual jumps, bad bounds and clobbered
    virtual registers are rejection, never a successful trace. -/

def loadAt (r : Name) (side : Bool) (loop : WalkStep) (m : Machine) : Option Trace := do
  let op::tail := m.atPC.post | none
  let x::stk := m.atPC.stk | none
  let p := atMem m.atPC.pre tail stk m.output
  guard (op = readAt side ∧ Room p r = true ∧ stk.length < 1024)
  return (← loop (p.after op [.arg r])).observe side x r

def saveAt (side : Bool) (loop : WalkStep) (m : Machine) : Option Trace := do
  let op::tail := m.atPC.post | none
  let key::v::stk := m.atPC.stk | none
  let p := atMem m.atPC.pre tail stk m.output
  guard (op = storeAt side ∧ stk.length+2 ≤ 1024)
  return (← loop (p.after op [])).assign side key v

def Sound (c : Config) (o : Start) (f : WalkStep) :=
   ∀ {m t a s}, f m = some t → Models c o a m s t

variable {c : Config} (fee : Keyed.Tariff c) {o : Start} {loop : WalkStep}

include fee

theorem readLaw (r : Name) (bank : Bool) (ih : Sound c o loop) :
    Sound c o (loadAt r bank loop) := by
  rintro ⟨⟨pre,post,stk⟩,out⟩ z a s ok
  obtain _|⟨op,tail⟩ := post
  · cases ok
  obtain _|⟨x,rest⟩ := stk
  · cases ok
  simp only [loadAt,guard,Option.bind_eq_bind,Option.pure_def] at ok
  split at ok
  next good =>
    obtain ⟨rfl,room,fit⟩ := good
    simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨t,ht,rfl⟩ := ok
    exact loaded fee.toSchedule room fit (ih ht)
  cases ok

theorem writeLaw (bank : Bool) (ih : Sound c o loop) :
    Sound c o (saveAt bank loop) := by
  rintro ⟨⟨pre,post,stk⟩,out⟩ z a s ok
  obtain _|⟨op,tail⟩ := post
  · cases ok
  obtain _|⟨x,_|⟨v,rest⟩⟩ := stk
  · cases ok
  · cases ok
  simp only [saveAt,guard,Option.bind_eq_bind,Option.pure_def] at ok
  split at ok
  next good =>
    obtain ⟨rfl,fit⟩ := good
    simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨t,ht,rfl⟩ := ok
    exact written fee.toSchedule (p:=atMem pre tail rest out) (key:=x) (value:=v) fit (ih ht)
  cases ok

def jump (loop : WalkStep) (m : Machine) : Option Trace := do
   let f ← Locate.choice m.atPC
   choice loop m.output f

def register (j : Nat) : Name :=
  if h : bottom+j < 65536 then ⟨bottom+j,h⟩ else 0

def memory (loop : WalkStep) (m : Machine) : Option Trace :=
    reuse loop m <|> extend loop m

def special (j : Nat) (loop fresh : WalkStep) (m : Machine) : Option Trace :=
    let r := register j
    match m.atPC.post.head? with
    | some 0x54 => loadAt r false fresh m
    | some 0x55 => saveAt false loop m
    | some 0x5c => loadAt r true fresh m
    | some 0x5d => saveAt true loop m
    | some 0x20 => digestAt r fresh m
    | some 0x51 | some 0x52 => memory loop m
    | some 0x57 => jump loop m
    | _ => done m

theorem specialLaw {fresh : WalkStep} (j : Nat) (ih : Sound c o loop)
    (next : Sound c o fresh) : Sound c o (special j loop fresh) := by
   intro m t a s hit
   have mem : memory loop m = some t → Models c o a m s t := by
      unfold memory
      intro h
      cases good : reuse loop m with
      | some z =>
        rw [good] at h;cases h
        exact reuseLaw fee.toFees (fun p => ih p) good
      | none =>
        rw [good] at h
        exact expanded fee.toFees (fun p => ih p) h
   simp only [special] at hit
   split at hit
   · exact readLaw fee _ _ next hit
   · exact writeLaw fee _ ih hit
   · exact readLaw fee _ _ next hit
   · exact writeLaw fee _ ih hit
   · exact digested fee (fun p => next p) hit
   · exact mem hit
   · exact mem hit
   · obtain ⟨r,head,cut⟩ := Option.bind_eq_some_iff.mp hit
     exact divide fee.toSchedule head (fun p => ih p) cut
   exact exitLaw fee.toFees hit

def walk : Nat → Nat → WalkStep
  | 0,_,_ => none
  | n+1,j,m =>
    match recognized m with
    | some x => some ⟨.finish x,x.budget⟩
    | none =>
      match one m with
      | some e => (walk n j e.next).map (Trace.add e.gas)
      | none => special j (walk n j) (walk n (j+1)) m

theorem liftLaw (o : Start) (n j : Nat) : Sound c o (walk n j) := by
  induction n generalizing j with
  | zero => intro m t a s h;cases h
  | succ n ih =>
    intro m t a s h
    rw [walk] at h
    split at h
    next x ok =>
      cases h
      exact halted fee.toSchedule ok
    split at h
    next e ok =>
      obtain ⟨y,u,rfl⟩ := Option.map_eq_some_iff.mp h
      exact EffectTree.next fee.toSchedule ok (ih _ u)
    exact specialLaw fee j (ih j) (ih _) h
open Persistent (ready invoke)

/-! Observable statement independent of the symbolic language. Every
    storage and transient-storage word must match. The existential list
    is auxiliary evidence for the frame condition, not the projection
    used for comparing the final stores. -/

def ResultOK (w : Journal) (whereAt : Address) (code : Bytes)
    (g : Nat) (b : Budget) (out : Behavior) (r : Result) :=
   (∃ seen, Done seen w whereAt code g b out r) ∧
   field r.world whereAt = out.next (field w whereAt)

abbrev Program := Env → Store Word → Behavior

def Implements (c : Config) (code : Bytes) (bound : Budget) (y : Program) :=
   ∀ (w : Journal) (e : Env) n g, ready w e.address code →
    Adequate bound e n g → ∃ r,
       invoke c n g w e = .ok r ∧ ResultOK w e.address code g bound (y e (field w e.address)) r

def imageOf (code : Bytes) (steps : Nat) := walk steps 0 (Harvest.root code)
def Plan.invoke (p : Plan) : Program := fun e s => (p.eval e (fun _ => 0) s).outcome

set_option maxHeartbeats 100000 in
theorem sound {code steps t budget} (ok : imageOf code steps = some t)
    (limit : t.bound.Fits budget) : Implements c code budget t.plan.invoke := by
  intro w e n g live enough
  obtain ⟨_,work,gas⟩ := enough
  let s := field w e.address
  let a : Input := fun _ => 0
  let y := t.plan.eval e a s
  let o : Start := ⟨y.seen,w,{environment:=e,code:=[],gas:=0}⟩
  have yes := liftLaw fee o steps 0 (m:=Harvest.root code) (t:=t) (a:=a) (s:=s) ok
  obtain ⟨z,eq,obs,run0⟩ := yes (fun _ h => h)
  have fit : z.bound.Fits budget := eq.symm ▸ limit
  obtain ⟨r,hit,see,save,cost⟩ := run0 w (enter y.seen w e) n g
      (Nat.le_trans fit.2 work) (Nat.le_trans fit.1 gas)
  rw [obs] at see
  have bound : Done y.seen w e.address code g budget y.outcome (settled w r) :=
       settles live ⟨see,save,cost.grow fit⟩
  refine ⟨settled w r,?_,⟨_,bound⟩,bound.commitment live (localEffect t.plan e a s)⟩
  rw [invoke,live.1,SolarTV.EVM.State.execute]
  change run n c w {environment:=e,code:=code,gas:=g} = _ at hit
  rw [hit]
  rfl

omit fee in
theorem implements_congr {p q : Program} {code : Bytes} {b : Budget}
    (h : Implements c code b p)
    (same : ∀ e s, e.input.length < 2^256 → p e s = q e s) : Implements c code b q := by
   intro w e n g live enough
   rw [←same e _ enough.1]
   exact h w e n g live enough
omit fee
open Language.Timeline
open WordVM.Routes (Call)
open Persistent (atHome)

inductive Chain (m : Image) (d : Program) (a : Address) (c : Config) :
    Store Word → Journal → List Event → Prop where
  | done {s w} (live : ready w a m.target.code) (endState : field w a = s) :
       Chain m d a c s w []
  | split {s w tail} (live : ready w a m.target.code) (state : field w a = s)
      (remaining : Chain m d a c (reset s) (restart w) tail) :
       Chain m d a c s w (.newTransaction::tail)
  | call {s w tail} {q : Call} {r} (live : ready w a m.target.code) (state : field w a = s)
      (actual : invoke c q.fuel q.budget w (atHome q.env a) = .ok r)
      (matchCall : ResultOK w a m.target.code q.budget m.reserve
         (d (atHome q.env a) s) r)
      (remaining : Chain m d a c ((d (atHome q.env a) s).next s) r.world tail) :
       Chain m d a c s w (.call q::tail)

theorem traces {m : Image} {d c} (h : Implements c m.target.code m.reserve d)
    {a : Address} (ev : List Event)
    (enough : ∀ q ∈ ev, Allowed m.reserve q)
    (s : Store Word) (w : Journal) (live : ready w a m.target.code)
    (eq : field w a = s) : Chain m d a c s w ev := by
    induction ev generalizing s w with
    | nil => exact .done live eq
    | cons e es ih =>
        cases eq
        have budget := enough e List.mem_cons_self
        specialize ih (fun i mem => enough i (List.mem_cons_of_mem _ mem))
        cases e with
        | newTransaction =>
           exact .split live rfl (ih _ _ (Language.Timeline.unchanged live) (Language.Timeline.storage w a))
        | call q =>
           obtain ⟨r,hit,obs⟩ := h w (atHome q.env a) q.fuel q.budget live budget
           obtain ⟨_,frame⟩ := obs.1
           exact .call live rfl hit obs (ih _ _ frame.retained obs.2)

def Replay (m : Image) (d : Program) (c : Config) :=
    ∀ checkpoint a g (ev : List Event), (∀ q ∈ ev, Allowed m.reserve q) →
      let w := (m.target.deposit c checkpoint a g).world
      Chain m d a c (fun _ => 0) w ev

theorem deploys {m : Image} {d c} (h : Implements c m.target.code m.reserve d) : Replay m d c := by
   intro checkpoint a g ev enough
   obtain ⟨live,x,t⟩ := m.target.installed c checkpoint a g
   refine traces (m:=m) h ev enough _ _ live ?_
   funext i
   simp [field,Gate.readSlot,x,t,slotsRead]

def Boot (c : Config) (m : Image) (d : Program) : Prop :=
  let a := Found.sampleAddress
  let w := (Sealed.entry c m).world
  a ≠ 0 ∧
  executeCreation (run 10 c) c Found.initial Found.root none 0
    m.target.init m.target.required = .ok (Sealed.entry c m) ∧
  ready w a m.target.code ∧
  (account w a).storage = [] ∧ (account w a).transient = [] ∧
  ∀ (qs : List Event), (∀ q ∈ qs, Allowed m.reserve q) →
      Chain m d a c (fun _ => 0) w qs

theorem created {c : Config} {m : Image} {d : Program}
    (creation : m.target.Creates c)
    (hist : Replay m d c) : Boot c m d := by
  obtain ⟨free,loc,nz,valid⟩ := Found.ready []
  have addr : Found.named (Found.creator Found.initial Found.root) none m.target.init =
      Found.sampleAddress := loc
  rw [loc] at nz valid
  have ok := creation Found.initial Found.root none 0 m.target.required 10 (Nat.le_refl _) (Nat.le_refl _)
  simp only [Pair.prediction,free,addr,valid,Bool.false_eq_true,ite_false,ite_true] at ok
  obtain ⟨live,store,tmp⟩ := m.target.installed c Sealed.checkpoint Found.sampleAddress m.target.required
  exact ⟨nz,ok,live,store,tmp,
    fun qs enough => hist Sealed.checkpoint Found.sampleAddress m.target.required qs enough⟩

def Correct (m : Image) (d : Program) :=
    m.target.code.length ≤ 24576 ∧ m.target.required < 2^64 ∧ m.reserve.gas < 2^64 ∧
    ∀ c, Keyed.Tariff c →
      m.target.Creates c ∧ Implements c m.target.code m.reserve d ∧ Replay m d c ∧ Boot c m d

theorem join {m : Image} {d : Program} (safe : Language.priceSafe m = true)
    (step : ∀ c, Keyed.Tariff c → Implements c m.target.code m.reserve d) : Correct m d := by
  rw [Language.priceSafe,Bool.and_eq_true] at safe
  obtain ⟨deploy,bounds⟩ := safe
  have check := deploy
  simp only [Language.admissibleImage,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨hi,cap⟩ := of_decide_eq_true bounds
  refine ⟨check.1.2.2,hi,cap,?_⟩
  intro c k
  have code := Language.installs k.toSchedule deploy
  have valid := step c k
  have play := deploys (m:=m) valid
  exact ⟨code,valid,play,created code play⟩

def extract (m : Image) (steps : Nat) : Option Plan := do
  let t ← imageOf m.target.code steps
  guard (t.bound.gas ≤ m.reserve.gas ∧ t.bound.steps ≤ m.reserve.steps)
  return t.plan

theorem inferred {m : Image} {steps p}
    (safe : Language.priceSafe m = true) (lifted : extract m steps = some p) :
    Correct m p.invoke := by
  simp only [extract,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at lifted
  obtain ⟨t,hit,_,ok,eq⟩ := lifted
  have fit : t.bound.Fits m.reserve := by
    split at ok
    next h => exact h
    cases ok
  cases eq
  exact join safe (fun _ k => sound k hit fit)
end EffectTree
end LedgerVM

end
