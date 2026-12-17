import VerifiedCompiler.Effects.Trace

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace PlanEmit

open Emit
open EffectTree (Plan)
open WordVM

/-! All scratch regions, including hash inputs, are append-only in
    this compiler. A panic therefore need not start at offset 28. -/
def location (i : Nat) : Word := BitVec.ofNat 256 (32*i+28)

theorem panicBytes (data : List Word) (x : Word) :
    readBytes (flatten (data++[magic,x])) (32*data.length+28) 36 = report x := by
  rw [←loadError x]
  have left : flatten (data++[magic,x]) = flatten data ++ flatten [magic,x] := List.flatMap_append
  rw [left]
  refine List.ext_getElem (by simp [readBytes]) ?_
  intro i hi hj
  have ok : (flatten data).length ≤ 32*data.length+28+i := by rw [byteCount];omega
  simp only [readBytes,List.getElem_map,List.getElem_range,List.getElem?_append_right ok,
     byteCount,show 32*data.length+28+i-32*data.length=28+i by omega]

variable {c : Config} (fee : Keyed.Tariff c)
include fee

theorem panicStep (j : Journal) (f : Frame) (a b : Bytes)
   (s data : List Word) (x : Word) (g : Nat)
   (cap : data.length+2 ≤ 2048) (room : s.length+2 ≤ 1024) :
    instruction c j (place (stamped f (data++[magic,x])) a (0xfd::b)
      (location data.length::36::s) g) =
      .ok (.done ⟨.reverted,report x,j,g,0⟩) := by
  rw [headStep fee.toBook j _ a b _ _ 0xfd _ _ _ fee.rv (by simp) (by simp;omega)]
  let u := place (stamped f (data++[magic,x])) a (0xfd::b) (location data.length::36::s) g
  change (withMemory j u 0 (location data.length).toNat 36 fun q =>
    .ok (.done ⟨.reverted,readBytes q.memory (location data.length).toNat 36,j,q.gas,0⟩)) = _
  have len : u.memory.length = 32*(data.length+2) := by
     change (flatten (data++[magic,x])).length = _
     rw [byteCount];simp
  obtain ⟨same,add⟩ := EffectTree.keepWindow (i:=32*data.length+28) (n:=36) len cap (by omega)
  have yes : readBytes u.memory (32*data.length+28) 36 = report x := panicBytes _ _
  rw [location,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 32*data.length+28 < 2^256 by omega)]
  simp only [withMemory,memoryCharge,same,Nat.sub_self,Nat.zero_add,Nat.not_lt_zero,↓reduceIte,
        add,Bind.bind,Except.bind,yes,Nat.sub_zero]
  rfl

theorem atPanic {pre post : Bytes} {xs stk : Stack} {v : Signal}
    {a : Input} {o : Start} {s : Store Word}
    (fit : stk.length+2 ≤ 1024) (cap : xs.length+2 ≤ 2048) :
    EffectTree.Models c o a (pcAt pre (0xfd::post)
        (.literal (location xs.length)::.literal 36::stk)
        (xs++[.literal magic,v])) s (EffectTree.endWith (.panic v)) := by
  apply EffectTree.near
  intro j live n g hn _
  obtain _|n := n
  · cases hn
  let α := fun x => Signal.eval (input a o.environment) x
  have step := panicStep fee j o.frame pre post (stk.map α) (xs.map α) (α v) g
    (by simpa using cap) (by simpa using fit)
  have hit : instruction c j (o.point (setEnv a (pcAt pre (0xfd::post)
         (.literal (location xs.length)::.literal 36::stk)
         (xs++[.literal magic,v]))) g) = .ok (.done ⟨.reverted,report (α v),j,g,0⟩) := by
     rw [Start.point,EffectTree.pinned]
     simpa only [pcAt,Machine.frame,Machine.memory,Cursor.frame,
        stamped,cur,setEnv,useStack,showAt,List.map_cons,List.map_nil,List.map_append,
        List.map_map,List.length_map,Function.comp_def,Start.environment,substReg,Signal.eval,instanceOf,
        α] using! step
  refine ⟨_,run_done n hit,?_,live.survives,(Nat.le_refl _),(Nat.le_refl _),fun _ => (Nat.le_refl _),?_⟩
  · change _ = some ((retag a (.panic v)).outcome o.args)
    rw [EffectTree.fixedExit]
    rfl
  intro h;contradiction

omit fee

def fields : Exit → Stack
  | .give xs => xs
  | .panic v => [.literal magic,v]
  | .refuse => []

def pieceStart (i : Nat) : Exit → Word
  | .give _ => pointer i
  | .panic _ => location i
  | .refuse => 0

def pieceLength : Exit → Word
  | .give xs => pointer xs.length
  | .panic _ => 36
  | .refuse => 0

def endOp : Exit → Byte
  | .give _ => 0xf3
  | _ => 0xfd

def arguments (pool : Pool) (i : Nat) (x : Exit) : Piece :=
   (spill pool i (fields x)).join (pushes (pieceStart i x) (pieceLength x))

def leaf (pool : Pool) (i : Nat) (x : Exit) : Piece :=
   (arguments pool i x).join (inst (endOp x) 0)

def possible (pool : Pool) (i : Nat) (xs : Stack) :=
   decide (pool.length+2 < 1024 ∧ i+xs.length ≤ 2048) && xs.all (accepts pool 0)

theorem exactEnd (pool i x) : Exact (leaf pool i x) :=
   ((spillExact _ _ _).join (exactPush _ _)).join (goodInst _ _ (by cases x <;> simp only [endOp] <;> decide))

def Sound (c : Config) (pool : Pool) (data : Stack) (pc : Nat) (x : Piece) (p : Plan) :=
   ∀ (o : Start) (a : Input) (s : Store Word) (pre post : Bytes), pre.length = pc →
      Align.Aligned pre →
      EffectTree.Models c o a (pcAt pre (x.bytes++post) (stack pool) data)
        s ⟨p,budget x⟩

variable {o : Start} {a : Input} {s : Store Word} {pool : Pool} {data : Stack}
  {pre post : Bytes} {pc : Nat}
include fee

theorem atEnd (x : Exit) (room : (stack pool).length+2 ≤ 1024)
    (cap : data.length + (fields x).length ≤ 2048) :
    EffectTree.Models c o a (pcAt pre (endOp x::post)
         (.literal (pieceStart data.length x) :: .literal (pieceLength x) :: stack pool)
         (data ++ fields x)) s (EffectTree.endWith x) := by
   cases x with
   | panic v => exact atPanic fee room cap
   | refuse =>
      simp only [fields,List.append_nil]
      exact EffectTree.rejected fee.toFees (p:=⟨pre,post,stack pool,data⟩)
         room (by change data.length+0 ≤ 2048 at cap;exact cap)
   | give xs =>
      have run := EffectTree.returned (o:=o) (a:=a) (s:=s) (pre:=pre) (post:=post)
         (lo:=data) (xs:=xs) (hi:=[]) fee.toFees room (by simpa [fields] using cap)
      rw [List.append_nil] at run
      exact run

theorem leafLaw (x : Exit) (yes : possible pool data.length (fields x) = true) :
    Sound c pool data pc (leaf pool data.length x) (.finish x) := by
  intro o a s pre post _ _
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨ok,cap⟩,valid⟩ := yes
  have room : (stack pool).length+2 ≤ 1024 := by rw [stack,List.length_map];omega
  let q := arguments pool data.length x
  have payload := (staged fee.toSchedule (s:=EffectTree.frozenState s) (a:=a)
       (o:=o) (fields x) valid ok cap).join
       (pushBoth fee.toSchedule (a:=a) (pieceStart data.length x) (pieceLength x) room)
  have done := atEnd fee (pre:=pre++q.bytes) (post:=post) (s:=s)
      (o:=o) (a:=a) x room cap
  have log := joined (xs:=stack pool) (ys:=.literal (pieceStart data.length x)::
        .literal (pieceLength x)::stack pool) (post:=endOp x::post) (pre:=pre)
     (data:=data) (ds:=data++fields x) payload done
  simpa only [q,leaf,arguments,Piece.join,List.append_assoc,List.cons_append,List.nil_append,
    budget,EffectTree.endWith,inst,prepend] using! log
omit fee
def space (p : Pool) (m : Stack) (r : EffectTree.Name) :=
   EffectTree.Room (⟨[],[],stack p,m⟩) r

theorem swapSpace (pool : Pool) (data : Stack) (r : EffectTree.Name)
    (pre post : Bytes) (valid : space pool data r = true) :
    EffectTree.Room ⟨pre,post,stack pool,data⟩ r = true := valid

def readPart (p : Pool) (side : Bool) (y : Signal) :=
   (gen p 0 y).join (inst (readAt side) 2100)

def writePart (p : Pool) (side : Bool) (key x : Signal) :=
   ((gen p 0 x).join (gen p 1 key)).join (inst (storeAt side) 22100)

theorem exactRead (pool : Pool) (b : Bool) (y : Signal) :
    Exact (readPart pool b y) :=
  (okCode _ _ _).join (goodInst _ _ (by cases b <;> decide))

theorem exactWrite (pool : Pool) (b : Bool) (x y : Signal) :
    Exact (writePart pool b x y) :=
  ((okCode _ _ _).join (okCode _ _ _)).join (goodInst _ _ (by cases b <;> decide))

variable {side : Bool} {key val : Signal} {r : EffectTree.Name}
   {body : Piece} {tail : Plan}

include fee
theorem compileRead (ok : accepts pool 0 key = true)
    (spaceOK : space pool data r = true)
    (rest : Sound c (r::pool) data (pc+(readPart pool side key).bytes.length) body tail) :
    Sound c pool data pc ((readPart pool side key).join body) (.read side key r tail) := by
  intro o a s pre post len aligned
  let lead := readPart pool side key
  let slot := EffectTree.index side key a o.environment
  have last := rest o (EffectTree.bind a r (s slot)) s (pre++lead.bytes) post
     (by simp [len,lead]) (aligned.join (exactRead _ _ _))
  let op := readAt side
  let p : Site := ⟨pre++(gen pool 0 key).bytes,body.bytes++post,stack pool,data⟩
  have branch : EffectTree.Models c o (EffectTree.bind a r (s slot))
      (p.after op [.arg r]) s ⟨tail,budget body⟩ := by
    simpa only [Site.after,List.cons_append,List.nil_append,lead,Piece.join,inst,
       readPart,p,pcAt,List.append_assoc,stack,op,List.map_cons] using! last
  obtain ⟨valid,room⟩ := (Bool.and_eq_true _ _).mp ok
  have depth := depth_pos key
  have size := of_decide_eq_true room
  have next := EffectTree.loaded fee.toSchedule (o:=o) (a:=a) (side:=side)
     (s:=s) (key:=key) (p:=p) (r:=r) spaceOK
     (by simp only [p,stack,List.length_map];omega) branch
  have all := joined (xs:=stack pool) (ys:=key::stack pool) (pre:=pre)
       (post:=op::(body.bytes++post)) (data:=data) (ds:=data)
       (expression (xs:=[]) fee.toSchedule key valid size) next
  simpa only [readPart,Piece.join,inst,List.append_assoc,List.cons_append,List.nil_append,
     prepend,EffectTree.Trace.observe,Budget.next,budget,op,Nat.add_assoc] using! all
theorem compileWrite (keyOK : accepts pool 1 key = true)
    (valOK : accepts pool 0 val = true)
    (rest : Sound c pool data (pc+(writePart pool side key val).bytes.length) body tail) :
    Sound c pool data pc ((writePart pool side key val).join body) (.write side key val tail) := by
  intro o a s pre post len aligned
  let lead := writePart pool side key val
  let store := put s (EffectTree.index side key a o.environment)
      (val.eval (input a o.environment))
  have last := rest o a store (pre++lead.bytes) post
      (by simp [len,lead]) (aligned.join (exactWrite _ _ _ _))
  let op := storeAt side
  let start := (gen pool 0 val).join (gen pool 1 key)
  let p : Site := ⟨pre++start.bytes,body.bytes++post,stack pool,data⟩
  have branch : EffectTree.Models c o a (p.after op []) store ⟨tail,budget body⟩ := by
    simpa only [Site.after,List.nil_append,lead,Piece.join,inst,writePart,
       p,pcAt,start,List.append_assoc,stack,op] using! last
  obtain ⟨useKey,roomKey⟩ := (Bool.and_eq_true _ _).mp keyOK
  obtain ⟨useVal,roomVal⟩ := (Bool.and_eq_true _ _).mp valOK
  have depth := depth_pos key
  have size := of_decide_eq_true roomKey
  have next := EffectTree.written fee.toSchedule (o:=o) (a:=a) (side:=side)
     (s:=s) (key:=key) (value:=val) (p:=p)
     (by simp only [p,stack,List.length_map];omega) branch
  have inputs := (expression fee.toSchedule (xs:=[]) (a:=a) (o:=o) (s:=EffectTree.frozenState s)
      (pool:=pool) (data:=useStack a data) val useVal (of_decide_eq_true roomVal)).join
      (expression fee.toSchedule (pool:=pool) (xs:=[val]) key useKey size)
  have all := joined (xs:=stack pool) (ys:=key::val::stack pool) (pre:=pre)
       (post:=op::(body.bytes++post)) (data:=data) (ds:=data) inputs next
  simpa only [writePart,Piece.join,inst,List.append_assoc,List.cons_append,List.nil_append,
     prepend,EffectTree.Trace.assign,Budget.next,budget,op,Nat.add_assoc] using! all
omit fee

def hashInput (pool : Pool) (i : Nat) (xs : Stack) :=
   (spill pool i xs).join (pushes (pointer i) (pointer xs.length))

def hashPart (pool : Pool) (i : Nat) (xs : Stack) :=
   (hashInput pool i xs).join (inst 0x20 (30+6*xs.length))

theorem exactHash (pool i xs) : Exact (hashPart pool i xs) :=
   ((spillExact _ _ _).join (exactPush _ _)).join (goodInst _ _ (by decide))

include fee

theorem compileHash {xs : Stack} (limits : possible pool data.length xs = true)
    (unused : space pool (data++xs) r = true)
    (rest : Sound c (r::pool) (data++xs) (pc+(hashPart pool data.length xs).bytes.length)
       body tail) :
    Sound c pool data pc ((hashPart pool data.length xs).join body) (.digest xs r tail) := by
  intro o a s pre post len aligned
  let lead := hashPart pool data.length xs
  let key := EffectTree.hash xs a o.environment
  have last := rest o (EffectTree.bind a r key) s (pre++lead.bytes) post
     (by simp [len,lead]) (aligned.join (exactHash _ _ _))
  let q := hashInput pool data.length xs
  let p : Site := ⟨pre++q.bytes,body.bytes++post,stack pool,data++xs++[]⟩
  have branch : EffectTree.Models c o (EffectTree.bind a r key)
      (p.after 0x20 [.arg r]) s ⟨tail,budget body⟩ := by
    simpa only [Site.after,List.cons_append,List.nil_append,lead,Piece.join,inst,hashPart,
       p,List.append_nil,pcAt,q,List.append_assoc,stack,List.map_cons] using! last
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq] at limits
  obtain ⟨⟨ok,cap⟩,valid⟩ := limits
  have room : (stack pool).length+2 ≤ 1024 := by rw [stack,List.length_map];omega
  have scan := EffectTree.scanned fee (o:=o) (a:=a) (s:=s)
    (pre:=pre++q.bytes) (post:=body.bytes++post) (lo:=data) (xs:=xs) (hi:=[]) (r:=r)
    (by rw [List.append_nil];exact unused) room (by simpa using cap) branch
  rw [List.append_nil] at scan
  have payload := (staged fee.toSchedule (s:=EffectTree.frozenState s) (a:=a)
       (o:=o) xs valid ok cap).join
       (pushBoth fee.toSchedule (a:=a) (pointer data.length) (pointer xs.length) room)
  have full := joined (xs:=stack pool) (ys:=.literal (pointer data.length)::
       .literal (pointer xs.length)::stack pool) (pre:=pre)
       (post:=0x20::(body.bytes++post)) (data:=data) (ds:=data++xs) payload scan
  simpa only [hashPart,hashInput,Piece.join,inst,List.append_assoc,List.cons_append,List.nil_append,
     prepend,EffectTree.Trace.digest,Budget.next,budget,Nat.add_assoc] using! full
section
variable {p q : Piece} {v : Signal} {x y : Plan}

theorem takeLeft (len : pre.length = pc) (aligned : Align.Aligned pre)
    (small : dest pc p < 65536) (room : pool.length+2 ≤ 1024)
    (zero : v.eval (input a o.environment) = 0)
    (run : Sound c pool data (pc+4) p x) :
    EffectTree.Models c o a (pcAt pre ((forks pc p q).bytes++post) (v::stack pool) data)
      s ⟨x,budget (forks pc p q)⟩ := by
  intro seen
  let r := flag (dest pc p)
  have t := run o a s (pre++r.bytes) (0x5b::(q.bytes++post))
     (by simp [len,r]) (aligned.join (flagGood _))
  obtain ⟨z,b,same,live⟩ := t seen
  let stk := useStack a (stack pool)
  let mem := useStack a data
  have room' : (showStack o stk).length+2 ≤ 1024 := by
    simpa only [stk,Emit.count,preserveStack,stack,List.length_map] using room
  have prelude : Block c o (EffectTree.frozenState s) r
     (substReg a v::stk) stk mem mem := by
     refine ordinary ?_
     change Runs _ _ _ ((substReg a v).eval o.args :: showStack o stk) _
     rw [EffectTree.fixedValue,zero]
     exact flagZero fee.toSchedule _ _ small room'
  have rj := prelude pre _ z live
  have bound : (goal r z).bound.Fits (budget (forks pc p q)) := by
     change r.gas+z.bound.gas ≤ _ ∧ r.steps+z.bound.steps ≤ _
     rw [b]
     change 13+p.gas ≤ 13+max p.gas (1+q.gas) ∧ 2+p.steps ≤ 2+max p.steps (1+q.steps)
     omega
  rw [show (forks pc p q).bytes++post =
      r.bytes ++ (p.bytes ++ (0x5b::(q.bytes++post))) by
        simp only [forks,front,r,Piece.join,List.append_assoc,List.cons_append]]
  exact EffectTree.grow (b:=(goal r z).bound) ⟨goal r z,rfl,same,rj⟩ bound

theorem takeRight (len : pre.length = pc) (aligned : Align.Aligned pre)
    (small : dest pc p < 65536) (room : pool.length+2 ≤ 1024)
    (nz : v.eval (input a o.environment) ≠ 0)
    (body : Exact p) (run : Sound c pool data (dest pc p+1) q y) :
    EffectTree.Models c o a (pcAt pre ((forks pc p q).bytes++post) (v::stack pool) data)
      s ⟨y,budget (forks pc p q)⟩ := by
  intro seen
  let pre' := pre++(front pc p).bytes
  have aligned' : Align.Aligned pre' := aligned.join ((flagGood _).join body)
  have pos : pre'.length = dest pc p := by
    simp only [pre',front,dest,Piece.join,List.length_append,len,flagLen,Nat.add_assoc]
  have last := run o a s (pre'++label.bytes) post (by simp [pos,label,inst])
     (aligned'.join (goodInst 0x5b 1 (by decide)))
  obtain ⟨z,b,same,live⟩ := last seen
  let stk := useStack a (stack pool)
  let mem := useStack a data
  have size : (showStack o stk).length+2 ≤ 1024 := by
    simpa only [stk,Emit.count,preserveStack,stack,List.length_map] using room
  have lab : Block c o (EffectTree.frozenState s) label stk stk mem mem :=
      ordinary (goLabel fee.toSchedule _ (by omega))
  have t := lab pre' _ z live
  let jump : Piece := ⟨(front pc p).bytes,13,2⟩
  have u : RunsAt c o (pcAt pre ((forks pc p q).bytes++post) (substReg a v::stk) mem)
        (EffectTree.frozenState s) (goal jump (goal label z)) := by
    apply attach jump _ t
    intro j g
    rw [atPC,atPC]
    have ne : (substReg a v).eval o.args ≠ 0 := by rwa [EffectTree.fixedValue]
    have step := goRight fee.toSchedule j (memory o mem) g (showStack o stk)
       ((substReg a v).eval o.args) ne pre (q.bytes++post) p size aligned body len small
    simpa only [forks,List.append_assoc,List.cons_append,showStack,List.map_cons,
      jump,label,inst,List.nil_append,pre',pcAt] using step
  have bound : (goal jump (goal label z)).bound.Fits (budget (forks pc p q)) := by
    simp only [goal,b]
    change 13+(1+q.gas) ≤ 13+max p.gas (1+q.gas) ∧ 2+(1+q.steps) ≤ 2+max p.steps (1+q.steps)
    omega
  exact EffectTree.grow (b:=(goal jump (goal label z)).bound)
     ⟨goal jump (goal label z),rfl,same,u⟩ bound

theorem compileBranch (ok : accepts pool 0 v = true)
    (room : pool.length+2 ≤ 1024)
    (body : Exact p) (small : dest (pc+(gen pool 0 v).bytes.length) p < 65536)
    (yes : Sound c pool data (dest (pc+(gen pool 0 v).bytes.length) p+1) q x)
    (no : Sound c pool data (pc+(gen pool 0 v).bytes.length+4) p y) :
    Sound c pool data pc ((gen pool 0 v).join
      (forks (pc+(gen pool 0 v).bytes.length) p q)) (.branch v x y) := by
   intro o a s pre post len aligned
   let cond := gen pool 0 v
   let branch := forks (pc+cond.bytes.length) p q
   have atPos : (pre++cond.bytes).length = pc+cond.bytes.length := by simp [len]
   have okPre : Align.Aligned (pre++cond.bytes) := aligned.join (okCode _ _ _)
   have next : EffectTree.Models c o a (pcAt (pre++cond.bytes) (branch.bytes++post)
       (v::stack pool) data) s ⟨.branch v x y,budget branch⟩ := by
     have a1 := EffectTree.forked (v:=v) (o:=o) (a:=a) (s:=s)
        (x:=⟨x,budget branch⟩) (y:=⟨y,budget branch⟩)
        (fun h => takeRight (post:=post) fee atPos okPre small room h body yes)
        (fun h => takeLeft (q:=q) (post:=post) fee atPos okPre small room h no)
     simpa only [EffectTree.Trace.splitAt,Budget.max,Nat.max_self] using a1
   obtain ⟨used,fit⟩ := (Bool.and_eq_true _ _).mp ok
   have all := joined (xs:=stack pool) (ys:=v::stack pool) (pre:=pre)
       (post:=branch.bytes++post) (data:=data) (ds:=data)
       (expression (xs:=[]) fee.toSchedule v used (of_decide_eq_true fit)) next
   simpa only [branch,cond,Piece.join,List.append_assoc,budget,prepend] using! all
end
omit fee

/-! The physical program contains actual EVM bytes. A false fits bit
    denotes a violated representation bound or use of a resident that
    was not assigned; it is not a failed equivalence search. -/
def layout : Plan → Pool → Stack → Nat → Artifact
  | .finish x,p,m,_ =>
      ⟨leaf p m.length x,possible p m.length (fields x)⟩
  | .read t key r next,p,m,pc =>
      let start := readPart p t key
      let last := layout next (r::p) m (pc+start.bytes.length)
      ⟨start.join last.piece,accepts p 0 key && space p m r && last.fits⟩
  | .write t key v next,p,m,pc =>
      let start := writePart p t key v
      let last := layout next p m (pc+start.bytes.length)
      ⟨start.join last.piece,accepts p 1 key && accepts p 0 v && last.fits⟩
  | .digest xs r next,p,m,pc =>
      let start := hashPart p m.length xs
      let last := layout next (r::p) (m++xs) (pc+start.bytes.length)
      ⟨start.join last.piece,possible p m.length xs && space p (m++xs) r && last.fits⟩
  | .branch v yes no,p,m,pc =>
      let prefixCode := gen p 0 v
      let here := pc+prefixCode.bytes.length
      let left := layout no p m (here+4)
      let right := layout yes p m (dest here left.piece+1)
      ⟨prefixCode.join (forks here left.piece right.piece),accepts p 0 v &&
         decide (p.length+2 ≤ 1024 ∧ dest here left.piece < 65536) && left.fits && right.fits⟩

theorem placed (t : Plan) (p : Pool) (m : Stack) (n : Nat) :
    Exact (layout t p m n).piece := by
  induction t generalizing p m n with
  | finish x => exact exactEnd _ _ _
  | read t x r next ih => exact (exactRead _ _ _).join (ih _ _ _)
  | write t x v next ih => exact (exactWrite _ _ _ _).join (ih _ _ _)
  | digest xs r next ih => exact (exactHash _ _ _).join (ih _ _ _)
  | branch v y no iy ino =>
    exact (okCode _ _ _).join (Emit.placed _ (ino _ _ _) (iy _ _ _))

include fee

theorem complete (t : Plan) (p : Pool) (m : Stack) (n : Nat)
    (fit : (layout t p m n).fits = true) : Sound c p m n (layout t p m n).piece t := by
  induction t generalizing p m n with
  | finish x => exact leafLaw fee x fit
  | read side key r next ih =>
     rw [layout] at fit ⊢
     simp only [Bool.and_eq_true] at fit
     exact compileRead fee fit.1.1 fit.1.2 (ih _ _ _ fit.2)
  | write side key v next ih =>
     rw [layout] at fit ⊢
     simp only [Bool.and_eq_true] at fit
     exact compileWrite fee fit.1.1 fit.1.2 (ih _ _ _ fit.2)
  | digest xs r next ih =>
     rw [layout] at fit ⊢
     simp only [Bool.and_eq_true] at fit
     exact compileHash fee fit.1.1 fit.1.2 (ih _ _ _ fit.2)
  | branch v y no iy ino =>
     rw [layout] at fit ⊢
     simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
     exact compileBranch fee fit.1.1.1 fit.1.1.2.1 (placed _ _ _ _) fit.1.1.2.2
        (iy _ _ _ fit.2) (ino _ _ _ fit.1.2)

open EffectTree
open Persistent (ready invoke)

theorem implements (p : Plan) (ok : (layout p [] [] 0).fits = true) :
    Implements c (layout p [] [] 0).piece.bytes (budget (layout p [] [] 0).piece) p.invoke := by
  intro w e n g live enough
  obtain ⟨_,work,gas⟩ := enough
  let s := field w e.address
  let a : Input := fun _ => 0
  let y := p.eval e a s
  let o : Start := ⟨y.seen,w,{environment:=e,code:=[],gas:=0}⟩
  have yes := complete fee p [] [] 0 ok o a s [] [] rfl Align.empty
  rw [List.append_nil] at yes
  obtain ⟨z,eq,obs,run0⟩ := yes (fun _ h => h)
  change z.bound = budget (layout p [] [] 0).piece at eq
  rw [←eq] at work gas
  obtain ⟨r,hit,see,save,cost⟩ := run0 w (enter y.seen w e) n g work gas
  rw [obs] at see
  have bound : Done y.seen w e.address (layout p [] [] 0).piece.bytes g
        (budget (layout p [] [] 0).piece) y.outcome (settled w r) :=
       settles live ⟨see,save,eq ▸ cost⟩
  refine ⟨settled w r,?_,⟨_,bound⟩,bound.commitment live (localEffect p e a s)⟩
  rw [invoke,live.1,SolarTV.EVM.State.execute]
  change run n c w {environment:=e,code:=(layout p [] [] 0).piece.bytes,gas:=g} = _ at hit
  rw [hit]
  rfl

omit fee in
theorem correct {src : Bytes} {p : Plan} (ok : (layout p [] [] 0).fits = true)
    (safe : Language.priceSafe (Language.assemble src (layout p [] [] 0).piece) = true) :
    EffectTree.Correct (Language.assemble src (layout p [] [] 0).piece) p.invoke :=
  EffectTree.join safe fun _ cost => implements cost p ok
end PlanEmit
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

/-! A finite dictionary of pure queries on a call's initial state.
    Later keys may be computed from earlier reads or hashes. Rather
    than assume all that data is consistent we construct a valuation
    for *every* input state, including states where queries alias. -/

inductive Query where
   | peek : Bool → Signal → Query
   | crush : Stack → Query

abbrev Book := List Query

def Query.value (a : Input) (s : Store Word) : Query → Word
  | .peek side key => s (side,key.eval a)
  | .crush xs => Keccak.hash (flatten (xs.map (Signal.eval a)))

def below (n : Nat) : Signal → Bool
  | .arg i => decide (i.val < bottom+n ∨ top ≤ i.val)
  | .literal _ => true
  | .unary _ x => below n x
  | .binary _ x y => below n x && below n y
  | .triple _ x y z => below n x && below n y && below n z

def Query.prior (n : Nat) : Query → Bool
  | .peek _ key => below n key
  | .crush xs => xs.all (below n)

def valid : Book → Bool
  | [] => true
  | q::qs => decide (qs.length < capacity) && q.prior qs.length && valid qs

def Real (s : Store Word) (a : Input) : Book → Prop
  | [] => True
  | q::qs => (ref qs.length).eval a = q.value a s ∧ Real s a qs

def Pinned (e : Env) (a : Input) :=
  (∀ i, ¬ window i → a i = image e i) ∧
  a top = if e.isStatic then 1 else 0

def write (a : Input) (n : Nat) (w : Word) : Input := fun i => if i = bottom+n then w else a i

theorem before {n j : Nat} (le : n ≤ j) (sl : j < capacity)
    {x : Signal} (ok : below n x = true) (a : Input) (w : Word) :
    x.eval (write a j w) = x.eval a := by
  induction x with
  | arg i =>
     have h : i.val < bottom+n ∨ top ≤ i.val := of_decide_eq_true ok
     have ne : i.val ≠ bottom+j := by unfold capacity top bottom at *;omega
     simp only [Signal.eval,write,ite_eq_right ne]
  | literal => rfl
  | unary k x h => rw [Signal.eval,Signal.eval,h ok]
  | binary k x y hx hy =>
     simp only [below,Bool.and_eq_true] at ok
     rw [Signal.eval,Signal.eval,hx ok.1,hy ok.2]
  | triple k x y z hx hy hz =>
     simp only [below,Bool.and_eq_true] at ok
     rw [Signal.eval,Signal.eval,hx ok.1.1,hy ok.1.2,hz ok.2]
theorem priorValue {n j : Nat} {q : Query} (le : n ≤ j) (sl : j < capacity)
    (ok : q.prior n = true) (a : Input) (s : Store Word) (w : Word) :
    q.value (write a j w) s = q.value a s := by
   cases q with
   | peek side key => rw [Query.value,Query.value,before le sl (x:=key) ok]
   | crush xs =>
     have same : xs.map (Signal.eval (write a j w)) = xs.map (Signal.eval a) :=
        List.map_congr_left fun x h => before le sl (List.all_eq_true.mp ok x h) _ _
     rw [Query.value,Query.value,same]

theorem preserve {b : Book} {s : Store Word} {a : Input} {j : Nat}
    (le : b.length ≤ j) (sl : j < capacity)
    (good : valid b = true) (ok : Real s a b) (w : Word) :
    Real s (write a j w) b := by
   induction b with
   | nil => trivial
   | cons q qs ih =>
     simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at good
     rw [List.length_cons] at le
     refine ⟨?_,ih (by omega) good.2 ok.2⟩
     rw [priorValue (by omega) sl good.1.2,←ok.1,ref,dite_eq_left good.1.1]
     simp only [Signal.eval,write,ite_eq_right (show bottom+qs.length ≠ bottom+j by omega)]

theorem existsValuation {book : Book} (good : valid book = true) (s : Store Word) (e : Env) :
   ∃ a, Pinned e a ∧ Real s a book := by
   induction book with
   | nil =>
     refine ⟨input (fun _ => if e.isStatic then 1 else 0) e,⟨?_,?_⟩,trivial⟩
     · intro i h
       simp [input,h]
     · simp only [input,ite_eq_left (show window top by decide)]
   | cons q qs ih =>
     simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at good
     obtain ⟨a,pin,ready⟩ := ih good.2
     let w := q.value a s
     let j := qs.length
     have low : bottom ≤ bottom+j := by omega
     have lt : bottom+j < top := by
       have z : j < capacity := good.1.1
       unfold capacity top bottom at *;omega
     refine ⟨write a j w,⟨?_,?_⟩,?_,preserve (Nat.le_refl _) good.1.1 good.2 ready w⟩
     · intro i out
       have away : i ≠ bottom+j := fun eq => out (eq.symm ▸ ⟨low,Nat.le_of_lt lt⟩)
       rw [write,ite_eq_right away,pin.1 i out]
     · rw [write,ite_eq_right (Nat.ne_of_gt lt),pin.2]
     · rw [priorValue (Nat.le_refl _) good.1.1 good.1.2,ref,dite_eq_left good.1.1,Signal.eval,write,ite_eq_left rfl]
def alike : Query → Query → Bool
  | .peek t x, .peek u y => decide (t = u) && Reaching.same [] [] [x] [y]
  | .crush xs, .crush ys => Reaching.same [] [] xs ys
  | _, _ => false

theorem corresponding {x y : Query} (h : alike x y = true) (a : Input) (s : Store Word) :
    x.value a s = y.value a s := by
  cases x <;> cases y <;> try contradiction
  case peek.peek =>
    rw [alike,Bool.and_eq_true] at h
    obtain ⟨eq,same⟩ := h
    cases of_decide_eq_true eq
    have k := Reaching.equal [] (t:=[]) (a:=a) trivial same
    have eq := Grid.words_unique _ _ k
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
    rw [Query.value,Query.value,eq]
  case crush.crush =>
    exact congrArg Keccak.hash (Reaching.equal [] (t:=[]) (a:=a) trivial h).symm

def seek (x : Query) : Book → Option Signal
  | [] => none
  | y::ys => if alike x y then some (ref ys.length) else seek x ys

theorem found {x : Query} {a : Input} {s : Store Word} {b : Book} {v : Signal}
    (ready : Real s a b) (hit : seek x b = some v) :
    v.eval a = x.value a s := by
   induction b with
   | nil => cases hit
   | cons q qs ih =>
     rw [seek] at hit
     split at hit
     next h =>
       cases hit
       exact ready.1.trans (corresponding h a s).symm
     exact ih ready.2 hit

def word? : Signal → Option Word
   | .literal w => some w
   | _ => none

def ground : Query → Option Word
   | .crush xs => do return Keccak.hash (flatten (← xs.mapM word?))
   | _ => none

theorem groundLaw {q w} (ok : ground q = some w) (a : Input) (s : Store Word) :
    q.value a s = w := by
  cases q with
  | peek => cases ok
  | crush xs =>
    have law {ys} (h : xs.mapM word? = some ys) :
        xs.map (Signal.eval a) = ys := by
      clear ok
      induction xs generalizing ys with
      | nil => cases h; rfl
      | cons x xs ih =>
        rw [List.mapM_cons] at h
        cases x <;> try contradiction
        next v =>
          simp only [word?,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
                  Option.pure_def,Option.some.injEq] at h
          obtain ⟨zs,hz,rfl⟩ := h
          rw [List.map_cons,Signal.eval,ih hz]
    obtain ⟨ys,h,e⟩ := Option.bind_eq_some_iff.mp ok
    cases e
    rw [Query.value,law h]

def tryRead (b : Book) (x : Query) : Option Signal :=
    match ground x with
    | some w => some (.literal w)
    | none => seek x b

theorem tried {x : Query} {a : Input} {s : Store Word} {b : Book} {v : Signal}
    (ready : Real s a b) (hit : tryRead b x = some v) :
    v.eval a = x.value a s := by
   rw [tryRead] at hit
   split at hit
   next w h =>
     cases hit
     exact (groundLaw h a s).symm
   exact found ready hit
abbrev Slots := Nat → Signal

def empty : Slots := fun _ => .literal 0

def extendSlots (v : Slots) (r : Name) (x : Signal) : Slots :=
   fun i => if i = r.val then x else v i

def Represents (α : Input) (v : Slots) (a : Input) :=
   ∀ i, (v i).eval α = a i

def plug (v : Slots) : Signal → Signal
  | .arg i => if window i then v i else .arg i
  | .literal x => .literal x
  | .unary k x => un k (plug v x)
  | .binary k x y => bin k (plug v x) (plug v y)
  | .triple k x y z => .triple k (plug v x) (plug v y) (plug v z)

theorem remembers {α v a} (active : Represents α v a)
    (r : Name) {x : Signal} {w} (h : x.eval α = w) :
    Represents α (extendSlots v r x) (bind a r w) := by
  intro i
  rw [extendSlots,bind]
  split
  · exact h
  exact active i

theorem plugged {e α v a} (pin : Pinned e α) (active : Represents α v a) (x : Signal) :
    (plug v x).eval α = x.eval (input a e) := by
  induction x with
  | arg i =>
    rw [plug]
    split
    next h => rw [active,Signal.eval,input,ite_eq_left h]
    next h => rw [Signal.eval,Signal.eval,input,ite_eq_right h,pin.1 _ h]
  | literal => rfl
  | unary k x u => rw [plug,unaryEq,u,Signal.eval]
  | binary k x y u w => rw [plug,binaryEq,u,w,Signal.eval]
  | triple k x y z u w t => rw [plug,Signal.eval,Signal.eval,u,w,t]
end EffectTree
end LedgerVM

end
