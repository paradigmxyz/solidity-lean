import VerifiedCompiler.Validation.Paths

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Instantiate virtual input registers with the actual prestate.
    This leaves ordinary calldata, payment, selector and length reads
    unchanged. The decoder rejects a CALLDATALOAD into a reserved
    register, even if a particular call is much shorter. -/
abbrev Loc := Bool × Word
abbrev Layout := List Loc
abbrev bottom := 32768
abbrev top := 65532
abbrev capacity := top-bottom
def Layout.Valid (l : Layout) := l.Nodup ∧ l.length ≤ capacity
def frozen : Signal := .arg ⟨top,by decide⟩
def window (i : Nat) : Prop := bottom ≤ i ∧ i ≤ top
instance (i : Nat) : Decidable (window i) := inferInstanceAs (Decidable (_ ∧ _))

def input (a : Input) (e : Env) : Input :=
  fun i => if window i then a i else image e i

def field (w : Journal) (addr : Address) (loc : Loc) : Word :=
  Gate.readSlot w addr loc.1 loc.2

def start (l : Layout) (w : Journal) (e : Env) : Input :=
  fun i => if i = top then (if e.isStatic then 1 else 0)
    else (l[i-bottom]?).map (field w e.address) |>.getD 0

def atEntry (l : Layout) (w : Journal) (e : Env) := input (start l w e) e

def ref (i : Nat) : Signal :=
   if h : i < capacity then .arg ⟨bottom+i,by unfold capacity top bottom at *;omega⟩
   else .literal 0

theorem access {l : Layout} (valid : l.Valid) {i : Nat} {k : Loc} (key : l[i]? = some k)
    (w : Journal) (e : Env) : (ref i).eval (atEntry l w e) = field w e.address k := by
  have a := valid.2
  have b := List.getElem?_eq_some_iff.mp key
  obtain ⟨h,_⟩ := b
  have lt : i < capacity := Nat.lt_of_lt_of_le h a
  have lt' : bottom+i < top := by unfold capacity top bottom at *;omega
  have room : window (bottom+i) := ⟨Nat.le_add_right _ _,Nat.le_of_lt lt'⟩
  simp only [ref,dite_eq_left lt,Signal.eval,atEntry,input,ite_eq_left room,start,
    ite_eq_right (Nat.ne_of_lt lt'),Nat.add_sub_cancel_left,key,Option.map_some,Option.getD_some]

theorem frameMode (l w e) :
    frozen.eval (atEntry l w e) = if e.isStatic then 1 else 0 := by
  have : window top := by decide
  simp only [frozen,Signal.eval,atEntry,input,ite_eq_left this,start,ite_true]

def substReg (a : Input) : Signal → Signal
  | .arg i => if window i then .literal (a i) else .arg i
  | .literal x => .literal x
  | .unary k x => un k (substReg a x)
  | .binary k x y => bin k (substReg a x) (substReg a y)
  | .triple k x y z => .triple k (substReg a x) (substReg a y) (substReg a z)

theorem instanceOf (a : Input) (e : Env) (x : Signal) :
    (substReg a x).eval (image e) = x.eval (input a e) := by
  induction x with
  | arg i => simp only [substReg,input,Signal.eval]; split <;> rfl
  | literal => rfl
  | unary k x u => simp only [substReg,unaryEq,u,Signal.eval]
  | binary k x y u v => simp only [substReg,binaryEq,u,v,Signal.eval]
  | triple k x y z u v t => simp only [substReg,Signal.eval,u,v,t]

def useStack (a : Input) (xs : Stack) := xs.map (substReg a)
theorem materialize (a : Input) (e : Env) (s : Stack) :
   showAt e (useStack a s) = s.map (Signal.eval (input a e)) := by
  simp [showAt,useStack,Function.comp_def,instanceOf]

theorem instanceUn (a : Input) (k : Unary) (x : Signal) :
    substReg a (un k x) = un k (substReg a x) := by cases x <;> rfl

theorem instanceBin (a : Input) (k : Binary) (x y : Signal) :
    substReg a (bin k x y) = bin k (substReg a x) (substReg a y) := by
  cases x <;> cases y <;> rfl

theorem preserveStack (a : Input) (s : Stack) : (useStack a s).length = s.length :=
  List.length_map _

theorem fixCoin (a : Input) : substReg a coin = coin := rfl
theorem fixWidth (a : Input) : substReg a width = width := rfl

def admissible (x : Signal) : Bool :=
   match x with
   | .arg i => !(decide (window i))
   | _ => false

theorem unchanged {x} (h : admissible x = true) (a : Input) : substReg a x = x := by
  cases x <;> try contradiction
  next i =>
    simp only [admissible,Bool.not_eq_true',decide_eq_false_iff_not] at h
    rw [substReg, ite_eq_right h]

def permit (op : Atom) (xs : Stack) : Bool :=
   match op,xs with
   | .word,.literal w::_ => (Atom.address w).any admissible
   | _,_ => true

theorem action {op : Atom} {s t : Stack} (h : op.act s = some t) (pass : permit op s = true)
    (a : Input) : op.act (useStack a s) = some (useStack a t) := by
  cases op with
  | const => cases h;rfl
  | payment => cases h;rfl
  | size => cases h;rfl
  | label => cases h;rfl
  | dup i =>
    obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Atom.act,useStack,hit]
  | swap i =>
    obtain _|⟨x,xs⟩ := s
    · contradiction
    obtain ⟨y,hit,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Atom.act,useStack,hit,List.map_set]
  | pop => cases s with
    | nil => contradiction
    | cons => cases h;rfl
  | word =>
    obtain _|⟨x,xs⟩ := s
    · contradiction
    cases x <;> try contradiction
    next v =>
      obtain ⟨y,hit,rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [permit,hit,Option.any_some] at pass
      simp [useStack,substReg,Atom.act,hit,unchanged pass]
  | unary k =>
    obtain _|⟨x,xs⟩ := s
    · contradiction
    cases h
    simp only [useStack,List.map_cons,Atom.act,instanceUn]
  | binary k =>
    obtain _|⟨x,_|⟨y,xs⟩⟩ := s
    · contradiction
    · contradiction
    cases h
    simp only [useStack,List.map_cons,Atom.act,instanceBin]
  | triple k =>
    obtain _|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩ := s
    · contradiction
    · contradiction
    · contradiction
    cases h;rfl

end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Lifting ordinary EVM edges across substitution. A checked
    relocation may change the contents of registers, never a PC,
    immediate, operand count or code suffix. -/

def cur (a : Input) (q : Cursor) : Cursor := {q with stk := useStack a q.stk}
def mov (a : Input) (u : Move) : Move := {u with point := cur a u.point}
def setEnv (a : Input) (m : Machine) : Machine :=
  ⟨cur a m.atPC,useStack a m.output⟩
def edgeAt (a : Input) (t : Edge) : Edge := ⟨setEnv a t.next, t.gas⟩
def forkAt (a : Input) (t : Harvest.Fork) : Harvest.Fork :=
  ⟨substReg a t.guard,mov a t.yes,mov a t.no⟩

theorem jump {code s fee d m} (issued : Locate.redirect code s fee d = some m)
    (a : Input) : Harvest.transfer code (useStack a s) fee d = some (mov a m) := by
  have h := Locate.issued issued
  unfold Harvest.transfer at h ⊢
  split at h
  next ok => rw [ite_eq_left ok];cases h;rfl
  contradiction

theorem rebased {q : Cursor} {op m} (check : permit op q.stk = true) (go : bump q op = some m)
    (a : Input) : bump (cur a q) op = some (mov a m) := by
  simp only [bump,guard,Option.bind_eq_bind,Option.pure_def] at go ⊢
  split at go
  next fit =>
    simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at go
    obtain ⟨t,r,rest,cut,rfl⟩ := go
    simp only [cur,preserveStack,fit,ite_true,Option.bind_some,action r check a,cut]
    rfl
  contradiction

theorem writeMemory {m e} (go : commit m = some e) (a : Input) :
    commit (setEnv a m) = some (edgeAt a e) := by
  simp only [commit,Option.bind_eq_bind,Option.bind_eq_some_iff] at go
  obtain ⟨rest,found,h⟩ := go
  split at h
  next dst x s eq =>
    simp only [guard,Option.pure_def] at h
    split at h
    next fit =>
      cases h
      simp only [commit,setEnv,cur,found,Option.bind_eq_bind,Option.bind_some,eq,guard,
         useStack,List.map_cons,List.length_map,substReg,fit,true_and,ite_true,Option.pure_def,
         edgeAt,List.map_append,List.map_nil]
    contradiction
  contradiction

def linear (q : Cursor) : Option Move := do
  let op::rest := q.post | none
  if op = 0x56 then Locate.redirected q
  else
    let k ← suggest op rest
    guard (permit k q.stk)
    bump q k

def one (m : Machine) : Option Edge :=
  if m.atPC.post.head? = some 0x52 then commit m
  else (linear m.atPC).map (liftEdge m.output)

theorem moved {c} (k : Schedule c) (f : Frame) {q u}
    (hit : linear q = some u) (a : Input) :
    Takes c f (cur a q) (mov a u) := by
   obtain ⟨pre,_|⟨op,rest⟩,stk⟩ := q
   · contradiction
   simp only [linear] at hit
   split at hit
   next yes =>
      subst op
      simp only [Locate.redirected,guard,Option.bind_eq_bind,Option.pure_def] at hit
      split at hit
      next _ d s =>
         split at hit
         next n =>
            simp only [Option.bind_some] at hit
            exact Walk.goes k f (s:=useStack a s) (by rwa [preserveStack]) (jump hit a)
         contradiction
      contradiction
   next =>
     obtain ⟨v,_,go⟩ := Option.bind_eq_some_iff.mp hit
     simp only [guard,Option.bind_eq_bind,Option.pure_def] at go
     split at go
     next pass => exact Walk.consume k f (rebased pass go a)
     contradiction

theorem routed {c} (k : Schedule c) (f : Frame) {m z}
    (hit : one m = some z) (a : Input) :
    stepTo c f (setEnv a m) (edgeAt a z) := by
  unfold one at hit
  split at hit
  · exact Walk.stored k f (writeMemory hit a)
  obtain ⟨t,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact moved k ((setEnv a m).memory f) ok a

theorem redirects {q r} (given : Locate.choice q = some r) (a : Input) :
    targets (cur a q) = some (forkAt a r) := by
  obtain ⟨pre,_|⟨op,rest⟩,stk⟩ := q
  · contradiction
  simp only [Locate.choice,guard,Option.bind_eq_bind,Option.pure_def] at given
  split at given
  next signal =>
    subst op
    simp only [Option.bind_some] at given
    split at given
    next _ d b s =>
      split at given
      next n =>
        simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at given
        obtain ⟨t,h,rfl⟩ := given
        have raw := jump h a
        simp only [targets,cur,useStack,List.map_cons,List.length_map,substReg,guard,
          ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,n]
        unfold useStack at raw
        rw [raw]
        rfl
      contradiction
    contradiction
  contradiction

def retag (a : Input) : Exit → Exit
  | .panic x => .panic (substReg a x)
  | .give xs => .give (useStack a xs)
  | .refuse => .refuse

theorem reserve (a : Input) (x : Exit) :
    (retag a x).part = x.part := by
  cases x <;> simp [retag,Exit.part,preserveStack]

theorem returns (a : Input) (e : Env) (x : Exit) :
    (retag a x).outcome (image e) = x.outcome (input a e) := by
  cases x with
  | refuse => rfl
  | panic => simp [retag,Exit.outcome,instanceOf]
  | give xs => exact congrArg (fun v => (⟨true,flatten v⟩ : Observation)) (materialize a e xs)

theorem replies (m : Machine) (a : Input) :
    replyAt (setEnv a m) = (replyAt m).map (retag a) := by
  have ok : ((setEnv a m).output.length ≤ 2048 ∧
       verifiedAt (setEnv a m) (.give (setEnv a m).output) = true) ↔
    (m.output.length ≤ 2048 ∧ verifiedAt m (.give m.output) = true) := by
     simp only [setEnv,verifiedAt,cur,Exit.part,preserveStack]
  unfold replyAt
  split
  next yes => rw [ite_eq_left (ok.mp yes)];rfl
  next no => rw [ite_eq_right (mt ok.mpr no)];rfl

theorem finish (m : Machine) (a : Input) :
    recognized (setEnv a m) = (recognized m).map (retag a) := by
  have re := replies m a
  obtain ⟨⟨p,q,s⟩,o⟩ := m
  cases s <;> simp only [recognized,setEnv,cur,useStack,List.map_cons,
     List.map_nil,List.length_map,List.length_cons,List.length_nil,List.isEmpty_map,
     verifiedAt,Exit.part] at re ⊢
  all_goals
    repeat' (split <;> simp_all [retag])

end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Storage is address-qualified and word-indexed. The frame invariant
    tracks even untouched cells; warm slots and refunds are charged by
    the EVM and need not be shared by two different implementations. -/
abbrev Store (α : Type) := Loc → α
abbrev Registers := Store Signal

def initial (l : Layout) : Registers := fun loc => ref (l.idxOf loc)
def put (σ : Store α) (k : Loc) (x : α) : Store α :=
  fun i => if i = k then x else σ i
def view (a : Input) (s : Registers) : Store Word := fun q => (s q).eval a

theorem saving {a : Input} {s : Registers} {key : Loc} {x : Signal} :
    view a (put s key x) = put (view a s) key (x.eval a) := by
  funext i
  unfold view put
  split <;> rfl

theorem first {l : Layout} (ok : l.Valid) {k : Loc} (mem : k ∈ l)
    (w : Journal) (e : Env) : view (atEntry l w e) (initial l) k = field w e.address k := by
  have hi := List.idxOf_lt_length_iff.mpr mem
  exact access ok (List.getElem?_eq_some_iff.mpr ⟨hi,List.getElem_idxOf hi⟩) w e

open SolarTV.Execution

theorem otherWord (s : Slots) (key val i : Word) (h : i ≠ key) :
    slotsRead (slotsWrite s key val) i = slotsRead s i := by
   simp [slotsRead,slotsWrite,Ne.symm h]
   congr 3
   funext p
   by_cases same : p.1 = i
   · simp [same,h]
   simp [same]

def update (w : Journal) (addr : Address) (k : Loc) (x : Word) :=
    Deposit.commit w addr k.1 k.2 x

theorem updated (w : Journal) (addr : Address) (k : Loc) (v : Word) :
    field (update w addr k v) addr = put (field w addr) k v := by
  funext i
  obtain ⟨t,k⟩ := k
  obtain ⟨u,i⟩ := i
  change Gate.readSlot (Deposit.commit w addr t k v) addr u i = _
  have get : account (Deposit.commit w addr t k v) addr =
     RewriteM.change (account w addr) t k v := RewriteM.fetch _ _ _ _ _
  unfold Gate.readSlot
  rw [get]
  by_cases h : i = k
  · subst i
    cases t <;> cases u <;> simp [put,field,Gate.readSlot,RewriteM.change]
  cases t <;> cases u <;> simp [put,h,field,Gate.readSlot,RewriteM.change,otherWord _ _ _ _ h]

def bare (j : Journal) (a : Address) : Account :=
  {account j a with storage:=[],transient:=[]}

def away (j : Journal) (a : Address) : List Account :=
    j.accounts.filter (fun x => x.address != a)

structure Keeps (l : Layout) (a : Address) (w j : Journal) : Prop where
   localFields : bare j a = bare w a
   other : away j a = away w a
   code : (account j a).code = (account w a).code
   lifetime : (account j a).destroyed = (account w a).destroyed
   originals : j.original = w.original
   entries : j.logs = w.logs
   disjoint : ∀ i, i ∉ l → field j a i = field w a i

theorem Keeps.start (l a w) : Keeps l a w w :=
   ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem rest (j : Journal) (a : Address) (k : Loc) (v : Word) :
    away (update j a k v) a = away j a := by
  change away (RewriteM.storeWorld j a k.1 k.2 v) a = _
  simp [away,RewriteM.storeWorld,putAccount,RewriteM.lookupSelf,List.filter_filter]
  cases k.1 <;> rfl

theorem fetch (w : Journal) (a : Address) (k : Loc) (v : Word) :
    account (update w a k v) a = RewriteM.change (account w a) k.1 k.2 v :=
  RewriteM.fetch _ _ _ _ _

theorem Keeps.issue {l a w j k} (live : Keeps l a w j) (key : k ∈ l) (v : Word) :
    Keeps l a w (update j a k v) := by
  refine ⟨?_,(rest j a k v).trans live.other,?_,?_,?_,?_,?_⟩
  · rw [←live.localFields,bare,bare,fetch]
    cases k.1 <;> rfl
  · rw [←live.code,fetch]
    cases k.1 <;> rfl
  · rw [←live.lifetime,fetch]
    cases k.1 <;> rfl
  · unfold update
    rcases k with ⟨_|_,_⟩ <;> exact live.originals
  · unfold update
    rcases k with ⟨_|_,_⟩ <;> exact live.entries
  intro i outside
  have ne : i ≠ k := fun eq => outside (eq.symm ▸ key)
  rw [updated,put,ite_eq_right ne,live.disjoint _ outside]

def touch (j : Journal) (a : Address) (k : Loc) :=
    Gate.readLog j a k.1 k.2

structure Realizes (l : Layout) (e : Env) (w j : Journal) (s : Registers) : Prop where
    survives : Keeps l e.address w j
    values : ∀ i ∈ l, field j e.address i = view (atEntry l w e) s i

theorem entered {l : Layout} (ok : l.Valid) (e : Env) (w : Journal) :
    Realizes l e w w (initial l) :=
  ⟨Keeps.start _ _ _,fun _ h => (first ok h w e).symm⟩

theorem Realizes.read {l e w j s} (h : Realizes l e w j s) (k : Loc) :
    Realizes l e w (touch j e.address k) s := by
  constructor
  · obtain ⟨⟨lo,hi,c,d,o,u,dis⟩,_⟩ := h
    cases k with
    | mk side slot =>
        cases side <;> exact ⟨lo,hi,c,d,o,u,dis⟩
  cases k with
  | mk side slot => cases side <;> exact h.values

theorem Realizes.write {l e w j s k} (h : Realizes l e w j s) (mem : k ∈ l) (v : Signal) :
    Realizes l e w (update j e.address k (v.eval (atEntry l w e))) (put s k v) := by
  refine ⟨h.survives.issue mem _,?_⟩
  intro i key
  rw [updated,saving]
  unfold put
  split
  · rfl
  exact h.values i key

theorem Keeps.carried {l a w j} {code : Bytes} (h : Keeps l a w j)
    (live : Persistent.ready w a code) : Persistent.ready j a code :=
  ⟨h.code.trans live.1,h.lifetime.trans live.2⟩

theorem home {w : Journal} {a : Address} (survival : (account w a).destroyed = false) :
    account (SolarTV.EVM.State.finalize w) a = account w a :=
  Persistent.survives _ _ survival

theorem Keeps.finalized {l a w j} (h : Keeps l a w j) (alive : (account w a).destroyed = false) :
    Keeps l a (SolarTV.EVM.State.finalize w) (SolarTV.EVM.State.finalize j) := by
  have hi := home (h.lifetime.trans alive)
  have lo := home alive
  refine ⟨?_,?_,?_,?_,h.originals,h.entries,?_⟩
  · simpa only [bare,hi,lo] using h.localFields
  · have q := congrArg (List.filter (fun x : Account => !x.destroyed)) h.other
    simpa only [away,SolarTV.EVM.State.finalize,List.filter_filter,Bool.and_comm] using q
  · rw [hi,lo,h.code]
  · rw [hi,lo,h.lifetime]
  intro i outside
  simpa only [field,Gate.readSlot,hi,lo] using h.disjoint i outside

end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Exact state-sensitive observations. Feed a *synthetic* success reply
    to the pure tree comparator. Its first word separates normal success
    from a static-mode fault. The slot vector has fixed length, so return
    data cannot disguise a different poststate. The actual program emits
    neither a flag nor a state vector. -/

inductive Behavior where
  | normal (post : Store Word) (bytes : Bytes)
  | failure (bytes : Bytes)
  | violation

def encode (l : Layout) : Behavior → Observation
   | .violation => ⟨true,[]⟩
   | .failure bs => ⟨false,bs⟩
   | .normal state bs => ⟨true,flatten (0::l.map state) ++ bs⟩

def inspect (l : Layout) (addr : Address) (r : Result) : Option Observation :=
   match r.stop with
   | .outOfGas => none
   | .exception => if r.data.isEmpty then some (encode l .violation) else none
   | .reverted => some (encode l (.failure r.data))
   | .success => some (encode l (.normal (field r.world addr) r.data))

def Describes (l : Layout) (addr : Address) (r : Result) : Behavior → Prop
   | .violation => r.stop = .exception ∧ r.data = []
   | .failure bs => r.stop = .reverted ∧ r.data = bs
   | .normal state bs =>
     r.stop = .success ∧ r.data = bs ∧ ∀ k ∈ l, field r.world addr k = state k

theorem decode {l addr r x} (ok : inspect l addr r = some (encode l x)) :
    Describes l addr r x := by
  have pop (s : Store Word) (b : Bytes) : flatten (0::l.map s) ++ b ≠ [] := by
    intro h
    have t := congrArg List.length h
    rw [List.length_append,byteCount,List.length_cons,List.length_nil] at t
    omega
  cases x <;> cases flag : r.stop <;>
    simp only [Describes,inspect,flag,encode,Option.some.injEq,Observation.mk.injEq,
      reduceCtorEq,  true_and, false_and, pop] at ok ⊢
  all_goals try assumption
  all_goals try (split at ok <;> simp_all)
  case normal.success =>
    rename_i post bytes
    have same : (flatten (0::l.map (field r.world addr))).length =
        (flatten (0::l.map post)).length := by simp only [byteCount,List.length_map,List.length_cons]
    obtain ⟨a,b⟩ := List.append_inj ok same
    have t := Grid.words_unique _ _ a
    exact ⟨b,List.map_inj_left.mp (List.cons.inj t).2⟩

/-- Encode a normal poststate. Reverts do not export any intermediate
    state. A write in a static frame has its own distinct marker. -/
def onExit (l : Layout) (s : Registers) : Exit → Exit
  | .give xs => .give (.literal 0 :: (l.map s ++ xs))
  | x => x

def conclude (state : Store Word) (out : Observation) : Behavior :=
   if out.ok then .normal state out.bytes else .failure out.bytes

def fault := Tree.halt (.give [])

theorem packExit (l : Layout) (s : Registers) (x : Exit) (a : Input) :
   (onExit l s x).outcome a = encode l (conclude (view a s) (x.outcome a)) := by
  cases x with
  | refuse => rfl
  | panic => rfl
  | give xs =>
    simp [onExit,Exit.outcome,encode,conclude,flatten,Signal.eval,Function.comp_def]
    rfl

theorem withJournal {l e w j s} (h : Realizes l e w j s) (out : Observation) :
   encode l (conclude (field j e.address) out) =
   encode l (conclude (view (atEntry l w e) s) out) := by
  have same := List.map_inj_left.mpr h.values
  unfold conclude
  split
  · simp only [encode,same]
  rfl

structure Trim (b : Budget) (gas : Nat) (r : Result) : Prop where
  time : r.work ≤ b.steps
  limit : r.gas ≤ gas
  normal : r.stop ≠ .exception → gas ≤ r.gas + b.gas
  fault : r.stop = .exception → r.gas = 0

def More (b : Budget) (gas : Nat) (r : Result) (l : Layout) (w : Journal)
    (addr : Address) (out : Observation) : Prop :=
    inspect l addr r = some out ∧ Keeps l addr w r.world ∧ Trim b gas r

theorem Trim.add {r : Result} {car fee g b}
    (x : Trim b g r) (price : car ≤ fee) :
    Trim (b.next fee) (g+car) {r with work:=r.work+1} := by
  obtain ⟨time,limit,bound,fault⟩ := x
  exact ⟨by simp [Budget.next];omega,Nat.le_trans limit (Nat.le_add_right _ _),
    fun ne => by have := bound ne;dsimp [Budget.next];omega, fault⟩

theorem Trim.grow {r g b z} (x : Trim b g r) (cost : b.Fits z) : Trim z g r :=
  ⟨Nat.le_trans x.time cost.2,x.limit,fun h =>
   Nat.le_trans (x.normal h) (Nat.add_le_add_left cost.1 _),x.fault⟩

theorem inspect_more {r : Result} (l a) :
    inspect l a {r with work:=r.work+1} = inspect l a r := rfl

end LedgerVM

end
