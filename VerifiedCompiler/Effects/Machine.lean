import VerifiedCompiler.Mappings.Source

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

/-! A trace language for arbitrary, data-dependent storage effects.
    Reads and digests bind registers. Writes see the *current* state.
    No pairwise disequality condition on keys, hash preimages or
    footprints is part of the semantics. A path can revisit a slot,
    even as the result of another read, in either storage bank. -/

abbrev Name := Fin 65536
def bind (a : Input) (r : Name) (v : Word) : Input :=
   fun i => if i = r.val then v else a i

structure Report where
   seen : Layout
   outcome : Behavior

def Report.touch (l : Loc) (r : Report) : Report := {r with seen := l::r.seen}

def Report.attempt (l : Loc) (ro : Bool) (r : Report) : Report :=
  ⟨l::r.seen,if ro then .violation else r.outcome⟩

inductive Plan where
   | finish : Exit → Plan
   | branch : Signal → Plan → Plan → Plan
   | read : Bool → Signal → Name → Plan → Plan
   | write : Bool → Signal → Signal → Plan → Plan
   | digest : Stack → Name → Plan → Plan

def index (t : Bool) (k : Signal) (a : Input) (e : Env) : Loc :=
  (t,k.eval (input a e))

def hash (xs : Stack) (a : Input) (e : Env) : Word :=
  Keccak.hash (flatten (xs.map (Signal.eval (input a e))))

def Plan.eval (e : Env) : Plan → Input → Store Word → Report
  | .finish x,a,s => ⟨[],conclude s (x.outcome (input a e))⟩
  | .branch v y n,a,s =>
      if v.eval (input a e) ≠ 0 then y.eval e a s else n.eval e a s
  | .read t v r p,a,s =>
      let l := index t v a e
      (p.eval e (bind a r (s l)) s).touch l
  | .write t v x p,a,s =>
      let l := index t v a e
      (p.eval e a (put s l (x.eval (input a e)))).attempt l e.isStatic
  | .digest xs r p,a,s =>
      p.eval e (bind a r (hash xs a e)) s

def Report.Local (r : Report) (s : Store Word) :=
   ∀ i, i ∉ r.seen → r.outcome.next s i = s i

theorem touchLocal {r : Report} {s : Store Word} (h : r.Local s) (k : Loc) :
   (r.touch k).Local s :=
  fun i bad => h i (fun mem => bad (List.mem_cons_of_mem _ mem))

theorem attemptLocal {r : Report} {s : Store Word} {k : Loc} {v : Word}
    (h : r.Local (put s k v)) (ro : Bool) : (r.attempt k ro).Local s := by
  intro i absent
  have hn : i ≠ k := fun eq => absent (List.mem_cons.mpr (.inl eq))
  have same := h i (fun mem => absent (List.mem_cons_of_mem _ mem))
  rw [put,ite_eq_right hn] at same
  cases ro
  · cases r with
    | mk list obs =>
       cases obs
       · exact same
       · rfl
       · rfl
  · rfl

theorem localEffect (p : Plan) (e : Env) (a : Input) (s : Store Word) :
    (p.eval e a s).Local s := by
  induction p generalizing a s with
  | finish x =>
     intro i _
     simp only [Plan.eval,conclude]
     split <;> rfl
  | branch v y n ih ig =>
     rw [Plan.eval]
     split
     · exact ih _ _
     exact ig _ _
  | read t v r p ih => exact touchLocal (ih _ _) _
  | write t v x p ih => exact attemptLocal (ih _ _) _
  | digest xs r p ih => exact ih _ _
/-! The symbolic value of a storage slot is a function of the whole
    current store, not a number assigned by an optimizer. The list of
    accesses can contain duplicates. We don't use layout validity or
    an allocation bound on the number of storage slots. -/
def frozenState (s : Store Word) : Registers := fun k => .literal (s k)

theorem enter (L : Layout) (w : Journal) (e : Env) :
    Realizes L e w w (frozenState (field w e.address)) :=
  ⟨Keeps.start _ _ _,fun _ _ => rfl⟩

theorem store (s : Store Word) (l : Loc) (v : Word) :
    frozenState (put s l v) = put (frozenState s) l (.literal v) := by
  funext i
  simp only [frozenState,put]
  split <;> rfl

theorem concrete (a : Input) (s : Store Word) : view a (frozenState s) = s := rfl

theorem twice (a b : Input) (x : Signal) :
    substReg b (substReg a x) = substReg a x := by
  induction x with
  | arg i =>
    rw [substReg]
    split
    · rfl
    next h => rw [substReg,ite_eq_right h]
  | literal => rfl
  | unary k x u => rw [substReg,instanceUn,u]
  | binary k x y u v => rw [substReg,instanceBin,u,v]
  | triple k x y z u v t => rw [substReg,substReg,u,v,t]

theorem twiceStack (a b : Input) (xs : Stack) : useStack b (useStack a xs) = useStack a xs := by
  simp only [useStack,List.map_map,Function.comp_def,twice]

theorem pinned (a b : Input) (m : Machine) : setEnv b (setEnv a m) = setEnv a m := by
  simp only [setEnv,cur,twiceStack]

theorem fixedValue (o : Start) (a : Input) (x : Signal) :
   (substReg a x).eval o.args = x.eval (input a o.environment) := by
   have y := instanceOf o.pin o.environment (substReg a x)
   rw [twice,instanceOf] at y
   exact y.symm

theorem fixedExit (o : Start) (a : Input) (x : Exit) :
   (retag a x).outcome o.args = x.outcome (input a o.environment) := by
   cases x with
   | refuse => rfl
   | panic => simp only [retag,Exit.outcome,fixedValue]
   | give xs =>
      simp only [retag,Exit.outcome,useStack,List.map_map,Function.comp_def,fixedValue]

structure Trace where
   plan : Plan
   bound : Budget
def Trace.add (price : Nat) (z : Trace) := {z with bound := z.bound.next price}

def Agrees (c : Config) (o : Start) (a : Input) (m : Machine)
    (s : Store Word) (b : Budget) (y : Behavior) :=
   ∃ z : Chart, z.bound = b ∧ z.tree.eval o.args = encode o.layout y ∧
     RunsAt c o (setEnv a m) (frozenState s) z

def Models (c : Config) (o : Start) (a : Input) (m : Machine)
    (s : Store Word) (t : Trace) :=
   let r := t.plan.eval o.environment a s
   (∀ i ∈ r.seen, i ∈ o.layout) → Agrees c o a m s t.bound r.outcome

variable {c : Config} {o : Start} {m : Machine} {t : Trace} {s : Store Word} {a : Input}

theorem next (k : Schedule c) {e : Edge} (go : one m = some e)
    (tail : Models c o a e.next s t) : Models c o a m s (t.add e.gas) := by
   intro leaves
   obtain ⟨z,ok,same,hit⟩ := tail leaves
   refine ⟨z.next e.gas,congrArg (Budget.next e.gas) ok,same,?_⟩
   apply advance (edge:=edgeAt a e) _ hit
   rw [pinned,edgeAt,edgeAt,pinned]
   exact routed k o.frame go a

theorem halted (k : Schedule c) {x} (hit : recognized m = some x) :
    Models c o a m s ⟨.finish x,x.budget⟩ := by
  intro _
  have hd : recognized (setEnv a m) = some (retag a x) := by rw [finish,hit];rfl
  refine ⟨_,by simp [returnAt,Exit.budget,reserve],?_,doneAt k o (frozenState s) hd⟩
  change (onExit _ _ _).outcome _ = _
  rw [packExit,fixedExit,concrete]
  rfl
theorem grow {b n : Budget} {y} (run : Agrees c o a m s b y)
    (cap : b.Fits n) : Agrees c o a m s n y := by
  obtain ⟨z,hv,same,run⟩ := run
  subst b
  exact ⟨⟨z.tree,n⟩,rfl,same,weaken run cap rfl⟩

def Trace.splitAt (g : Signal) (x y : Trace) : Trace :=
   ⟨.branch g x.plan y.plan,x.bound.max y.bound⟩

theorem forked {v : Signal} {x y}
    (yes : v.eval (input a o.environment) ≠ 0 → Models c o a m s x)
    (no : v.eval (input a o.environment) = 0 → Models c o a m s y) :
    Models c o a m s (Trace.splitAt v x y) := by
  simp only [Models,Trace.splitAt,Plan.eval]
  by_cases h : v.eval (input a o.environment) = 0
  · simp only [h,ne_eq,not_true_eq_false,ite_false]
    intro lt
    exact grow (no h lt) ⟨Nat.le_max_right _ _,Nat.le_max_right _ _⟩
  simp only [h,ne_eq,not_false_eq_true,ite_true]
  intro lt
  exact grow (yes h lt) ⟨Nat.le_max_left _ _,Nat.le_max_left _ _⟩

abbrev WalkStep := Machine → Option Trace

def choice (loop : WalkStep) (xs : Stack) (r : Harvest.Fork) : Option Trace :=
   let take := fun b : Move => (loop ⟨b.point,xs⟩).map (Trace.add b.cost)
   match fixed r.guard with
   | some true => take r.yes
   | some false => take r.no
   | none => do return .splitAt r.guard (← take r.yes) (← take r.no)

theorem divide (k : Schedule c) {r : Harvest.Fork} {loop : WalkStep}
    (atPC : Locate.choice m.atPC = some r)
    (ih : ∀ {u v}, loop u = some v → Models c o a u s v)
    (cut : choice loop m.output r = some t) : Models c o a m s t := by
  have dispatch := redirects atPC a
  let f := (setEnv a m).memory o.frame
  have route := Walk.divide k f dispatch
  have read : (forkAt a r).guard.eval (image f.environment) =
      r.guard.eval (input a o.environment) := instanceOf a o.environment _
  rw [read] at route
  have step {b : Move} {u}
      (taken : Takes c f (cur a m.atPC) (mov a b))
      (rest : (loop ⟨b.point,m.output⟩).map (Trace.add b.cost) = some u) :
      Models c o a m s u := by
    obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp rest
    intro seen
    obtain ⟨z,hz,hb,live⟩ := ih p seen
    refine ⟨z.next b.cost,congrArg (Budget.next b.cost) hz,hb,?_⟩
    apply advance (edge:=edgeAt a (liftEdge m.output b)) _ live
    rw [pinned,edgeAt,edgeAt,pinned]
    exact taken
  simp only [choice] at cut
  cases h : fixed r.guard with
  | some b =>
    have law := decided h (input a o.environment)
    rw [h] at cut
    cases b
    · exact step (route.2 (Classical.not_not.mp (of_decide_eq_false law))) cut
    exact step (route.1 (of_decide_eq_true law)) cut
  | none =>
    rw [h] at cut
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cut
    obtain ⟨x,hx,y,hy,rfl⟩ := cut
    exact forked (fun ne => step (route.1 ne) hx) (fun eq => step (route.2 eq) hy)
/-! Freshness is checked *only* on the words that survive the
    consuming instruction. A previous word may be captured in its
    arguments but not in a saved memory/stack expression. -/

def absent (r : Name) : Signal → Bool
  | .arg i => decide (i.val ≠ r.val)
  | .literal _ => true
  | .unary _ x => absent r x
  | .binary _ x y => absent r x && absent r y
  | .triple _ x y z => absent r x && absent r y && absent r z

theorem rebase {r : Name} {x : Signal} (free : absent r x = true) (a : Input) (w : Word) :
    substReg (bind a r w) x = substReg a x := by
  induction x with
  | arg i =>
    have := of_decide_eq_true free
    simp only [substReg,bind,ite_eq_right this]
  | literal => rfl
  | unary k x ix => rw [substReg,substReg,ix free]
  | binary k x y ix iy =>
      rw [absent,Bool.and_eq_true] at free
      rw [substReg,substReg,ix free.1,iy free.2]
  | triple k x y z ix iy iz =>
      rw [absent,Bool.and_eq_true,Bool.and_eq_true] at free
      rw [substReg,substReg,ix free.1.1,iy free.1.2,iz free.2]

theorem rebasedStack {r : Name} {xs : Stack} (free : xs.all (absent r) = true)
    (a : Input) (w : Word) : useStack (bind a r w) xs = useStack a xs :=
  List.map_congr_left fun _ h => rebase (List.all_eq_true.mp free _ h) a w

def Room (p : Site) (r : Name) :=
  decide (window r.val) && p.remaining.all (absent r) && p.output.all (absent r)

def here (a : Input) (p : Site) : Site :=
  ⟨p.pre,p.suffix,useStack a p.remaining,useStack a p.output⟩

theorem renew {r : Name} {p : Site} (ok : Room p r = true) (a : Input) (w : Word)
    (op : Byte) :
    setEnv (bind a r w) (p.after op [.arg r]) = (here a p).after op [.literal w] := by
  simp only [Room,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hit : substReg (bind a r w) (.arg r) = .literal w := by
    rw [substReg,ite_eq_left ok.1.1,bind,ite_eq_left rfl]
  have left := rebasedStack ok.1.2 a w
  have right := rebasedStack ok.2 a w
  simp only [setEnv,cur,here,Site.after,List.cons_append,List.nil_append,right]
  simp only [useStack,List.map_cons,hit] at left ⊢
  rw [left]
theorem stackView (o : Start) (a : Input) (xs : Stack) :
    showAt o.environment (useStack o.pin (useStack a xs)) =
      xs.map (Signal.eval (input a o.environment)) := by
  rw [twiceStack,materialize]

theorem literalArgs {p : Site} {op : Byte} {xs : Stack} {r : Registers} {z : Chart}
    (tail : RunsAt c o ((here a p).onOp op ((xs.map (Signal.eval (input a o.environment))).map Signal.literal)) r z) :
    RunsAt c o (setEnv a (p.onOp op xs)) r z := by
  intro j alive n g steps funds
  have same : o.point (setEnv a (p.onOp op xs)) g =
      o.point ((here a p).onOp op ((xs.map (Signal.eval (input a o.environment))).map Signal.literal)) g := by
    simp only [Start.point,Machine.frame,Machine.memory,Cursor.frame,Site.onOp,
      setEnv,cur,here,twiceStack]
    have combine (u : Input) (y v : Stack) : useStack u (y++v) = useStack u y++useStack u v :=
      List.map_append
    have cat (e : Env) (y v : Stack) : showAt e (y++v) = showAt e y++showAt e v :=
      List.map_append
    simp only [combine,cat,twiceStack]
    change place _ _ _ (showAt o.environment (useStack a xs) ++ _) _ = _
    simp only [showAt,useStack,List.map_map,Function.comp_def,substReg,Signal.eval,instanceOf]
  rw [same]
  exact tail j alive n g steps funds
def Trace.observe (side : Bool) (key : Signal) (r : Name) (y : Trace) : Trace :=
   ⟨.read side key r y.plan,y.bound.next 2100⟩

def Trace.assign (side : Bool) (key v : Signal) (y : Trace) : Trace :=
   ⟨.write side key v y.plan,y.bound.next 22100⟩

def Trace.digest (xs : Stack) (r : Name) (y : Trace) : Trace :=
   ⟨.digest xs r y.plan,y.bound.next (30+6*xs.length)⟩

theorem loaded (k : Schedule c) {side key r} {p : Site}
    (room : Room p r = true) (fit : p.remaining.length < 1024)
    (tail : Models c o (bind a r (s (index side key a o.environment)))
       (p.after (readAt side) [.arg r]) s t) :
    Models c o a (p.onOp (readAt side) [key]) s (t.observe side key r) := by
   intro seen
   let l := index side key a o.environment
   have first : l ∈ o.layout := seen l List.mem_cons_self
   obtain ⟨z,hz,y,go⟩ := tail (fun _ h => seen _ (List.mem_cons_of_mem _ h))
   rw [renew room] at go
   refine ⟨z.next 2100,congrArg (Budget.next 2100) hz,y,literalArgs ?_⟩
   exact LedgerVM.load k (p:=here a p) (w:=l.2) (t:=side)
     first (by simpa only [here,preserveStack] using fit) go
theorem written (k : Schedule c) {side} {key value : Signal} {p : Site}
    (fit : p.remaining.length+2 ≤ 1024)
    (tail : Models c o a (p.after (storeAt side) [])
      (put s (index side key a o.environment) (value.eval (input a o.environment))) t) :
    Models c o a (p.onOp (storeAt side) [key,value]) s (t.assign side key value) := by
   intro seen
   let l := index side key a o.environment
   have first : l ∈ o.layout := seen l List.mem_cons_self
   obtain ⟨z,hz,y,go⟩ := tail (fun _ h => seen _ (List.mem_cons_of_mem _ h))
   rw [store] at go
   refine ⟨z.write,congrArg (Budget.next 22100) hz,?_,literalArgs ?_⟩
   · change (Tree.ask frozen fault z.tree).eval o.args =
        encode o.layout (if o.environment.isStatic then .violation else _)
     cases ro : o.environment.isStatic
     · simp only [Tree.eval,Start.args,frameMode,ro,Bool.false_eq_true,ite_false,
          ]
       exact y
     simp only [Tree.eval,Start.args,frameMode,ro,ite_true]
     rfl
   exact guardWrite k (p:=here a p) (t:=side) (w:=l.2) (s:=frozenState s)
      (x:=.literal (value.eval (input a o.environment)))
      first (by simpa only [here,preserveStack] using fit) go
theorem hashed (k : Keyed.Tariff c) {r : Name} {p : Site}
    (room : Room p r = true) (fit : p.remaining.length+2 ≤ 1024)
    (cap : p.output.length < 2048)
    (tail : Models c o (bind a r (hash p.output a o.environment))
       (p.after 0x20 [.arg r]) s t) :
    Models c o a (p.onOp 0x20 [.literal 0,.literal (pointer p.output.length)]) s
        (t.digest p.output r) := by
   intro seen
   obtain ⟨z,hz,y,go⟩ := tail seen
   rw [renew room] at go
   have address : Keccak.hash (flatten ((here a p).output.map (Signal.eval o.args))) =
       hash p.output a o.environment := by
      simp only [here,hash,useStack,List.map_map,Function.comp_def,fixedValue]
   have dig := Keyed.digest k (p:=here a p)
      (by simpa only [here,preserveStack] using fit) (by simpa only [here,preserveStack] using cap)
      address go
   rw [show (here a p).output.length = p.output.length from preserveStack _ _] at dig
   refine ⟨z.next (30+6*p.output.length),congrArg (Budget.next (30+6*p.output.length)) hz,y,literalArgs ?_⟩
   exact dig
end EffectTree
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace PlanEmit

open Emit
open EffectTree (Plan)

abbrev Pool := List EffectTree.Name
def stack (p : Pool) : Stack := p.map Signal.arg

/-- Public inputs are loaded from the real frame. Internal names
    denote stack residents. The DUP limit is independent from the
    1024-word stack limit, and enforced even in operand subtrees. -/
def duplicate (n : Nat) : Piece :=
  if bounded : n < 16 then Atom.code (.dup ⟨n,bounded⟩) else blank

def fetch (p : Pool) (n : Nat) (i : EffectTree.Name) : Piece :=
  if window i then duplicate (n+p.idxOf i) else inputPart [] i

def uses (p : Pool) (n : Nat) (i : EffectTree.Name) : Bool :=
   if window i then decide (i ∈ p ∧ n+p.idxOf i < 16) else true

theorem duplicateExact (n : Nat) : Exact (duplicate n) := by
   rw [duplicate]
   split
   next h =>
     have range : (BitVec.ofNat 8 (128+n)).toNat = 128+n := by
        simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 128+n < 256 by omega)]
     apply goodInst
     change Align.skip (BitVec.ofNat 8 (128+n)) = 0
     rw [Align.skip,range,ite_eq_right (by omega)]
   exact Align.empty

theorem fetched (p n i) : Exact (fetch p n i) := by
   unfold fetch
   split
   · exact duplicateExact _
   exact inputAligned _ _

variable {c : Config} (k : Schedule c) {o : Start} {s : Registers} {a : Input}
    {pool : Pool} {xs data : Stack}
include k

theorem duplicateLaw {i : EffectTree.Name}
    (present : i ∈ pool) (accessible : xs.length+pool.idxOf i < 16)
    (fit : xs.length+pool.length < 1024) :
    Block c o s (duplicate (xs.length+pool.idxOf i)) (useStack a (xs++stack pool))
       (substReg a (.arg i)::useStack a (xs++stack pool)) data data := by
   rw [duplicate,dite_eq_left accessible]
   apply ordinary
   apply Runs.pure
   refine Tape.duplicate k.toTariff ⟨_,accessible⟩ _ _ ?_ ?_
   · simpa only [showStack,useStack,List.length_map,List.length_append,stack] using fit
   have h : pool[pool.idxOf i]? = some i := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr present),
        List.getElem_idxOf]
   simp only [showStack,useStack,List.getElem?_map,
     List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
     stack,h,Option.map_some]

theorem source (i : EffectTree.Name) (out : ¬window i.val)
    (fit : xs.length+1 < 1024) :
    Block c o s (inputPart [] i) xs (.arg i::xs) data data := by
   rw [inputPart]
   split
   next h => exact fromArg k _ h fit
   next h =>
     unfold window at out
     have huge : top < i.val := by omega
     rw [ite_eq_right (show ¬i.val < top by omega)]
     split
     next eq =>
       rw [show Signal.arg i = coin from congrArg Signal.arg (Fin.ext eq)]
       exact amount k (by omega)
     next ne =>
       split
       next eq =>
         rw [show Signal.arg i = width from congrArg Signal.arg (Fin.ext eq)]
         exact Emit.size k (by omega)
       next neq =>
         have v : Signal.arg i = headWord := congrArg Signal.arg
           (Fin.ext (by simp;unfold cap top bottom at *;omega))
         rw [v]; exact Emit.peek k fit

theorem value (i : EffectTree.Name) (safe : uses pool xs.length i = true)
    (fit : xs.length+pool.length+1 < 1024) :
    Block c o s (fetch pool xs.length i) (useStack a (xs++stack pool))
       (substReg a (.arg i)::useStack a (xs++stack pool)) data data := by
   rw [fetch]
   by_cases h : window i.val
   · rw [uses,ite_eq_left h,decide_eq_true_eq] at safe
     rw [ite_eq_left h]
     exact duplicateLaw k safe.1 safe.2 (by omega)
   rw [ite_eq_right h,substReg,ite_eq_right h]
   exact source k i h (by simp only [useStack,List.length_map,List.length_append,stack];omega)

omit k

def gen (pool : Pool) : Nat → Signal → Piece
  | n,.arg i => fetch pool n i
  | _,.literal x => push x
  | n,.unary op x => (gen pool n x).join (inst op.code op.gas)
  | n,.binary op x y => ((gen pool n y).join (gen pool (n+1) x)).join (inst op.code op.gas)
  | n,.triple op x y z =>
    (((gen pool n z).join (gen pool (n+1) y)).join (gen pool (n+2) x)).join (inst op.code op.gas)

def bound (p : Pool) : Nat → Signal → Bool
  | n,.arg i => uses p n i
  | _,.literal _ => true
  | n,.unary _ x => bound p n x
  | n,.binary _ x y => bound p (n+1) x && bound p n y
  | n,.triple _ x y z => bound p (n+2) x && bound p (n+1) y && bound p n z

theorem okCode (p : Pool) (n : Nat) (e : Signal) : Exact (gen p n e) := by
  induction e generalizing n with
  | arg i => exact fetched _ _ _
  | literal x => exact goodPush x
  | unary k x ix => exact (ix n).join (goodInst _ _ (by cases k <;> decide))
  | binary k x y ix iy => exact ((iy n).join (ix (n+1))).join (goodInst _ _ (by cases k <;> decide))
  | triple k x y z ix iy iz =>
    exact (((iz n).join (iy (n+1))).join (ix (n+2))).join (goodInst _ _ (by cases k <;> decide))

include k

theorem expression (e : Signal)
    (refs : bound pool xs.length e = true) (room : xs.length+pool.length+e.depth < 1024) :
    Block c o s (gen pool xs.length e) (useStack a (xs++stack pool))
       (substReg a e :: useStack a (xs++stack pool)) data data := by
  induction e generalizing xs with
  | arg i => exact value k i refs room
  | literal x =>
    exact lit k x (by simp only [useStack,List.length_map,List.length_append,stack];omega)
  | unary op x ix =>
      have := depth_pos x
      simp only [Signal.depth] at room
      apply liftStack (x:=.unary op (substReg a x)) (by rw [Signal.eval,substReg,unaryEq])
      refine (ix refs room).join (ordinary ?_)
      exact Runs.pure _ (Unary.acts k op _ _ (by simp [useStack,stack];omega))
  | binary op x y ix iy =>
      obtain ⟨xok,yok⟩ := (Bool.and_eq_true _ _).mp refs
      have := depth_pos x
      simp only [Signal.depth] at room
      apply liftStack (x:=.binary op (substReg a x) (substReg a y)) (by rw [Signal.eval,substReg,binaryEq])
      refine ((iy (xs:=xs) yok (by omega)).join
        (ix (xs:=y::xs) xok (by simp;omega))).join (ordinary ?_)
      exact Runs.pure _ (Binary.acts k op _ _ _ (by simp [stack];omega))
  | triple op x y z ix iy iz =>
      simp only [bound,Bool.and_eq_true] at refs
      obtain ⟨⟨xok,yok⟩,zok⟩ := refs
      have := depth_pos x
      simp only [Signal.depth] at room
      refine (((iz (xs:=xs) zok (by omega)).join
        (iy (xs:=z::xs) yok (by simp;omega))).join
        (ix (xs:=y::z::xs) xok (by simp;omega))).join (ordinary ?_)
      exact Runs.pure _ (Triple.acts k op _ _ _ _ (by simp [stack];omega))
omit k

def accepts (p : Pool) (n : Nat) (x : Signal) :=
  bound p n x && decide (n+p.length+x.depth < 1024)

def spill (p : Pool) : Nat → Stack → Piece
  | _,[] => blank
  | n,x::xs =>
     (((gen p 0 x).join (push (pointer n))).join (WordVM.write n)).join (spill p (n+1) xs)

theorem spillExact (p : Pool) (xs : Stack) (n : Nat) : Exact (spill p n xs) := by
  induction xs generalizing n with
  | nil => exact Align.empty
  | cons x xs ih =>
    exact (((okCode _ _ _).join (goodPush _)).join (goodInst _ _ (by decide))).join (ih (n+1))

include k

theorem staged (items : Stack) (valid : items.all (accepts pool 0) = true)
    (fit : pool.length+2 < 1024) (cap : data.length+items.length ≤ 2048) :
    Block c o s (spill pool data.length items)
      (useStack a (stack pool)) (useStack a (stack pool))
      (useStack a data) (useStack a (data++items)) := by
  induction items generalizing data with
  | nil =>
     rw [List.append_nil]
     exact stay
  | cons x xs ih =>
     simp only [List.all_cons,Bool.and_eq_true,accepts,decide_eq_true_eq] at valid
     rw [List.length_cons] at cap
     obtain ⟨⟨refs,room⟩,rest⟩ := valid
     have step := ih (data:=data++[x]) rest (by simp;omega)
     rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at step
     have mem := remember k (a:=useStack a data) (xs:=useStack a (stack pool))
        (s:=s) (o:=o) (substReg a x)
        (by rw [preserveStack];omega)
        (by simp only [preserveStack,stack,List.length_map];omega)
     rw [preserveStack] at mem
     rw [spill]
     refine (((expression (s:=s) (o:=o) (data:=useStack a data) (a:=a)
        (pool:=pool) (xs:=[]) k x refs room).join
        (lit k (pointer data.length) (by simp [useStack,stack];omega))).join mem).join ?_
     simpa only [useStack,List.map_append,List.map_cons,List.map_nil] using step
omit k

def prepend (x : Piece) (t : EffectTree.Trace) : EffectTree.Trace :=
   ⟨t.plan,⟨x.gas+t.bound.gas,x.steps+t.bound.steps⟩⟩

theorem twice (x y : Piece) (t : EffectTree.Trace) :
    prepend x (prepend y t) = prepend (x.join y) t := by
  simp [prepend,Piece.join,Nat.add_assoc]

theorem joined {x : Piece} {ys ds : Stack} {pre post : Bytes} {u : Store Word}
    {t : EffectTree.Trace}
    (h : Block c o (EffectTree.frozenState u) x
       (useStack a xs) (useStack a ys) (useStack a data) (useStack a ds))
    (remain : EffectTree.Models c o a (pcAt (pre++x.bytes) post ys ds) u t) :
    EffectTree.Models c o a (pcAt pre (x.bytes++post) xs data) u (prepend x t) := by
  intro seen
  obtain ⟨z,eq,y,go⟩ := remain seen
  exact ⟨goal x z,by simp only [goal,prepend,eq],y,h pre post z go⟩

theorem prependInst (op : Byte) (fee : Nat) (t : EffectTree.Trace) :
    prepend (inst op fee) t = t.add fee := rfl

theorem stepRead (side : Bool) (key : Signal) (r : EffectTree.Name) (t : EffectTree.Trace) :
    (t.observe side key r).bound = ⟨2100+t.bound.gas,1+t.bound.steps⟩ := rfl

def pushes (x y : Word) := (push y).join (push x)

theorem exactPush (x y : Word) : Exact (pushes x y) := (goodPush _).join (goodPush _)

include k in
theorem pushBoth (x y : Word) (room : xs.length+2 ≤ 1024) :
   Block c o s (pushes x y) (useStack a xs) (useStack a (.literal x :: .literal y :: xs))
      data data :=
   (lit k y (by rw [preserveStack];omega)).join
         (lit k x (by simp only [List.length_cons,preserveStack];omega))
end PlanEmit
end LedgerVM

end
