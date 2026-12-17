import VerifiedCompiler.State.Journal

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Resource accounting for a state transformer. Instructions may change
    the journal, warm slots and earn or remove refunds. Execution is on
    the live bytes and never on a caller-supplied register trace. -/
structure Chart where
  tree : Tree
  bound : Budget

def Chart.next (charge : Nat) (z : Chart) := Chart.mk z.tree (z.bound.next charge)
def Chart.splitAt (x : Signal) (l r : Chart) : Chart :=
    ⟨.ask x l.tree r.tree,l.bound.max r.bound⟩
def returnAt (l : Layout) (s : Registers) (x : Exit) : Chart :=
    ⟨.halt (onExit l s x), x.budget⟩

structure Start where
   layout : Layout
   journal : Journal
   frame : Frame

namespace Start
def environment (o : Start) := o.frame.environment
def owner (o : Start) := o.environment.address
def pin (o : Start) := start o.layout o.journal o.environment
def args (o : Start) := atEntry o.layout o.journal o.environment
def point (o : Start) (m : Machine) (gas : Nat) :=
    (setEnv o.pin m).frame o.frame gas
def has (o : Start) := Realizes o.layout o.environment o.journal
def Fits (o : Start) (z : Chart) (gas : Nat) (r : Result) :=
   More z.bound gas r o.layout o.journal o.owner (z.tree.eval o.args)
end Start

def RunsAt (cfg : Config) (o : Start) (m : Machine) (s : Registers) (z : Chart) :=
   ∀ (j : Journal), o.has j s → ∀ n g, z.bound.steps ≤ n → z.bound.gas ≤ g →
     ∃ r, run n cfg j (o.point m g) = .ok r ∧ o.Fits z g r

theorem doneAt {c : Config} (k : Schedule c) (o : Start) {m x} (s : Registers)
    (ok : recognized m = some x) : RunsAt c o m s (returnAt o.layout s x) := by
  intro j live n g hn hg
  change x.budget.steps ≤ n at hn
  change x.budget.gas ≤ g at hg
  have hit : recognized (setEnv o.pin m) = some (retag o.pin x) := by
    rw [finish,ok];rfl
  have ends := Halt.halted k o.frame hit j (g-x.budget.gas) (n-x.budget.steps)
  have cost : (retag o.pin x).budget = x.budget := by simp [Exit.budget,reserve]
  rw [cost,Nat.sub_add_cancel hn,Nat.sub_add_cancel hg,returns] at ends
  refine ⟨_,ends,?_,live.survives,?_⟩
  · change inspect _ _ _ = some ((onExit o.layout s x).outcome o.args)
    rw [packExit,Start.args,←withJournal live]
    change inspect o.layout o.owner
      ⟨if (x.outcome o.args).ok then .success else .reverted,
         (x.outcome o.args).bytes,j,g-x.budget.gas,x.budget.steps⟩ = _
    change _ = some (encode o.layout (conclude (field j o.owner) (x.outcome o.args)))
    cases hm : (x.outcome o.args).ok <;> simp only [inspect,conclude,hm,Bool.false_eq_true,↓reduceIte]
  refine ⟨(Nat.le_refl _),Nat.sub_le _ _,fun _ => Nat.le_of_eq (Nat.sub_add_cancel hg).symm,?_⟩
  dsimp only
  split <;> intro eq <;> contradiction

theorem advance {c} {o : Start} {m s z} {edge : Edge}
    (head : stepTo c o.frame (setEnv o.pin m) (edgeAt o.pin edge))
    (tail : RunsAt c o edge.next s z) :
    RunsAt c o m s (z.next edge.gas) := by
  intro j live n g hn hg
  change 1 + z.bound.steps ≤ n at hn
  change edge.gas + z.bound.gas ≤ g at hg
  obtain _|n := n
  · omega
  obtain ⟨r,hit,t,b,f⟩ := tail j live n (g-edge.gas) (by omega) (by omega)
  have done := (head j (g-edge.gas)).continueRun n hit
  simp only [edgeAt,Nat.sub_add_cancel (show edge.gas ≤ g by omega)] at done
  refine ⟨_,done,t,b,?_⟩
  have a := f.add (Nat.le_refl edge.gas)
  rw [Nat.sub_add_cancel (by omega)] at a
  exact a

theorem weaken {c o m s x} {y : Chart} (prev : RunsAt c o m s x) (fits : x.bound.Fits y.bound)
    (same : x.tree.eval o.args = y.tree.eval o.args) : RunsAt c o m s y := by
  intro j live n g hn hg
  obtain ⟨r,hit,obs,rest,fee⟩ := prev j live n g (Nat.le_trans fits.2 hn) (Nat.le_trans fits.1 hg)
  exact ⟨r,hit,obs.trans (congrArg some same),rest,fee.grow fits⟩

theorem fork {c} {o : Start} {m s x y} (v : Signal)
    (trueSide : v.eval o.args ≠ 0 → RunsAt c o m s x)
    (falseSide : v.eval o.args = 0 → RunsAt c o m s y) :
    RunsAt c o m s (Chart.splitAt v x y) := by
  by_cases h : v.eval o.args = 0
  · exact weaken (falseSide h) ⟨Nat.le_max_right _ _,Nat.le_max_right _ _⟩
      (by simp only [Chart.splitAt,Tree.eval,ite_eq_left h])
  exact weaken (trueSide h) ⟨Nat.le_max_left _ _,Nat.le_max_left _ _⟩
      (by simp only [Chart.splitAt,Tree.eval,ite_eq_right h])

theorem link {c} {o : Start} {m s} {nxt : Machine} {regs} {fee : Nat} {z : Chart}
    (head : ∀ j, o.has j s → ∀ g, fee ≤ g →
      ∃ j' cost, cost ≤ fee ∧ o.has j' regs ∧
        instruction c j (o.point m g) = .ok (.next j' (o.point nxt (g-cost))))
    (tail : RunsAt c o nxt regs z) :
    RunsAt c o m s (z.next fee) := by
  intro j live n g hn hg
  change 1+z.bound.steps ≤ n at hn
  change fee+z.bound.gas ≤ g at hg
  obtain _|n := n
  · omega
  obtain ⟨j',cost,cap,next,step⟩ := head j live g (by omega)
  obtain ⟨r,hit,t,b,f⟩ := tail j' next n (g-cost) (by omega) (by omega)
  rw [run_next n step,hit]
  refine ⟨{r with work:=r.work+1},rfl,t,b,?_⟩
  have a := f.add cap
  rw [Nat.sub_add_cancel (by omega)] at a
  exact a

def splitCall (loop : Machine → Option Chart) (ys : Stack) (r : Harvest.Fork) : Option Chart :=
   let branch := fun j : Move => (loop ⟨j.point,ys⟩).map (Chart.next j.cost)
   match fixed r.guard with
   | some true => branch r.yes
   | some false => branch r.no
   | none => do return .splitAt r.guard (← branch r.yes) (← branch r.no)

theorem cond {c} (k : Schedule c) {o : Start} {m : Machine} {s z r}
    (atFork : Locate.choice m.atPC = some r) (loop : Machine → Option Chart)
    (ih : ∀ {q v}, loop q = some v → RunsAt c o q s v)
    (hit : splitCall loop m.output r = some z) : RunsAt c o m s z := by
  have refitted := redirects atFork o.pin
  let f := (setEnv o.pin m).memory o.frame
  have sides := Walk.divide k f refitted
  have marker : (forkAt o.pin r).guard.eval (image f.environment) =
      r.guard.eval o.args := instanceOf o.pin o.environment _
  rw [marker] at sides
  have step {t : Move} {y}
      (a1 : Takes c f (cur o.pin m.atPC) (mov o.pin t))
      (a2 : (loop ⟨t.point,m.output⟩).map (Chart.next t.cost) = some y) :
      RunsAt c o m s y := by
    obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp a2
    exact advance (edge:=liftEdge m.output t) a1 (ih ok)
  simp only [splitCall] at hit
  cases h : fixed r.guard with
  | some b =>
    have const := decided h o.args
    cases b
    · rw [h] at hit
      exact step (sides.2 (Classical.not_not.mp (of_decide_eq_false const))) hit
    · rw [h] at hit
      exact step (sides.1 (of_decide_eq_true const)) hit
  | none =>
    rw [h] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨l,lh,rh,rr,rfl⟩ := hit
    exact fork _ (fun ne => step (sides.1 ne) lh) (fun eq => step (sides.2 eq) rr)

end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! SLOAD and TLOAD consult the evolving journal, not a snapshot.
    A subsequent read sees a store in the same frame. -/
structure Site where
  pre : Bytes
  suffix : Bytes
  remaining : Stack
  output : Stack

def Site.onOp (p : Site) (op : Byte) (args : Stack) : Machine :=
   ⟨⟨p.pre,op::p.suffix,args ++ p.remaining⟩,p.output⟩
def Site.after (p : Site) (op : Byte) (xs : Stack) : Machine :=
   ⟨⟨p.pre++[op],p.suffix,xs ++ p.remaining⟩,p.output⟩

def readAt (side : Bool) := Gate.load side
def storeAt (side : Bool) := Deposit.tag side

def Site.mem (p : Site) (o : Start) :=
   stamped o.frame (showAt o.environment (useStack o.pin p.output))
def Site.stk (p : Site) (o : Start) :=
   showAt o.environment (useStack o.pin p.remaining)

theorem Site.fits (p : Site) (o : Start) :
    (p.stk o).length = p.remaining.length := by rw [Site.stk,count,preserveStack]
theorem Site.env (p : Site) (o : Start) :
    (p.mem o).environment = o.environment := rfl

variable {c : Config} (k : Schedule c) {o : Start} {p : Site} {s : Registers}
   {z : Chart} {t : Bool} {w : Word}
include k

theorem load (key : (t,w) ∈ o.layout) (room : p.remaining.length < 1024)
    (tail : RunsAt c o (p.after (readAt t) [s (t,w)]) s z) :
    RunsAt c o (p.onOp (readAt t) [.literal w]) s (z.next 2100) := by
  apply link _ tail
  intro j live gas enough
  let price := Gate.readCost j o.owner t w
  have cap : price ≤ 2100 := Gate.costBound _ _ _ _
  refine ⟨touch j o.owner (t,w),price,cap,Realizes.read live _,?_⟩
  have h := Gate.loadStep k.toPrices j (p.mem o) p.pre p.suffix (p.stk o)
      (gas-price) t w (by rwa [p.fits])
  change instruction c j
     (place (p.mem o) p.pre (readAt t::p.suffix) (w::p.stk o) (gas-price+price)) =
       .ok (.next (touch j o.owner (t,w))
       (place (p.mem o) (p.pre++[readAt t]) p.suffix
         (field j o.owner (t,w)::p.stk o) (gas-price))) at h
  have eq : field j o.owner (t,w) =
      (substReg o.pin (s (t,w))).eval (image o.environment) :=
    (Realizes.values live _ key).trans (instanceOf o.pin o.environment _).symm
  rw [Nat.sub_add_cancel (Nat.le_trans cap enough),eq] at h
  exact h

theorem stepWrite (x : Signal) (room : p.remaining.length+2 ≤ 1024)
    (j : Journal) (g : Nat) (t : Bool) (w : Word) :
   instruction c j (o.point (p.onOp (storeAt t) [.literal w,x]) g) =
      Deposit.effect j o.environment t w (x.eval o.args)
        (p.mem o) p.pre p.suffix (p.stk o) g := by
  have h := Deposit.actual k.toPrices.toPlus.toTable j (p.mem o) p.pre p.suffix
    (p.stk o) g t w ((substReg o.pin x).eval (image o.environment)) (by rwa [p.fits])
  have eq : (substReg o.pin x).eval (image o.environment) = x.eval o.args :=
    instanceOf o.pin o.environment _
  conv at h => rhs;rw [eq]
  exact h

theorem stored {x : Signal} (key : (t,w) ∈ o.layout)
    (room : p.remaining.length+2 ≤ 1024) (allowed : o.environment.isStatic = false)
    (tail : RunsAt c o (p.after (storeAt t) []) (put s (t,w) x) z) :
    RunsAt c o (p.onOp (storeAt t) [.literal w,x]) s (z.next 22100) := by
  apply link _ tail
  intro j live gas enough
  let v := x.eval o.args
  let fee := (Deposit.fee j o.owner t w v).gas
  have cap : fee ≤ 22100 := Deposit.charge _ _ _ _ _
  refine ⟨update j o.owner (t,w) v,fee,cap,Realizes.write live key x,?_⟩
  rw [stepWrite k x room,Deposit.effect]
  have pen : gas ≤ 2300 ↔ False := iff_false_intro (by omega)
  have short : ¬ gas < (Deposit.fee j o.environment.address t w (x.eval o.args)).gas :=
     Nat.not_lt_of_ge (Nat.le_trans cap enough)
  simp only [allowed,Bool.false_eq_true,ite_false,pen,decide_false,Bool.and_false,short]
  rfl

def Chart.write (z : Chart) := Chart.mk (.ask frozen fault z.tree) (z.bound.next 22100)

theorem guardWrite {x : Signal} (key : (t,w) ∈ o.layout)
    (room : p.remaining.length+2 ≤ 1024)
    (tail : RunsAt c o (p.after (storeAt t) []) (put s (t,w) x) z) :
    RunsAt c o (p.onOp (storeAt t) [.literal w,x]) s z.write := by
   cases ok : o.environment.isStatic with
   | false =>
      apply weaken (stored k key room ok tail)
      · exact ⟨(Nat.le_refl _),(Nat.le_refl _)⟩
      simp only [Chart.next,Chart.write,Tree.eval,Start.args,frameMode,ok,
         Bool.false_eq_true,ite_false,ite_true]
   | true =>
      intro j live n g hn hg
      change 1+z.bound.steps ≤ n at hn
      obtain _|n := n
      · omega
      have step := stepWrite k (o:=o) x room j g t w
      rw [Deposit.effect,ite_eq_left ok] at step
      have run := run_done n step
      refine ⟨_,run,?_,live.survives,?_⟩
      · simp only [Chart.write,Tree.eval,Start.args,frameMode,ok,ite_true]
        rfl
      exact ⟨Nat.le_add_right _ _,Nat.zero_le _,fun ne => False.elim (ne rfl),fun _ => rfl⟩

end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Extend the partially specified instruction tariff on the exact
    bytecodes used here. The storage machinery separately accounts for
    cold loads, resets, net metering and the re-entrancy sentry. -/
open Gate
structure Fees (c : Config) : Prop extends Schedule c where
  stop : available c 0 = opInfo 0 0 0
  selfAddress : available c 0x30 = opInfo 2 0 1
  origin : available c 0x32 = opInfo 2 0 1
  caller : available c 0x33 = opInfo 2 0 1
  memRead : available c 0x51 = opInfo 3 1 1

def opPrice (n : Nat) : Opcode :=
  if n = 0 ∨ n = 0x30 ∨ n = 0x32 ∨ n = 0x33 ∨ n = 0x51 then
    if n = 0 then opInfo 0 0 0
    else if n = 0x51 then opInfo 3 1 1
    else opInfo 2 0 1
  else price n

def profile (root : Address) : Config :=
  {fork:=.osaka,root,opcodes:=(List.range 256).map opPrice}

theorem priceAt (root : Address) (n : Nat) (hi : n < 256) :
    available (profile root) n = opPrice n := by
  simp [profile,available,hi]

theorem inherited (root : Address) : Series.Tariff (profile root) := by
  have active : ∀ n, 1 ≤ n → n ≤ 32 → available (profile root) (0x5f+n) = opInfo 3 0 1 := by
    intro n lo hi
    rw [priceAt _ _ (by omega)]
    have h : ∀ i : Fin 32, opPrice (0x5f+(i.val+1))=opInfo 3 0 1 := by decide +kernel
    simpa [Nat.sub_add_cancel lo] using h ⟨n-1,by omega⟩
  have book : Book (profile root) := by
    refine ⟨rfl,?_,active,?_,?_,?_,?_,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  have tab : Deposit.Table (profile root) := by
    refine ⟨book,?_⟩
    intro t
    cases t with
    | false => exact ⟨5000,priceAt root 0x55 (by decide)⟩
    | true => exact ⟨100,priceAt root 0x5d (by decide)⟩
  have plus : Plus (profile root) := ⟨tab,priceAt root 0x80 (by decide)⟩
  have gets : ∀ t, ∃ cost, available (profile root) (Gate.load t).toNat = opInfo cost 1 1 := by
    intro t
    cases t with
    | false => exact ⟨2100,priceAt root 0x54 (by decide)⟩
    | true => exact ⟨100,priceAt root 0x5c (by decide)⟩
  have gate : Prices (profile root) := by
    refine ⟨plus,?_,?_,?_,?_,?_,?_,?_,?_,gets,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  have more : Fused.Table (profile root) := by
    refine ⟨gate,?_,?_,?_,?_,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  refine ⟨more,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt _ _ (by decide)];rfl

theorem original (root : Address) : Tape.Tariff (profile root) := by
  refine ⟨inherited root,?_,?_,?_⟩
  · intro n
    rw [priceAt root _ (by omega)]
    rw [opPrice,ite_eq_right (by omega),price,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show 128+n.val-128=n.val by omega]
  · intro n
    rw [priceAt root _ (by omega)]
    rw [opPrice,ite_eq_right (by omega),price,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show 144+n.val-144=n.val by omega]
  · exact priceAt root 80 (by decide)

theorem prices (root : Address) : Native.Tariff (profile root) :=
  ⟨original root,priceAt root 0x11 (by decide),priceAt root 0x15 (by decide)⟩

theorem oldRules (root : Address) : Schedule (profile root) := by
  refine ⟨prices root,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt root _ (by decide)];rfl

theorem realized (r : Address) : Fees (profile r) := by
  refine ⟨oldRules r,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt r _ (by decide)];rfl

theorem emptyReturn {c} (k : Fees c) {o : Start} {p : Site} {s : Registers}
    (room : p.remaining.length ≤ 1024) :
    RunsAt c o (p.onOp 0 []) s ⟨.halt (onExit o.layout s (.give [])),⟨0,1⟩⟩ := by
  intro j live n g hn _
  obtain _|n := n
  · contradiction
  have run0 := headStep k.toBook j (p.mem o) p.pre p.suffix (p.stk o) g 0 0 0 0
      k.stop (Nat.zero_le _) (by simpa only [p.fits,Nat.sub_zero,Nat.add_zero] using room)
  have step : instruction c j (o.point (p.onOp 0 []) g) =
      .ok (.done ⟨.success,[],j,g,0⟩) := run0
  refine ⟨_,run_done n step,?_,live.survives,(Nat.le_refl _),(Nat.le_refl _),fun _ => (Nat.le_refl _),?_⟩
  · change _ = some ((onExit o.layout s (.give [])).outcome o.args)
    rw [packExit,Start.args,←withJournal live]
    rfl
  intro h;contradiction
end LedgerVM

end
