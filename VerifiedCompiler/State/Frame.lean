import VerifiedCompiler.State.Storage

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Semantic decoding on the concrete code. A load or store is admitted
    only when its exact slot belongs to the declared footprint. Failure to
    find an instruction is not a successful compilation. -/
abbrev Scan := Registers → Machine → Option Chart

def readNext (l : Layout) (go : Scan) (s : Registers) (m : Machine) (t : Bool) :
    Option Chart := do
  let op::tail := m.atPC.post | none
  let .literal w::rest := m.atPC.stk | none
  guard (op = readAt t ∧ rest.length < 1024 ∧ (t,w) ∈ l)
  let p : Site := ⟨m.atPC.pre,tail,rest,m.output⟩
  return (← go s (p.after op [s (t,w)])).next 2100

def storeNext (l : Layout) (go : Scan) (s : Registers) (m : Machine) (t : Bool) :
    Option Chart := do
  let op::tail := m.atPC.post | none
  let .literal w::x::rest := m.atPC.stk | none
  guard (op = storeAt t ∧ rest.length+2 ≤ 1024 ∧ (t,w) ∈ l)
  let p : Site := ⟨m.atPC.pre,tail,rest,m.output⟩
  return (← go (put s (t,w) x) (p.after op [])).write

def ending (l : Layout) (s : Registers) (m : Machine) : Option Chart := do
  let op::_ := m.atPC.post | none
  guard (op = 0 ∧ m.atPC.stk.length ≤ 1024)
  return ⟨.halt (onExit l s (.give [])),⟨0,1⟩⟩

def Does (cfg : Config) (o : Start) (go : Scan) :=
  ∀ {s m z}, go s m = some z → RunsAt cfg o m s z

namespace Decode
variable {c : Config} (k : Fees c) {o : Start} {go : Scan}
    (ih : Does c o go) {s : Registers} {m : Machine} {t : Bool} {z : Chart}
include k ih

theorem read (h : readNext o.layout go s m t = some z) : RunsAt c o m s z := by
  obtain ⟨⟨pre,_|⟨op,tail⟩,stk⟩,out⟩ := m
  · contradiction
  simp only [readNext,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next _ w rest =>
    split at h
    next good =>
      obtain ⟨rfl,cap,key⟩ := good
      simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨x,valid,rfl⟩ := h
      exact load k.toSchedule (p:=⟨pre,tail,rest,out⟩) key cap (ih valid)
    contradiction
  contradiction

theorem store (h : storeNext o.layout go s m t = some z) : RunsAt c o m s z := by
  obtain ⟨⟨pre,_|⟨op,tail⟩,stk⟩,out⟩ := m
  · contradiction
  simp only [storeNext,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next _ w x rest =>
    split at h
    next good =>
      obtain ⟨rfl,cap,key⟩ := good
      simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨a,valid,rfl⟩ := h
      exact guardWrite k.toSchedule (p:=⟨pre,tail,rest,out⟩) (x:=x) key cap (ih valid)
    contradiction
  contradiction

omit ih in
theorem endOf (h : ending o.layout s m = some z) : RunsAt c o m s z := by
  obtain ⟨⟨pre,_|⟨op,tail⟩,stk⟩,out⟩ := m
  · contradiction
  simp only [ending,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next good =>
    obtain ⟨rfl,cap⟩ := good
    cases h
    exact emptyReturn k (p:=⟨pre,tail,stk,out⟩) cap
  contradiction
end Decode

/-- Refuse any unexplored jump or unmodeled path. Fuel is used to
    discover a finite certificate, not to bound the theorem's calls. -/
def explore (l : Layout) : Nat → Scan
  | 0,s,m => (recognized m).map (returnAt l s)
  | n+1,s,m =>
    let go := explore l n
    match recognized m with
    | some x => some (returnAt l s x)
    | none =>
      match one m with
      | some e => (go s e.next).map (Chart.next e.gas)
      | none =>
        match m.atPC.post.head? with
        | some 0x00 => ending l s m
        | some 0x54 => readNext l go s m false
        | some 0x5c => readNext l go s m true
        | some 0x55 => storeNext l go s m false
        | some 0x5d => storeNext l go s m true
        | _ => do splitCall (go s) m.output (← Locate.choice m.atPC)

theorem validate {c} (k : Fees c) (o : Start) (n : Nat) :
    Does c o (explore o.layout n) := by
  induction n with
  | zero =>
     intro s m z h
     obtain ⟨a,b,rfl⟩ := Option.map_eq_some_iff.mp h
     exact doneAt k.toSchedule o s b
  | succ n ih =>
    intro s m z found
    rw [explore] at found
    split at found
    next x h =>
      cases found
      exact doneAt k.toSchedule o s h
    next =>
      split at found
      next edge hit =>
        obtain ⟨t,good,rfl⟩ := Option.map_eq_some_iff.mp found
        exact advance (routed k.toSchedule o.frame hit o.pin) (ih good)
      next =>
        split at found
        · exact Decode.endOf k found
        · exact Decode.read k ih found
        · exact Decode.read k ih found
        · exact Decode.store k ih found
        · exact Decode.store k ih found
        obtain ⟨r,ok,h⟩ := Option.bind_eq_some_iff.mp found
        exact cond k.toSchedule ok _ (fun p => ih p) h

def analyze (n : Nat) (l : Layout) (code : Bytes) :=
   explore l n (initial l) (Harvest.root code)

/-- All bytecode paths at adequate gas/work, arbitrary caller, value,
    calldata and arbitrary warm or cold starting journal. -/
theorem machine {c} (k : Fees c) {l : Layout} (ok : l.Valid)
    {n code z} (checked : analyze n l code = some z)
    (w : Journal) (e : Env) (fuel g : Nat)
    (hn : z.bound.steps ≤ fuel) (hg : z.bound.gas ≤ g) :
    ∃ r, run fuel c w {environment:=e,code:=code,gas:=g} = .ok r ∧
      More z.bound g r l w e.address (z.tree.eval (atEntry l w e)) := by
  let o : Start := ⟨l,w,{environment:=e,code:=[],gas:=0}⟩
  exact validate k o n (s:=initial l) (m:=Harvest.root code) checked w
    (entered ok e w) fuel g hn hg

end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Relate the stateful abstract output to the completed EVM frame,
    including frame-level rollback, code survival and protected cells. -/
open Persistent (ready invoke atHome)
def settled (w : Journal) (r : Result) : Result :=
  if r.stop = .success then {r with world := SolarTV.EVM.State.finalize r.world}
  else {r with world:=w,gas:=if r.stop = .exception || r.stop = .outOfGas then 0 else r.gas}

structure Done (l : Layout) (w : Journal) (a : Address) (code : Bytes)
    (gas : Nat) (fee : Budget) (b : Behavior) (r : Result) : Prop where
   viewOK : Describes l a r b
   retained : ready r.world a code
   changes : r.stop = .success → Keeps l a (SolarTV.EVM.State.finalize w) r.world
   rolled : r.stop ≠ .success → r.world = w
   cost : Trim fee gas r

theorem settles {l w a code g fee b r}
    (has : ready w a code)
    (raw : More fee g r l w a (encode l b)) :
    Done l w a code g fee b (settled w r) := by
  obtain ⟨ok,saved,time⟩ := raw
  have active := saved.carried has
  have marks := decode ok
  have won : r.stop ≠ .outOfGas := by
    intro lost
    simp [inspect,lost] at ok
  by_cases win : r.stop = .success
  · rw [settled,ite_eq_left win]
    refine ⟨?_,Persistent.finalize active,fun _ => saved.finalized has.2,?_,⟨time.time,time.limit,time.normal,time.fault⟩⟩
    · cases b <;> simpa only [Describes,field,Gate.readSlot,home active.2] using marks
    exact fun h => False.elim (h win)
  rw [settled,ite_eq_right win]
  have gas : (if r.stop = .exception || r.stop = .outOfGas then 0 else r.gas) = r.gas := by
    split
    next h =>
      simp [won] at h
      exact (time.fault h).symm
    rfl
  rw [gas]
  refine ⟨?_,has,fun h => False.elim (win h),fun _ => rfl,⟨time.time,time.limit,time.normal,time.fault⟩⟩
  cases b with
  | normal => exact False.elim (win marks.1)
  | failure | violation => exact marks

def Models (l : Layout) (b : Budget) (code : Bytes) (c : Config)
    (source : Env → Store Word → Behavior) : Prop :=
   ∀ (w : Journal) (e : Env) n g, ready w e.address code →
    Adequate b e n g → ∃ r,
       invoke c n g w e = .ok r ∧
       Done l w e.address code g b (source e (field w e.address)) r

theorem compared {n source target} (p : agrees n source target = true) (a : Input) :
     source.eval a = target.eval a := by
  have h := Solver.universal p a
  simpa only [simplify,Marks.preserved,Polish.same] using h

theorem realizes {l code n z x j b c} (k : Fees c)
    (valid : Layout.Valid l) (proof : analyze n l code = some z) (room : z.bound.Fits b)
    (compare : agrees j x z.tree = true)
    (src : Env → Store Word → Behavior)
    (read : ∀ (e : Env) w, e.input.length < 2^256 →
       x.eval (atEntry l w e) = encode l (src e (field w e.address))) :
    Models l b code c src := by
  intro w e fuel gas has args
  obtain ⟨len,n0,g0⟩ := args
  obtain ⟨r,h,view,saved,cost⟩ := machine k valid proof w e fuel gas
       (Nat.le_trans room.2 n0) (Nat.le_trans room.1 g0)
  refine ⟨settled w r,?_,settles has ⟨?_,saved,cost.grow room⟩⟩
  · rw [invoke,has.1,SolarTV.EVM.State.execute,h]
    rfl
  rw [←read _ _ len,compared compare]
  exact view

def Behavior.next (old : Store Word) : Behavior → Store Word
   | .normal new _ => new
   | _ => old

def Local (l : Layout) (src : Env → Store Word → Behavior) :=
   ∀ e x k, k ∉ l → (src e x).next x k = x k

theorem Done.commitment {l w a code g fee b r}
    (has : ready w a code) (h : Done l w a code g fee b r)
    (rest : ∀ i, i ∉ l → b.next (field w a) i = field w a i) :
    field r.world a = b.next (field w a) := by
  have m := h.viewOK
  cases b with
  | violation =>
    rw [h.rolled (by rw [m.1];decide)];rfl
  | failure =>
    rw [h.rolled (by rw [m.1];decide)];rfl
  | normal post reply =>
    funext i
    by_cases key : i ∈ l
    · exact m.2.2 i key
    rw [(h.changes m.1).disjoint _ key,rest _ key]
    simp only [field,Gate.readSlot,home has.2]

open WordVM.Routes (Call)

inductive Sessions (l : Layout) (b : Budget) (code : Bytes) (c : Config)
   (source : Env → Store Word → Behavior) (a : Address) :
    Store Word → Journal → List Call → Prop where
  | nil {s w} (live : ready w a code) (matchEnd : field w a = s) :
    Sessions l b code c source a s w []
  | add {s w} {q : Call} {qs r} (live : ready w a code) (matchNow : field w a = s)
    (hit : invoke c q.fuel q.budget w (atHome q.env a) = .ok r)
    (obs : Done l w a code q.budget b (source (atHome q.env a) s) r)
    (rest : Sessions l b code c source a ((source (atHome q.env a) s).next s) r.world qs) :
    Sessions l b code c source a s w (q::qs)

theorem sequence {l b code c source} (ok : Models l b code c source)
    (unchanged : Local l source) {a : Address} (qs : List Call)
    (enough : ∀ q ∈ qs, Adequate b q.env q.fuel q.budget)
    (s : Store Word) (w : Journal) (live : ready w a code) (eq : field w a = s) :
    Sessions l b code c source a s w qs := by
   induction qs generalizing s w with
   | nil => exact .nil live eq
   | cons q qs ih =>
      cases eq
      obtain ⟨r,hit,observe⟩ := ok w (atHome q.env a) q.fuel q.budget live
         (enough q List.mem_cons_self)
      refine .add live rfl hit observe (ih
         (fun i mem => enough i (List.mem_cons_of_mem _ mem)) _ _ observe.retained ?_)
      exact observe.commitment live (unchanged _ _)

def Booted (l : Layout) (b : Budget) (m : Pair) (c : Config)
    (source : Env → Store Word → Behavior) : Prop :=
    ∀ checkpoint a g (qs : List Call), (∀ q ∈ qs, Adequate b q.env q.fuel q.budget) →
     let w := (m.deposit c checkpoint a g).world
     (account w a).storage = [] ∧ (account w a).transient = [] ∧
       Sessions l b m.code c source a (fun _ => 0) w qs

theorem install {l b c source} {m : Pair} (models : Models l b m.code c source)
    (keys : Local l source) : Booted l b m c source := by
  intro checkpoint a g qs enough
  obtain ⟨live,p,t⟩ := m.installed c checkpoint a g
  refine ⟨p,t,sequence models keys qs enough _ _ live ?_⟩
  funext i
  simp [field,Gate.readSlot,p,t,slotsRead]

end LedgerVM

end
