import VerifiedCompiler.Effects.Decompose

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Indexing

/-! Local specialization at a storage operation. Only the stack top
changes. Every replacement must evaluate to the same word in the
actual input; in particular no wrapping arithmetic or unproved slot
identity can be used to manufacture layout membership. -/

def adjust (g : Facts) (m : Machine) : Machine :=
   let st := match m.atPC.stk with
             | [] => []
             | x::xs => Facts.reduce g x :: xs
   ⟨{m.atPC with stk := st}, m.output⟩

theorem headSame {o : Start} {g : Facts} (valid : Trust o.args g)
    (m : Machine) (gas : Nat) :
    o.point (adjust g m) gas = o.point m gas := by
  obtain ⟨⟨pre,post,stk⟩,out⟩ := m
  cases stk with
  | nil => rfl
  | cons x xs =>
    have eq : (substReg o.pin (Facts.reduce g x)).eval (image o.environment) =
                 (substReg o.pin x).eval (image o.environment) :=
       (instanceOf _ _ _).trans ((Facts.safe valid x).trans (instanceOf _ _ _).symm)
    exact congrArg (fun v => place (stamped o.frame (showAt o.environment (useStack o.pin out)))
         pre post (v :: showAt o.environment (useStack o.pin xs)) gas) eq

theorem original {c o m s z} {g : Facts} (u : Trust (Start.args o) g)
    (proof : RunsAt c o (adjust g m) s z) : RunsAt c o m s z := by
  intro j live steps fuel hn hg
  obtain ⟨r,hit,fits⟩ := proof j live steps fuel hn hg
  rw [headSame u] at hit
  exact ⟨r,hit,fits⟩

def take (g : Facts) (loop : Machine → Option Chart) (ys : Stack) (r : Harvest.Fork) : Option Chart :=
   let branch := fun j : Move => (loop ⟨j.point,ys⟩).map (Chart.next j.cost)
   match fixed (Facts.reduce g r.guard) with
   | some true => branch r.yes
   | some false => branch r.no
   | none => do return .splitAt r.guard (← branch r.yes) (← branch r.no)

theorem choices {c} (k : Schedule c) {o : Start} {m : Machine} {s z r}
    {g : Facts} (u : Trust o.args g) (atFork : Locate.choice m.atPC = some r) (loop : Machine → Option Chart)
    (ih : ∀ {q v}, loop q = some v → RunsAt c o q s v)
    (hit : take g loop m.output r = some z) : RunsAt c o m s z := by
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
  simp only [take] at hit
  cases h : fixed (Facts.reduce g r.guard) with
  | some b =>
    have const := decided h o.args
    rw [Facts.safe u] at const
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

def scope (g : Facts) (l : Layout) : Nat → Scan
  | 0,s,m => (recognized m).map (returnAt l s)
  | n+1,s,m =>
    let go := scope g l n
    match recognized m with
    | some x => some (returnAt l s x)
    | none =>
      match one m with
      | some e => (go s e.next).map (Chart.next e.gas)
      | none =>
        match m.atPC.post.head? with
        | some 0x00 => ending l s m
        | some 0x54 => readNext l go s (adjust g m) false
        | some 0x5c => readNext l go s (adjust g m) true
        | some 0x55 => storeNext l go s (adjust g m) false
        | some 0x5d => storeNext l go s (adjust g m) true
        | some 0xfd => Language.aborting m
        | _ => do take g (go s) m.output (← Locate.choice m.atPC)

theorem respects {c} (k : Fees c) (o : Start) {g} (u : Trust o.args g) (n : Nat) :
    Does c o (scope g o.layout n) := by
  induction n with
  | zero =>
     intro s m z h
     obtain ⟨a,b,rfl⟩ := Option.map_eq_some_iff.mp h
     exact doneAt k.toSchedule o s b
  | succ n ih =>
    intro s m z found
    rw [scope] at found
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
        · exact original u (Decode.read k ih found)
        · exact original u (Decode.read k ih found)
        · exact original u (Decode.store k ih found)
        · exact original u (Decode.store k ih found)
        · exact Language.checkAbort k found
        obtain ⟨r,ok,h⟩ := Option.bind_eq_some_iff.mp found
        exact choices k.toSchedule u ok _ (fun p => ih p) h



def specific (g : Facts) (n : Nat) (l : Layout) (code : Bytes) :=
   scope g l n (initial l) (Harvest.root code)

/-- All bytecode paths at adequate gas/work, arbitrary caller, value,
    calldata and arbitrary warm or cold starting journal. -/
theorem conditional {c} (k : Fees c) {l : Layout} (ok : l.Valid)
    {n code z} {facts : Facts} (checked : specific facts n l code = some z)
    (w : Journal) (e : Env) (okFacts : Trust (atEntry l w e) facts) (fuel g : Nat)
    (hn : z.bound.steps ≤ fuel) (hg : z.bound.gas ≤ g) :
    ∃ r, run fuel c w {environment:=e,code:=code,gas:=g} = .ok r ∧
      More z.bound g r l w e.address (z.tree.eval (atEntry l w e)) := by
  let o : Start := ⟨l,w,{environment:=e,code:=[],gas:=0}⟩
  exact respects k o okFacts n (s:=initial l) (m:=Harvest.root code) checked w
    (entered ok e w) fuel g hn hg

end Indexing
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Indexing
open Language

/-! Case coverage for data-dependent keys. A proposed axis covers the
entire word, not just the in-bounds indices. The last case is one
symbolic interval up through 2^256 - 1. No word is excluded by the
limit on the number of enumerated cases. -/

def normalized := Facts.reduce []

def outside (x : Signal) (n : Nat) : Facts :=
  match n with
  | 0 => []
  | k+1 =>
    [(normalized (.binary .lt x (.literal (Series.w (k+1)))),0),
     (normalized (.binary .lt (.literal (Series.w k)) x),1),
     (normalized (.unary .isZero x),0)]

theorem outOfRange (a : Input) (x : Signal) (n : Nat)
    (large : n ≤ (x.eval a).toNat) : Trust a (outside x n) := by
  cases n with
  | zero => exact Facts.nil a
  | succ k =>
    have lt := BitVec.isLt (x.eval a)
    have nz : x.eval a ≠ 0 := fun h => by rw [h] at large; contradiction
    have rule (s : Signal) : (normalized s).eval a = s.eval a :=
       Facts.safe (Facts.nil _) s
    refine Facts.add (Facts.add (Facts.add (Facts.nil _) ?_) ?_) ?_
    · rw [rule,Signal.eval,Unary.apply,zeroTest,flagWord,ite_eq_right nz]
    · rw [rule,Signal.eval,Binary.apply,ltTest,Signal.eval,natWord _ (by omega),
        flagWord,ite_eq_left (show k < (x.eval a).toNat by omega)]
    rw [rule,Signal.eval,Binary.apply,ltTest,Signal.eval,natWord _ (by omega),
        flagWord,ite_eq_right (Nat.not_lt_of_ge large)]

structure Axis where
   variableAt : Signal
   count : Nat

def Axis.casesAt (ax : Axis) : List Facts :=
   let inside := (List.range ax.count).map fun i => [(ax.variableAt, Series.w i)]
   inside ++ [outside ax.variableAt ax.count]

theorem rangeCover (a : Input) (ax : Axis) :
    ∃ g ∈ ax.casesAt, Trust a g := by
   rcases Nat.lt_or_ge (ax.variableAt.eval a).toNat ax.count with small|large
   · have eq : ax.variableAt.eval a = Series.w (ax.variableAt.eval a).toNat := by
       simp only [Series.w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
     exact ⟨_,List.mem_append_left _ (List.mem_map.mpr
       ⟨_,List.mem_range.mpr small,rfl⟩),Facts.add (Facts.nil _) eq⟩
   exact ⟨_,List.mem_append_right _ List.mem_cons_self, outOfRange a _ _ large⟩

def grid : List Axis → List Facts
   | [] => [[]]
   | ax::xs => ax.casesAt.flatMap (fun f => (grid xs).map (f ++ ·))

theorem covered (a : Input) (plan : List Axis) :
    ∃ g ∈ grid plan, Trust a g := by
   induction plan with
   | nil => exact ⟨_,List.mem_cons_self,Facts.nil _⟩
   | cons ax xs ih =>
      obtain ⟨p,s,h⟩ := rangeCover a ax
      obtain ⟨q,t,k⟩ := ih
      exact ⟨_,List.mem_flatMap.mpr ⟨_,s,List.mem_map.mpr ⟨_,t,rfl⟩⟩,Facts.combine h k⟩

def specialize (g : Facts) : Tree → Tree
 | .halt .refuse => .halt .refuse
 | .halt (.give xs) => .halt (.give (xs.map (Facts.reduce g)))
 | .halt (.panic y) => .halt (.panic (Facts.reduce g y))
 | .ask y l r => .ask (Facts.reduce g y) (specialize g l) (specialize g r)

theorem agreement {a : Input} {g} (u : Trust a g) (t : Tree) :
    (specialize g t).eval a = t.eval a := by
   induction t with
   | halt ex =>
      cases ex <;> simp only [specialize,Tree.eval,Harvest.Exit.outcome,List.map_map,
          Function.comp_def,Facts.safe u]
   | ask c l r a b => simp only [specialize,Tree.eval,a,b,Facts.safe u]


open Persistent (invoke ready)
open Language

/-! An independent certificate for each member of a proved cover.
The instruction, resource and address checks are local to that
member; the resulting theorem is not conditional on a particular
call. An untrusted cut is never an assumption of the conclusion. -/

def segment (l : Layout) (m : Image) (n : Nat) (g : Facts) : Option Tree := do
   let z ← specific g n l m.target.code
   guard (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps)
   return specialize g z.tree

def Same (l : Layout) (m : Image) (n : Nat) (x : Tree) (g : Facts) : Prop :=
  ∃ y, segment l m n g = some y ∧
     ∀ (e : Env) (w : Journal), e.input.length < 2^256 →
        Trust (atEntry l w e) g →
        (specialize g x).eval (atEntry l w e) = y.eval (atEntry l w e)

theorem rangeLaw {l : Layout} {m : Image} {n : Nat} {x : Tree} {plan : List Axis}
   (ok : ∀ g ∈ grid plan, Same l m n x g)
   {c} (k : Fees c) (valid : l.Valid) (src : Eval)
   (read : ∀ (e : Env) w, e.input.length < 2^256 →
       x.eval (atEntry l w e) = encode l (src e (field w e.address))) :
    Models l m.reserve m.target.code c src := by
   intro w e fuel gas has args
   obtain ⟨len,n0,g0⟩ := args
   obtain ⟨d,mem,trust⟩ := covered (atEntry l w e) plan
   obtain ⟨y,decode,same⟩ := ok d mem
   simp only [segment,guard,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at decode
   obtain ⟨z,path,_,fit,relation⟩ := decode
   cases relation
   have room : z.bound.Fits m.reserve := by
      split at fit
      next h => exact h
      contradiction
   obtain ⟨r,h,view,saved,cost⟩ := conditional k valid path w e trust fuel gas
       (Nat.le_trans room.2 n0) (Nat.le_trans room.1 g0)
   refine ⟨settled w r,?_,settles has ⟨?_,saved,cost.grow room⟩⟩
   · rw [invoke,has.1,SolarTV.EVM.State.execute,h];rfl
   have eq := same e w len trust
   rw [agreement trust,agreement trust] at eq
   rw [←read _ _ len,eq]
   exact view

def Holds (l : Layout) (m : Image) (n : Nat) (x : Tree) (axes : List Axis) :=
   ∀ g ∈ grid axes, Same l m n x g

theorem translation {α : Type} {f : Front α} (kit : Circuit f)
    {m : Image} {p : α} (src : f.parse m.source = some p)
    (good : kit.admissible p = true) (safe : priceSafe m = true)
    {n axes} (all : Holds (f.semantics p).layout m n (kit.tree p) axes) :
    Preserves f.read m := by
   obtain ⟨ht,hw⟩ := kit.proof p good
   have hm : f.read m.source = some (f.semantics p) := by rw [Front.read,src];rfl
   simp only [priceSafe,Bool.and_eq_true,decide_eq_true_eq] at safe
   exact assembled hm ht safe.1 safe.2
     (fun _ fees => rangeLaw all fees ht.1 _ hw)
end Indexing
end LedgerVM

end
