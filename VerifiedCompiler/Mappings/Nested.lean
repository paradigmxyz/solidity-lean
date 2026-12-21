import VerifiedCompiler.Mappings.Equal

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Atlas

/-! Virtual registers for intermediate storage addresses. These are
not new opcodes: the environment used in the proof below must furnish
the real value of every such word. Their number is fixed by the
register pool, not by a predefined nesting pattern. -/

def mark (i : Nat) := bottom < i ∧ i < top
instance (i : Nat) : Decidable (mark i) := inferInstanceAs (Decidable (_ ∧ _))

def symbol (n : Nat) : Signal :=
  if h : bottom+1+n < top then .arg ⟨bottom+1+n,by unfold top at h;omega⟩
  else .literal 0

def splice (w : Input) : Signal → Signal
  | .arg i => if mark i.val then .literal (w i.val) else .arg i
  | .literal a => .literal a
  | .unary k x => .unary k (splice w x)
  | .binary k x y => .binary k (splice w x) (splice w y)
  | .triple k x y z => .triple k (splice w x) (splice w y) (splice w z)

def portable : Signal → Bool
  | .arg i => decide (¬ mark i.val)
  | .literal _ => true
  | .unary _ x => portable x
  | .binary _ x y => portable x && portable y
  | .triple _ x y z => portable x && portable y && portable z

theorem closed (w : Input) {x : Signal} (h : portable x = true) :
    splice w x = x := by
  induction x with
  | arg i => have h := of_decide_eq_true h; simp [splice,h]
  | literal => rfl
  | unary k x ih => rw [splice,ih h]
  | binary k x y u v =>
    rw [portable,Bool.and_eq_true] at h
    rw [splice,u h.1,v h.2]
  | triple k x y z u v a =>
    rw [portable,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [splice,u h.1.1,v h.1.2,a h.2]

def supply (w : Input) (pin : Input) : Input := fun i => if mark i then w i else pin i

theorem insert (w : Input) (a : Input) (x : Signal) :
    substReg a (splice w x) = substReg (supply w a) x := by
  induction x with
  | arg i =>
    simp only [splice,substReg,supply]
    by_cases h : mark i.val
    · have inRange : window i.val := ⟨Nat.le_trans (Nat.le_succ _) h.1,Nat.le_of_lt h.2⟩
      rw [ite_eq_left h,substReg,ite_eq_left inRange,ite_eq_left h]
    · rw [ite_eq_right h,substReg,ite_eq_right h]
  | literal => rfl
  | unary op x u => rw [splice,substReg,substReg,u]
  | binary op x y u v => rw [splice,substReg,substReg,u,v]
  | triple op x y z u v t => rw [splice,substReg,substReg,u,v,t]

def placeAt (w : Input) (m : Machine) : Machine :=
  ⟨{m.atPC with stk := m.atPC.stk.map (splice w)},m.output.map (splice w)⟩

theorem material (w : Input) (a : Input) (m : Machine) :
    setEnv a (placeAt w m) = setEnv (supply w a) m := by
  simp [setEnv,placeAt,cur,useStack,Function.comp_def,insert]

theorem transported (w : Input) (a : Input) (m : Machine) (cost : Nat) :
    edgeAt a ⟨placeAt w m,cost⟩ = edgeAt (supply w a) ⟨m,cost⟩ := by
  simp only [edgeAt,material]

theorem linearized {c : Config} (k : Schedule c) (w : Input) {o : Start} {m s z} {e : Edge}
    (good : one m = some e) (tail : RunsAt c o (placeAt w e.next) s z) :
    RunsAt c o (placeAt w m) s (z.next e.gas) := by
   apply LedgerVM.advance (edge:=⟨placeAt w e.next,e.gas⟩) _ tail
   rw [material,transported]
   exact routed k o.frame good (supply w o.pin)

def environment (o : Start) (w : Input) := input (supply w o.pin) o.environment

theorem resolve (o : Start) (w : Input) (x : Signal) :
   (splice w x).eval o.args = x.eval (environment o w) :=
  ((instanceOf o.pin o.environment _).symm.trans
    (congrArg (fun q => Signal.eval (image o.environment) q) (insert w o.pin x))).trans
       (instanceOf _ _ _)

theorem original (o : Start) (w : Input) {x : Signal} (ok : portable x = true) :
   x.eval (environment o w) = x.eval o.args := by
   rw [←resolve,closed w ok]

theorem marked (o : Start) (w : Input) (n : Nat) (hi : bottom+1+n < top) :
    (symbol n).eval (environment o w) = w (bottom+1+n) := by
  have reg : mark (bottom+1+n) := ⟨by omega,hi⟩
  rw [←resolve,symbol,dite_eq_left hi,splice,ite_eq_left reg,Signal.eval]

open Reaching (Active Trail)

theorem materialized (o : Start) (w : Input) (xs : Stack) :
   (xs.map (splice w)).map (Signal.eval o.args) = xs.map (Signal.eval (environment o w)) := by
  simp only [List.map_map,Function.comp_def,resolve]

theorem crossed {c} (k : Schedule c) {o : Start} {m : Machine} {s z} {r : Harvest.Fork}
    (w : Input) (visible : portable r.guard = true) (atFork : Locate.choice m.atPC = some r)
    {path : Trail} (live : Active (environment o w) path) (loop : Trail → Machine → Option Chart)
    (ih : ∀ {p q v}, Active (environment o w) p → loop p q = some v → RunsAt c o (placeAt w q) s v)
    (hit : Reaching.choose loop path m.output r = some z) : RunsAt c o (placeAt w m) s z := by
  let a := supply w o.pin
  have refitted := redirects atFork a
  let f := (setEnv a m).memory o.frame
  have sides := Walk.divide k f refitted
  have marker : (forkAt a r).guard.eval (image f.environment) =
      r.guard.eval o.args := by
    change (substReg (supply w o.pin) r.guard).eval (image o.environment) = _
    rw [←Atlas.insert,closed w visible]
    exact instanceOf o.pin o.environment _
  rw [marker] at sides
  have step {t : Move} {y} {b : Bool}
      (a1 : Takes c f (cur a m.atPC) (mov a t))
      (hb : if b then r.guard.eval o.args ≠ 0 else r.guard.eval o.args = 0)
      (a2 : (loop ((r.guard,b)::path) ⟨t.point,m.output⟩).map (Chart.next t.cost) = some y) :
      RunsAt c o (placeAt w m) s y := by
    obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp a2
    have usable : Active (environment o w) ((r.guard,b)::path) := by
      rw [Active,original o w visible]
      exact ⟨hb,live⟩
    apply LedgerVM.advance (edge:=⟨placeAt w ⟨t.point,m.output⟩,t.cost⟩) _ (ih usable ok)
    rw [material,transported]
    exact a1
  simp only [Reaching.choose] at hit
  cases h : fixed r.guard with
  | some b =>
    have const := decided h o.args
    cases b
    · rw [h] at hit
      have zero := Classical.not_not.mp (of_decide_eq_false const)
      exact step (b:=false) (sides.2 zero) zero hit
    · rw [h] at hit
      have ne := of_decide_eq_true const
      exact step (b:=true) (sides.1 ne) ne hit
  | none =>
    rw [h] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨l,lh,rh,rr,rfl⟩ := hit
    exact fork _ (fun ne => step (b:=true) (sides.1 ne) ne lh)
      (fun eq => step (b:=false) (sides.2 eq) eq rr)

structure Stamp where
   name : Nat
   image : Stack

def TrueAt (o : Start) (w : Input) (item : Stamp) :=
   bottom+1+item.name < top ∧
   Keccak.hash (flatten (item.image.map (Signal.eval (environment o w)))) = w (bottom+1+item.name)

def locate (hints : List Language.Shape) (trail : Trail) (words : Stack) (item : Stamp) :=
   Reaching.same hints trail item.image words

def issue (ledger : List Stamp) (hints : List Language.Shape) (trail : Trail)
    (go : Keyed.ScanCell) (v : Signal) (m : Machine) : Option Chart := do
   let 0x20::tail := m.atPC.post | none
   let .literal a::.literal b::s := m.atPC.stk | none
   guard (a = 0 ∧ b = pointer m.output.length ∧ s.length+2 ≤ 1024 ∧ m.output.length < 2048)
   let stamp ← ledger.find? (locate hints trail m.output)
   let p : Site := ⟨m.atPC.pre,tail,s,m.output⟩
   return (← go v (p.after 0x20 [symbol stamp.name])).next (30+6*m.output.length)

def relocate (w : Input) (p : Site) : Site :=
  ⟨p.pre,p.suffix,p.remaining.map (splice w),p.output.map (splice w)⟩

theorem stampedKey {c o w} (k : Keyed.Tariff c) {p : Site} {s : Registers} {z : Chart}
    {t : Trail} {hs} {item : Stamp} (stamp : TrueAt o w item)
    (live : Active (environment o w) t) (found : locate hs t p.output item = true)
    (fit : p.remaining.length+2 ≤ 1024) (cap : p.output.length < 2048)
    (tail : RunsAt c o (placeAt w (p.after 0x20 [symbol item.name])) s z) :
    RunsAt c o (placeAt w (p.onOp 0x20 [.literal 0,.literal (pointer p.output.length)])) s
      (z.next (30+6*p.output.length)) := by
  have eq : Keccak.hash (flatten (((relocate w p).output).map (Signal.eval o.args))) =
      w (bottom+1+item.name) := by
    rw [relocate,materialized,Reaching.equal hs live found]
    exact stamp.2
  have symbolEq : splice w (symbol item.name) = .literal (w (bottom+1+item.name)) := by
    rw [symbol,dite_eq_left stamp.1,splice,ite_eq_left (show mark (bottom+1+item.name) from ⟨by omega,stamp.1⟩)]
  have actual : RunsAt c o ((relocate w p).after 0x20 [.literal (w (bottom+1+item.name))]) s z := by
    simpa only [placeAt,relocate,Site.after,List.cons_append,List.nil_append,
       List.map_cons,symbolEq] using tail
  have first := Keyed.digest k (p:=relocate w p) (by simpa [relocate] using fit)
       (by simpa [relocate] using cap) eq actual
  simpa only [placeAt,Site.onOp,List.cons_append,List.nil_append,List.map_cons,
     splice,List.length_map,relocate] using first

abbrev home := bottom+1

def Valid (c : Config) (o : Start) (w : Input) (go : Keyed.ScanCell) : Prop :=
  ∀ {reg : Signal} {s : Registers} {m z}, s (false,w home) = reg →
    portable reg = true → go reg m = some z → RunsAt c o (placeAt w m) s z

theorem granted {c o w} (k : Keyed.Tariff c) {t : Trail} {hs} {go ledger}
    (recorded : ∀ s ∈ ledger, TrueAt o w s) (live : Active (environment o w) t)
    (ih : Valid c o w go) : Valid c o w (issue ledger hs t go) := by
  rintro v s ⟨⟨pre,post,stk⟩,out⟩ z hv free h
  simp only [issue,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next tail =>
    split at h
    next _ a b rest =>
      split at h
      next good =>
        obtain ⟨rfl,rfl,room,hw⟩ := good
        simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at h
        obtain ⟨item,found,r,hr,rfl⟩ := h
        exact stampedKey k (p:=⟨pre,tail,rest,out⟩) (recorded item (List.mem_of_find?_eq_some found))
           live (List.find?_some found) room hw (ih hv free hr)
      contradiction
    contradiction
  contradiction
end Atlas
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Atlas

open Keyed (ScanCell reply stopped direct overwrite)
open Reaching (emitFull)

/-! Only the terminal digest is a storage key. Earlier digests can
remain on the stack or in memory but may not escape into a guard,
write or response without a proof about their particular values. -/

theorem inPool : mark home := by decide

section
def reading (go : ScanCell) (v : Signal) (m : Machine) : Option Chart := do
   let op::tail := m.atPC.post | none
   let .arg i::s := m.atPC.stk | none
   guard (op = 0x54 ∧ i.val = home ∧ s.length < 1024)
   let p : Site := ⟨m.atPC.pre,tail,s,m.output⟩
   return (← go v (p.after op [v])).next 2100

def writing (go : ScanCell) (_v : Signal) (m : Machine) : Option Chart := do
   let op::tail := m.atPC.post | none
   let .arg i::x::s := m.atPC.stk | none
   guard (op = 0x55 ∧ i.val = home ∧ portable x = true ∧ s.length+2 ≤ 1024)
   let p : Site := ⟨m.atPC.pre,tail,s,m.output⟩
   return (← go x (p.after op [])).write

variable {c : Config} (k : Schedule c) {o : Start} {w : Input} {go : ScanCell}
  (key : (false,w home) ∈ o.layout) (ih : Valid c o w go)
include k key ih

theorem loaded : Valid c o w (reading go) := by
  rintro v s ⟨⟨a,_|⟨op,b⟩,stk⟩,out⟩ z hv free h
  · contradiction
  simp only [reading,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next _ i t =>
    split at h
    next ok =>
      obtain ⟨rfl,tag,room⟩ := ok
      simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨r,hr,rfl⟩ := h
      let p : Site := ⟨a,b,t,out⟩
      have lr := ih hv free hr
      have main : RunsAt c o ((relocate w p).after 0x54 [v]) s r := by
        change RunsAt c o (placeAt w (p.after 0x54 [v])) s r at lr
        simpa only [placeAt,relocate,Site.after,List.cons_append,List.nil_append,
          List.map_cons,closed w free] using lr
      rw [←hv] at main
      have h0 := LedgerVM.load k (p:=relocate w p) key
        (by simp [relocate,p,room]) main
      simpa only [Site.onOp,placeAt,relocate,p,List.cons_append,List.nil_append,
        List.map_cons,splice,tag,inPool,ite_true,readAt,Gate.load,Bool.false_eq_true,↓reduceIte] using h0
    contradiction
  contradiction
theorem saved : Valid c o w (writing go) := by
  rintro v s ⟨⟨a,_|⟨op,b⟩,stk⟩,out⟩ z _ _ h
  · contradiction
  simp only [writing,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next _ i x t =>
    split at h
    next ok =>
      obtain ⟨rfl,tag,free,room⟩ := ok
      simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨r,hr,rfl⟩ := h
      let p : Site := ⟨a,b,t,out⟩
      have lr := ih (s:=put s (false,w home) x) (by simp [put]) free hr
      have h0 := LedgerVM.guardWrite k (p:=relocate w p) (x:=x) (s:=s)
        key (by simp [relocate,p,room]) lr
      simpa only [Site.onOp,placeAt,relocate,p,List.cons_append,List.nil_append,
        List.map_cons,closed w free,splice,tag,inPool,ite_true,storeAt,Deposit.tag,
        Bool.false_eq_true,↓reduceIte] using h0
    contradiction
  contradiction

end

def give (v : Signal) (m : Machine) : Option Chart := do
  let 0xf3::_ := m.atPC.post | none
  let .literal a::.literal b::s := m.atPC.stk | none
  let [x,_] := m.output | none
  guard (a = 0 ∧ b = 32 ∧ portable x = true ∧ s.length+2 ≤ 1024)
  return reply v [x]

def cancel (_v : Signal) (m : Machine) : Option Chart := do
  let 0xfd::_ := m.atPC.post | none
  let .literal a::.literal b::s := m.atPC.stk | none
  guard (s.length+2 ≤ 1024)
  match m.output with
  | [] =>
    guard (a = 0 ∧ b = 0)
    return Language.failed
  | [.literal sig,x] =>
    guard (a = 28 ∧ b = 36 ∧ sig = magic ∧ portable x = true)
    return ⟨.halt (.panic x),⟨0,1⟩⟩
  | _ => none

section
variable {c : Config} (k : Fees c) {o : Start} {w : Input} (single : o.layout = [(false,w home)])
include k single

theorem halted : Valid c o w stopped := by
  rintro v s ⟨⟨a,post,stk⟩,out⟩ z hv _ h
  simp only [stopped,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next tail =>
    split at h
    next limit =>
      cases h
      let p : Site := ⟨a,tail,stk,out⟩
      have ok := emptyReturn k (o:=o) (s:=s) (p:=relocate w p)
         (by simp [relocate,p,limit])
      rw [single,onExit,List.map_cons,List.map_nil,hv] at ok
      exact ok
    contradiction
  contradiction

theorem sent : Valid c o w give := by
  rintro v s ⟨⟨a,post,stk⟩,out⟩ z hv _ h
  simp only [give,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next tail =>
    split at h
    next _ i j rest =>
      split at h
      next x y =>
        split at h
        next good =>
          obtain ⟨rfl,rfl,free,room⟩ := good
          cases h
          let p : Site := ⟨a,tail,rest,[x,y]⟩
          have ok := Keyed.emit k.toSchedule (o:=o) (regs:=s) (p:=relocate w p)
            (z:=x) (v:=splice w y) (by simp [relocate,p,closed w free]) (by simp [relocate,p,room])
          rw [single,onExit,List.map_cons,List.map_nil,hv] at ok
          exact ok
        contradiction
      contradiction
    contradiction
  contradiction

omit single in
theorem cancelled : Valid c o w cancel := by
  rintro v s ⟨⟨a,post,stk⟩,out⟩ z _ _ h
  simp only [cancel,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next tail =>
    split at h
    next _ i j rest =>
      split at h
      next room =>
        simp only [Option.bind_some] at h
        split at h
        · split at h
          next good =>
            obtain ⟨rfl,rfl⟩ := good
            cases h
            exact Language.zeroRevert k (p:=relocate w ⟨a,tail,rest,[]⟩)
              (by simpa [relocate] using room) rfl
          contradiction
        next code x =>
          split at h
          next good =>
            obtain ⟨rfl,rfl,rfl,free⟩ := good
            cases h
            exact direct k.toSchedule (relocate w ⟨a,tail,rest,[.literal magic,x]⟩) x
              (by simpa [relocate] using room) (by simp [relocate,splice,closed w free])
          contradiction
        contradiction
      contradiction
    contradiction
  contradiction

omit single in
theorem savedPair {go : ScanCell} (ih : Valid c o w go) : Valid c o w (Keyed.save go) := by
  rintro v s ⟨⟨a,post,stk⟩,out⟩ z hv free h
  simp only [Keyed.save,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next tail =>
    split at h
    next _ i x rest =>
      split at h
      next α β =>
        split at h
        next good =>
          obtain ⟨choice,room⟩ := good
          simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at h
          obtain ⟨r,hr,rfl⟩ := h
          let p := relocate w ⟨a,tail,rest,[α,β]⟩
          have lr := ih hv free hr
          rcases choice with rfl|rfl
          · exact overwrite k.toSchedule (p:=p) (splice w x) false
              (v:=splice w α) (w:=splice w β) rfl (by simp [p,relocate,room]) lr
          · exact overwrite k.toSchedule (p:=p) (splice w x) true
              (v:=splice w α) (w:=splice w β) rfl (by simp [p,relocate,room]) lr
        contradiction
      contradiction
    contradiction
  contradiction

end

def region (v : Signal) (m : Machine) : Option Chart := do
  let 0xf3::_ := m.atPC.post | none
  let .literal a::.literal b::s := m.atPC.stk | none
  guard (a = 0 ∧ b = pointer m.output.length ∧ m.output.all portable = true ∧
         s.length+2 ≤ 1024 ∧ m.output.length ≤ 2048)
  return Keyed.reply v m.output

theorem whole {c : Config} (k : Schedule c) {o : Start} {w : Input}
    (single : o.layout = [(false,w home)]) : Valid c o w region := by
  rintro v s ⟨⟨a,post,stk⟩,out⟩ z hv _ h
  simp only [region,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next tail =>
    split at h
    next _ i j rest =>
      split at h
      next yes =>
        obtain ⟨rfl,rfl,free,room,size⟩ := yes
        cases h
        let p : Site := ⟨a,tail,rest.map (splice w),out⟩
        have doneAt := emitFull k (o:=o) (regs:=s) (p:=p) (by simp [p,room]) size
        have same : out.map (splice w) = out := by
          have hi : out.map (splice w) = out.map id := List.map_congr_left fun _ h =>
            closed w (List.all_eq_true.mp free _ h)
          rw [hi,List.map_id]
        rw [single,onExit,List.map_cons,List.map_nil,hv] at doneAt
        simpa only [placeAt,Site.onOp,p,List.cons_append,List.nil_append,List.map_cons,
           same,splice] using! doneAt
      contradiction
    contradiction
  contradiction

def finish (v : Signal) (m : Machine) := give v m <|> region v m

theorem finished {c : Config} (k : Fees c) {o : Start} {w : Input}
    (single : o.layout = [(false,w home)]) : Valid c o w finish := by
   intro v s m z hv free h
   unfold finish at h
   cases step : give v m with
   | some x =>
       rw [step] at h;cases h
       exact sent k single hv free step
   | none =>
       rw [step] at h
       exact whole k.toSchedule single hv free h
end Atlas
end LedgerVM

end
