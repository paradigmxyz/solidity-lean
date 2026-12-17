import VerifiedCompiler.Mappings.Memory

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Keyed

/-! We keep the physical slot abstract throughout symbolic execution.
 Slot tokens are syntax in the stack model only. They stand for an
 arbitrary concrete word, not an unused EVM address and not a fresh hash.
 This lets one closed certificate check all mapping keys at once. -/

def pos := bottom + 1
def token : Signal := .arg ⟨pos,by decide⟩

def splice (w : Word) : Signal → Signal
  | .arg i => if i.val = pos then .literal w else .arg i
  | .literal a => .literal a
  | .unary k x => .unary k (splice w x)
  | .binary k x y => .binary k (splice w x) (splice w y)
  | .triple k x y z => .triple k (splice w x) (splice w y) (splice w z)

def portable : Signal → Bool
  | .arg i => i.val != pos
  | .literal _ => true
  | .unary _ x => portable x
  | .binary _ x y => portable x && portable y
  | .triple _ x y z => portable x && portable y && portable z

theorem closed (w : Word) {x : Signal} (h : portable x = true) :
    splice w x = x := by
  induction x with
  | arg i => simp [portable] at h; simp [splice,h]
  | literal => rfl
  | unary k x ih => rw [splice,ih h]
  | binary k x y u v =>
    rw [portable,Bool.and_eq_true] at h
    rw [splice,u h.1,v h.2]
  | triple k x y z u v a =>
    rw [portable,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [splice,u h.1.1,v h.1.2,a h.2]

def supply (w : Word) (pin : Input) : Input := fun i => if i = pos then w else pin i

theorem insert (w : Word) (a : Input) (x : Signal) :
    substReg a (splice w x) = substReg (supply w a) x := by
  induction x with
  | arg i =>
    simp only [splice,substReg,supply]
    by_cases h : i.val = pos
    · rw [ite_eq_left h,substReg,h,ite_eq_left (by decide : window pos),ite_eq_left rfl]
    · rw [ite_eq_right h,substReg,ite_eq_right h]
  | literal => rfl
  | unary op x u => rw [splice,substReg,substReg,u]
  | binary op x y u v => rw [splice,substReg,substReg,u,v]
  | triple op x y z u v t => rw [splice,substReg,substReg,u,v,t]

def placeAt (w : Word) (m : Machine) : Machine :=
  ⟨{m.atPC with stk := m.atPC.stk.map (splice w)},m.output.map (splice w)⟩

theorem material (w : Word) (a : Input) (m : Machine) :
    setEnv a (placeAt w m) = setEnv (supply w a) m := by
  simp [setEnv,placeAt,cur,useStack,Function.comp_def,insert]

theorem transported (w : Word) (a : Input) (m : Machine) (cost : Nat) :
    edgeAt a ⟨placeAt w m,cost⟩ = edgeAt (supply w a) ⟨m,cost⟩ := by
  simp only [edgeAt,material]

theorem linearized {c : Config} (k : Schedule c) (w : Word) {o : Start} {m s z} {e : Edge}
    (good : one m = some e) (tail : RunsAt c o (placeAt w e.next) s z) :
    RunsAt c o (placeAt w m) s (z.next e.gas) := by
   apply LedgerVM.advance (edge:=⟨placeAt w e.next,e.gas⟩) _ tail
   rw [material,transported]
   exact routed k o.frame good (supply w o.pin)

theorem diverge {c} (k : Schedule c) {o : Start} {m : Machine} {s z} {r : Harvest.Fork}
    (w : Word) (visible : portable r.guard = true) (atFork : Locate.choice m.atPC = some r) (loop : Machine → Option Chart)
    (ih : ∀ {q v}, loop q = some v → RunsAt c o (placeAt w q) s v)
    (hit : splitCall loop m.output r = some z) : RunsAt c o (placeAt w m) s z := by
  let a := supply w o.pin
  have refitted := redirects atFork a
  let f := (setEnv a m).memory o.frame
  have sides := Walk.divide k f refitted
  have marker : (forkAt a r).guard.eval (image f.environment) =
      r.guard.eval o.args := by
    change (substReg (supply w o.pin) r.guard).eval (image o.environment) = _
    rw [←insert,closed w visible]
    exact instanceOf o.pin o.environment _
  rw [marker] at sides
  have step {t : Move} {y}
      (a1 : Takes c f (cur a m.atPC) (mov a t))
      (a2 : (loop ⟨t.point,m.output⟩).map (Chart.next t.cost) = some y) :
      RunsAt c o (placeAt w m) s y := by
    obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp a2
    apply LedgerVM.advance (edge:=⟨placeAt w ⟨t.point,m.output⟩,t.cost⟩) _ (ih ok)
    rw [material,transported]
    exact a1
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

abbrev ScanCell := Signal → Machine → Option Chart

def Valid (c : Config) (o : Start) (w : Word) (go : ScanCell) : Prop :=
  ∀ {reg : Signal} {s : Registers} {m z}, s (false,w) = reg →
    portable reg = true → go reg m = some z → RunsAt c o (placeAt w m) s z

def placeSite (w : Word) (p : Site) : Site :=
  ⟨p.pre,p.suffix,p.remaining.map (splice w),p.output.map (splice w)⟩

def reading (go : ScanCell) (v : Signal) (m : Machine) : Option Chart := do
   let op::tail := m.atPC.post | none
   let .arg i::s := m.atPC.stk | none
   guard (op = 0x54 ∧ i.val = pos ∧ s.length < 1024)
   let p : Site := ⟨m.atPC.pre,tail,s,m.output⟩
   return (← go v (p.after op [v])).next 2100

def writing (go : ScanCell) (_v : Signal) (m : Machine) : Option Chart := do
   let op::tail := m.atPC.post | none
   let .arg i::x::s := m.atPC.stk | none
   guard (op = 0x55 ∧ i.val = pos ∧ portable x = true ∧ s.length+2 ≤ 1024)
   let p : Site := ⟨m.atPC.pre,tail,s,m.output⟩
   return (← go x (p.after op [])).write

variable {c : Config} (k : Schedule c) {o : Start} {w : Word} {go : ScanCell}
  (key : (false,w) ∈ o.layout) (ih : Valid c o w go)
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
      have main : RunsAt c o ((placeSite w p).after 0x54 [v]) s r := by
        change RunsAt c o (placeAt w (p.after 0x54 [v])) s r at lr
        simpa only [placeAt,placeSite,Site.after,List.cons_append,List.nil_append,
          List.map_cons,closed w free] using lr
      rw [←hv] at main
      have h0 := LedgerVM.load k (p:=placeSite w p) key
        (by simp [placeSite,p,room]) main
      simpa only [Site.onOp,placeAt,placeSite,p,List.cons_append,List.nil_append,
        List.map_cons,splice,tag,ite_true,readAt,Gate.load,Bool.false_eq_true,↓reduceIte] using h0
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
      have lr := ih (s:=put s (false,w) x) (by simp [put]) free hr
      have h0 := LedgerVM.guardWrite k (p:=placeSite w p) (x:=x) (s:=s)
        key (by simp [placeSite,p,room]) lr
      simpa only [Site.onOp,placeAt,placeSite,p,List.cons_append,List.nil_append,
        List.map_cons,closed w free,splice,tag,ite_true,storeAt,Deposit.tag,
        Bool.false_eq_true,↓reduceIte] using h0
    contradiction
  contradiction

end Keyed
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Keyed

/-! A mapping call observes a singleton footprint indexed by the
actual digest. Do not rely on address uniqueness between calls. -/

def reply (v : Signal) (out : Stack) : Chart :=
  ⟨.halt (.give (.literal 0 :: v :: out)),⟨0,1⟩⟩

def give (v : Signal) (m : Machine) : Option Chart := do
  let 0xf3::_ := m.atPC.post | none
  let .literal a::.literal b::s := m.atPC.stk | none
  let [x,_] := m.output | none
  guard (a = 0 ∧ b = 32 ∧ portable x = true ∧ s.length+2 ≤ 1024)
  return reply v [x]

def stopped (v : Signal) (m : Machine) : Option Chart := do
  let 0::_ := m.atPC.post | none
  guard (m.atPC.stk.length ≤ 1024)
  return reply v []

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

def save (go : ScanCell) (v : Signal) (m : Machine) : Option Chart := do
  let 0x52::b := m.atPC.post | none
  let .literal offset::x::s := m.atPC.stk | none
  let [i,j] := m.output | none
  guard ((offset = 0 ∨ offset = 32) ∧ s.length+2 < 1024)
  let cells := if offset = 32 then [i,x] else [x,j]
  let p : Site := ⟨m.atPC.pre,b,s,cells⟩
  return (← go v (p.after 0x52 [])).next 3

theorem direct {c : Config} (k : Schedule c) {o : Start} (p : Site)
    (x : Signal) {s : Registers} (room : p.remaining.length+2 ≤ 1024)
    (mem : p.output = [.literal magic,x]) :
    RunsAt c o (p.onOp 0xfd [.literal 28,.literal 36]) s
        ⟨.halt (.panic x),⟨0,1⟩⟩ := by
  intro j live n g hn _
  obtain _|n := n
  · contradiction
  have h := WordVM.abort k j o.frame p.pre p.suffix (x.eval o.args) g
    (stk:=p.stk o) (by rw [p.fits];omega)
  have ok : p.mem o = stamped o.frame [magic,x.eval o.args] := by
    rw [Site.mem,materialize,mem];rfl
  rw [←ok] at h
  refine ⟨_,run_done n h,?_,live.survives,(Nat.le_refl _),(Nat.le_refl _),fun _ => (Nat.le_refl _),?_⟩
  · rfl
  intro h;contradiction

variable {c : Config} (k : Fees c) {o : Start} {w : Word} (single : o.layout = [(false,w)])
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
      have ok := emptyReturn k (o:=o) (s:=s) (p:=placeSite w p)
         (by simp [placeSite,p,limit])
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
          have ok := emit k.toSchedule (o:=o) (regs:=s) (p:=placeSite w p)
            (z:=x) (v:=splice w y) (by simp [placeSite,p,closed w free]) (by simp [placeSite,p,room])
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
            exact Language.zeroRevert k (p:=placeSite w ⟨a,tail,rest,[]⟩)
              (by simpa [placeSite] using room) rfl
          contradiction
        next code x =>
          split at h
          next good =>
            obtain ⟨rfl,rfl,rfl,free⟩ := good
            cases h
            exact direct k.toSchedule (placeSite w ⟨a,tail,rest,[.literal magic,x]⟩) x
              (by simpa [placeSite] using room) (by simp [placeSite,splice,closed w free])
          contradiction
        contradiction
      contradiction
    contradiction
  contradiction

omit single in
theorem savedPair {go : ScanCell} (ih : Valid c o w go) : Valid c o w (save go) := by
  rintro v s ⟨⟨a,post,stk⟩,out⟩ z hv free h
  simp only [save,guard,Option.bind_eq_bind,Option.pure_def] at h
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
          let p := placeSite w ⟨a,tail,rest,[α,β]⟩
          have lr := ih hv free hr
          rcases choice with rfl|rfl
          · exact overwrite k.toSchedule (p:=p) (splice w x) false
              (v:=splice w α) (w:=splice w β) rfl (by simp [p,placeSite,room]) lr
          · exact overwrite k.toSchedule (p:=p) (splice w x) true
              (v:=splice w α) (w:=splice w β) rfl (by simp [p,placeSite,room]) lr
        contradiction
      contradiction
    contradiction
  contradiction

def hash (path : Stack) (go : ScanCell) (v : Signal) (m : Machine) : Option Chart := do
   let 0x20::tail := m.atPC.post | none
   let .literal a::.literal b::s := m.atPC.stk | none
   guard (m.output = path ∧ a = 0 ∧ b = pointer path.length ∧ s.length+2 ≤ 1024 ∧ path.length < 2048)
   let p : Site := ⟨m.atPC.pre,tail,s,path⟩
   return (← go v (p.after 0x20 [token])).next (30+6*path.length)

def Physical (o : Start) (w : Word) (path : Stack) :=
   path.all portable = true ∧ Keccak.hash (flatten (List.map (Signal.eval o.args) path)) = w

omit k single in
theorem hashed (t : Tariff c) {go : ScanCell} {path : Stack} (ok : Physical o w path)
    (ih : Valid c o w go) : Valid c o w (hash path go) := by
  rintro v s ⟨⟨a,post,stk⟩,out⟩ z hv free h
  simp only [hash,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next tail =>
    split at h
    next _ i j rest =>
      split at h
      next good =>
        obtain ⟨rfl,rfl,rfl,room,hw⟩ := good
        simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at h
        obtain ⟨r,hr,rfl⟩ := h
        let p : Site := ⟨a,tail,rest.map (splice w),out⟩
        have lr := ih hv free hr
        have e : out.map (splice w) = out := by
          have h : out.map (splice w) = out.map id := List.map_congr_left fun _ h =>
            closed w (List.all_eq_true.mp ok.1 _ h)
          rw [h,List.map_id]
        have sub : RunsAt c o (p.after 0x20 [.literal w]) s r := by
          simpa only [placeAt,Site.after,List.cons_append,List.nil_append,List.map_cons,
            show splice w token = .literal w from rfl,e,p] using lr
        have h0 := digest t (p:=p) (by simp [p,room]) hw ok.2 sub
        simpa only [placeAt,Site.onOp,p,List.cons_append,List.nil_append,List.map_cons,
           e,splice] using! h0
      contradiction
    contradiction
  contradiction

def trace (path : Stack) : Nat → ScanCell
  | 0,_,_ => none
  | n+1,v,m =>
    let go := trace path n
    match one m with
    | some e => (go v e.next).map (Chart.next e.gas)
    | none =>
      match m.atPC.post.head? with
      | some 0x00 => stopped v m
      | some 0x54 => reading go v m
      | some 0x55 => writing go v m
      | some 0x20 => hash path go v m
      | some 0x52 => save go v m
      | some 0xf3 => give v m
      | some 0xfd => cancel v m
      | _ => do
        let r ← Locate.choice m.atPC
        guard (portable r.guard)
        splitCall (go v) m.output r

omit k in
theorem correct (t : Tariff c) {path} (ok : Physical o w path) (n : Nat) :
    Valid c o w (trace path n) := by
  have mem : (false,w) ∈ o.layout := by simp [single]
  induction n with
  | zero =>
    intro v s m z _ _ h
    contradiction
  | succ n ih =>
    intro v s m z hv free h
    rw [trace] at h
    split at h
    next e hit =>
       obtain ⟨_,hr,rfl⟩ := Option.map_eq_some_iff.mp h
       exact linearized t.toSchedule w hit (ih hv free hr)
    next =>
       split at h
       · exact halted t.toFees single hv free h
       · exact loaded t.toSchedule mem ih hv free h
       · exact saved t.toSchedule mem ih hv free h
       · exact hashed t ok ih hv free h
       · exact savedPair t.toFees ih hv free h
       · exact sent t.toFees single hv free h
       · exact cancelled t.toFees hv free h
       obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp h
       simp only [guard,Option.bind_eq_bind,Option.pure_def] at rest
       split at rest
       next pass =>
         exact diverge t.toSchedule w pass hr _ (fun e => ih hv free e) rest
       contradiction

def analyze (path : Stack) (n : Nat) (code : Bytes) :=
  trace path n (ref 0) (Harvest.root code)

def layout (w : Word) : Layout := [(false,w)]

omit k single in
theorem good (w : Word) : (layout w).Valid :=
  ⟨by simp [layout],by change 1 ≤ capacity;decide⟩

omit k single in
theorem machine (t : Tariff c) {n code z path}
    (checked : analyze path n code = some z) (state : Journal) (e : Env) (key : Word)
    (safe : path.all portable = true)
    (loc : Keccak.hash (flatten (path.map (Signal.eval (atEntry (layout key) state e)))) = key)
    (fuel g : Nat) (hn : z.bound.steps ≤ fuel) (hg : z.bound.gas ≤ g) :
    ∃ r, run fuel c state {environment:=e,code:=code,gas:=g} = .ok r ∧
      More z.bound g r (layout key) state e.address (z.tree.eval (atEntry (layout key) state e)) := by
  let o : Start := ⟨layout key,state,{environment:=e,code:=[],gas:=0}⟩
  have atZero : initial (layout key) (false,key) = ref 0 := by
    simp [initial,layout]
  exact correct (o:=o) (path:=path) (w:=key) rfl t ⟨safe,loc⟩ n (m:=Harvest.root code)
    atZero (by decide) checked state (entered (good key) e state) fuel g hn hg
end Keyed
end LedgerVM

end
