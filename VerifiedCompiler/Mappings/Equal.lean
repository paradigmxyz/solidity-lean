import VerifiedCompiler.Mappings.Compiler

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Reaching

open Language (Shape)
open Keyed
open Language.Width

/-! The shared scratch is not always a single-word result. If RETURN
reads the whole region, prove the exact byte length, alignment and
contents for every word, regardless of any remaining stack suffix. -/

theorem emitFull {c : Config} (k : Schedule c) {o : Start} {p : Site}
    {regs : Registers} (room : p.remaining.length+2 ≤ 1024)
    (size : p.output.length ≤ 2048) :
    RunsAt c o (p.onOp 0xf3 [.literal 0,.literal (pointer p.output.length)]) regs
        ⟨.halt (onExit o.layout regs (.give p.output)),⟨0,1⟩⟩ := by
  intro world live n gas hn _
  obtain _|n := n
  · contradiction
  have m : p.mem o = stamped o.frame (p.output.map (Signal.eval o.args)) := by
    rw [Site.mem,materialize];rfl
  have len : (p.mem o).memory.length = 32*p.output.length := by
    rw [m]; simp only [stamped,byteCount,List.length_map]
  have h := Gate.giveBack k.toPrices world (p.mem o) p.pre p.suffix (p.stk o)
    gas (32*p.output.length) (by rw [len]; exact Nat.le_refl _) (by simp [len])
    (by rw [len];omega) (by rw [p.fits];omega) (by omega)
  have mem : readBytes (p.mem o).memory 0 (32*p.output.length) =
      flatten (p.output.map (Signal.eval o.args)) := by
    rw [m]
    have eq := fullRead (p.output.map (Signal.eval o.args))
    rw [List.length_map] at eq
    exact eq
  have pointerEq : pointer p.output.length = BitVec.ofNat 256 (32*p.output.length) := by
    simp [pointer,Series.w,Tape.writeAt]
  rw [pointerEq]
  rw [mem] at h
  refine ⟨_,run_done n h,?_,live.survives,(Nat.le_refl _),(Nat.le_refl _),fun _ => (Nat.le_refl _),?_⟩
  · change _ = some ((onExit o.layout regs (.give p.output)).outcome o.args)
    rw [packExit,Start.args,←withJournal live]
    rfl
  intro hx;contradiction

def region (v : Signal) (m : Machine) : Option Chart := do
  let 0xf3::_ := m.atPC.post | none
  let .literal a::.literal b::s := m.atPC.stk | none
  guard (a = 0 ∧ b = pointer m.output.length ∧ m.output.all portable = true ∧
         s.length+2 ≤ 1024 ∧ m.output.length ≤ 2048)
  return Keyed.reply v m.output

theorem whole {c : Config} (k : Schedule c) {o : Start} {w : Word}
    (single : o.layout = [(false,w)]) : Valid c o w region := by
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

theorem finished {c : Config} (k : Fees c) {o : Start} {w : Word}
    (single : o.layout = [(false,w)]) : Valid c o w finish := by
   intro v s m z hv free h
   unfold finish at h
   cases step : give v m with
   | some x =>
       rw [step] at h;cases h
       exact sent k single hv free step
   | none =>
       rw [step] at h
       exact whole k.toSchedule single hv free h

/-- A short-circuit disjunction is an EVM OR over two already computed
    words. Check the existing quotient theorem in either operand order
    before distributing the OR over a branch. -/
def groupProduct : Binary → Signal → Signal → Signal
  | .bor,x,y =>
    if (Quotient.detect y).isSome then Quotient.grouped y x
    else Quotient.grouped x y
  | op,x,y => .binary op x y

theorem groupLaw (op : Binary) (x y : Signal) (a : Input) :
    (groupProduct op x y).eval a = op.apply (x.eval a) (y.eval a) := by
   unfold groupProduct
   split
   · split
     · rw [Quotient.groupedEq,Binary.apply]
       exact BitVec.or_comm _ _
     · exact Quotient.groupedEq _ _ _
   rfl

def commute := Path.RewriteBinary.lift ⟨groupProduct,groupLaw⟩

def matchesAt (hints : List Shape) (x y : Tree) :=
    Language.Product.paired Language.Product.reduced hints [] false x y ||
    Language.Product.paired Language.Product.reduced hints [] false x (commute.transform y)

theorem lifted (x : Tree) (a : Input) :
    (commute.transform x).eval a = x.eval a := commute.law a x
end Reaching
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Reaching

open Keyed
open Language (Shape normalize normalLaw)

/-! A memory mask may be redundant on a specific dispatch path but
    not for all 256-bit words. Keep the exact conditions from the jumps
    that led to a hash. Prove equality of the input bytes there, before
    applying Keccak; do not assume the hash has an inverse. -/

abbrev Trail := List (Signal × Bool)
def Active (a : Input) : Trail → Prop
  | [] => True
  | (v,b)::t => (if b then v.eval a ≠ 0 else v.eval a = 0) ∧ Active a t

def filter : Trail → Tree → Tree
  | [],out => out
  | (v,b)::t,out =>
    if b then .ask v (filter t out) (.halt .refuse)
    else .ask v (.halt .refuse) (filter t out)

theorem path {a : Input} {t : Trail} (yes : Active a t) (x : Tree) :
    (filter t x).eval a = x.eval a := by
  induction t with
  | nil => rfl
  | cons p ts go =>
     obtain ⟨v,b⟩ := p
     obtain ⟨caseOK,rest⟩ := yes
     cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at caseOK <;>
       simp only [filter,Tree.eval,caseOK,go rest,Bool.false_eq_true,ite_true,ite_false]

def smaller (h : List Shape) (t : Trail) (s : Stack) :=
   normalize h (filter t (.halt (.give s)))

def same (h : List Shape) (t : Trail) (wanted got : Stack) :=
   decide (wanted = got) || agrees 96 (smaller h t wanted) (smaller h t got)

theorem equal (h : List Shape) {t a} (yes : Active a t) {s q : Stack}
    (ok : same h t s q = true) :
    flatten (q.map (Signal.eval a)) = flatten (s.map (Signal.eval a)) := by
  rw [same,Bool.or_eq_true] at ok
  rcases ok with eq|eq
  · rw [of_decide_eq_true eq]
  have same := compared eq a
  rw [smaller,smaller,normalLaw,normalLaw,path yes,path yes] at same
  exact congrArg Observation.bytes same.symm

def sha (path : Stack) (h : List Shape) (t : Trail)
    (go : ScanCell) (v : Signal) (m : Machine) : Option Chart := do
  guard (m.output.all portable && same h t path m.output)
  Keyed.hash m.output go v m

theorem bound {c o w h t go path} (k : Keyed.Tariff c) (actual : Physical o w path)
    (live : Active (Start.args o) t) (ih : Valid c o w go) :
    Valid c o w (sha path h t go) := by
  intro v s m z state clean proof
  simp only [sha,guard,Option.bind_eq_bind,Option.pure_def] at proof
  split at proof
  next yes =>
    obtain ⟨free,same⟩ := (Bool.and_eq_true _ _).mp yes
    exact hashed k (path:=m.output) ⟨free,by rw [equal h live same];exact actual.2⟩ ih state clean proof
  contradiction

def choose (loop : Trail → Machine → Option Chart) (t : Trail)
    (out : Stack) (r : Harvest.Fork) : Option Chart :=
   let atBranch := fun (b : Bool) (j : Move) =>
      (loop ((r.guard,b)::t) ⟨j.point,out⟩).map (Chart.next j.cost)
   match fixed r.guard with
   | some true => atBranch true r.yes
   | some false => atBranch false r.no
   | none => do return .splitAt r.guard (← atBranch true r.yes) (← atBranch false r.no)

theorem crossed {c} (k : Schedule c) {o : Start} {m : Machine} {s z} {r : Harvest.Fork}
    (w : Word) (visible : portable r.guard = true) (atFork : Locate.choice m.atPC = some r)
    {path : Trail} (live : Active o.args path) (loop : Trail → Machine → Option Chart)
    (ih : ∀ {p q v}, Active o.args p → loop p q = some v → RunsAt c o (placeAt w q) s v)
    (hit : choose loop path m.output r = some z) : RunsAt c o (placeAt w m) s z := by
  let a := supply w o.pin
  have refitted := redirects atFork a
  let f := (setEnv a m).memory o.frame
  have sides := Walk.divide k f refitted
  have marker : (forkAt a r).guard.eval (image f.environment) =
      r.guard.eval o.args := by
    change (substReg (supply w o.pin) r.guard).eval (image o.environment) = _
    rw [←Keyed.insert,closed w visible]
    exact instanceOf o.pin o.environment _
  rw [marker] at sides
  have step {t : Move} {y} {b : Bool}
      (a1 : Takes c f (cur a m.atPC) (mov a t))
      (hb : if b then r.guard.eval o.args ≠ 0 else r.guard.eval o.args = 0)
      (a2 : (loop ((r.guard,b)::path) ⟨t.point,m.output⟩).map (Chart.next t.cost) = some y) :
      RunsAt c o (placeAt w m) s y := by
    obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp a2
    have usable : Active o.args ((r.guard,b)::path) := ⟨hb,live⟩
    apply LedgerVM.advance (edge:=⟨placeAt w ⟨t.point,m.output⟩,t.cost⟩) _ (ih usable ok)
    rw [material,transported]
    exact a1
  simp only [choose] at hit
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
def trace (path : Stack) (hints : List Shape) : Nat → Trail → ScanCell
  | 0,_,_,_ => none
  | n+1,t,v,m =>
    let go := trace path hints n t
    match one m with
    | some e => (go v e.next).map (Chart.next e.gas)
    | none =>
      match m.atPC.post.head? with
      | some 0x00 => stopped v m
      | some 0x54 => reading go v m
      | some 0x55 => writing go v m
      | some 0x20 => sha path hints t go v m
      | some 0x52 => save go v m
      | some 0xf3 => finish v m
      | some 0xfd => cancel v m
      | _ => do
        let r ← Locate.choice m.atPC
        guard (portable r.guard)
        choose (fun t => trace path hints n t v) t m.output r

theorem correct {c o w} (t : Keyed.Tariff c) {path} (single : Start.layout o = [(false,w)])
    (ok : Physical o w path) (hints : List Shape) (n : Nat) {g : Trail} (live : Active o.args g) :
    Valid c o w (trace path hints n g) := by
  have mem : (false,w) ∈ o.layout := by simp [single]
  induction n generalizing g with
  | zero =>
    intro v s m z _ _ h
    contradiction
  | succ n ih =>
    intro v s m z hv free h
    rw [trace] at h
    split at h
    next e hit =>
       obtain ⟨_,hr,rfl⟩ := Option.map_eq_some_iff.mp h
       exact linearized t.toSchedule w hit (ih live hv free hr)
    next =>
       split at h
       · exact halted t.toFees single hv free h
       · exact loaded t.toSchedule mem (ih live) hv free h
       · exact saved t.toSchedule mem (ih live) hv free h
       · exact bound t ok live (ih live) hv free h
       · exact savedPair t.toFees (ih live) hv free h
       · exact finished t.toFees single hv free h
       · exact cancelled t.toFees hv free h
       obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp h
       simp only [guard,Option.bind_eq_bind,Option.pure_def] at rest
       split at rest
       next pass =>
         exact crossed t.toSchedule w pass hr live _ (fun new e => ih new hv free e) rest
       contradiction

def analyze (path : Stack) (hints : List Shape) (n : Nat) (code : Bytes) :=
  trace path hints n [] (ref 0) (Harvest.root code)

theorem machine {c} (t : Keyed.Tariff c) {n code z path hints}
    (checked : analyze path hints n code = some z) (state : Journal) (e : Env) (key : Word)
    (safe : path.all portable = true)
    (loc : Keccak.hash (flatten (path.map (Signal.eval (atEntry (layout key) state e)))) = key)
    (fuel g : Nat) (hn : z.bound.steps ≤ fuel) (hg : z.bound.gas ≤ g) :
    ∃ r, run fuel c state {environment:=e,code:=code,gas:=g} = .ok r ∧
      More z.bound g r (layout key) state e.address (z.tree.eval (atEntry (layout key) state e)) := by
  let o : Start := ⟨layout key,state,{environment:=e,code:=[],gas:=0}⟩
  have atZero : initial (layout key) (false,key) = ref 0 := by
    simp [initial,layout]
  exact correct (o:=o) (path:=path) (w:=key) t rfl ⟨safe,loc⟩ hints n (g:=[]) trivial (m:=Harvest.root code)
    atZero (by decide) checked state (entered (good key) e state) fuel g hn hg

open Language.Variable (mapPreimage mapKey)
open Language (program priceSafe)
open Language.Product (reduced paired universalChange)
open Persistent (invoke)

/-- Match calldata, exits, static failure and the storage at the
reachable key. The footprint theorem carries every other location. -/
def targetTree (m : Image) (base : Word) (hs : List Shape) (fuel : Nat) : Option Tree := do
    let z ← analyze (mapPreimage base) hs fuel m.target.code
    guard (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps)
    return z.tree

def sourceTree (s : Bytes) (base : Word) : Option Tree := do
    let p ← Language.Variable.parse s
    guard (p.field.base = base)
    return p.tree

set_option maxHeartbeats 84000 in
theorem descends {base hs n t m c}
    (k : Keyed.Tariff c) {p : Language.Variable.Unit}
    (compiles : Language.eligible (Keyed.layout 0) p.entries = true)
    (address : base = p.field.base)
    (checked : analyze (mapPreimage base) hs n (Image.target m).code = some t)
    (room : t.bound.Fits m.reserve)
    (eq : ∀ l w (e : Env), e.input.length < 2^256 →
       p.tree.eval (atEntry l w e) = t.tree.eval (atEntry l w e)) :
    Language.Variable.Models c m p.asModel := by
  cases address
  intro w e n g live enough
  obtain ⟨len,n0,g0⟩ := enough
  let key := p.field.slot (Tape.args e.input)
  have law := mapKey p.field.base
  obtain ⟨r,h,view,saved,cost⟩ := machine k checked w e key
    law.1 (law.2 _ _ _) n g (Nat.le_trans room.2 n0) (Nat.le_trans room.1 g0)
  refine ⟨settled w r,?_,settles live ⟨?_,saved,cost.grow room⟩⟩
  · rw [invoke,live.1,SolarTV.EVM.State.execute,h]
    rfl
  rw [Language.Variable.Unit.asModel,←Language.Variable.dynamic compiles w e len]
  exact view.trans (congrArg some (eq _ w e len).symm)

set_option maxHeartbeats 125000 in
theorem compareAt {x y : Tree} {hints}
    (agreement : matchesAt hints x y = true)
    (l w) (e : Env) (len : e.input.length < 2^256) :
    x.eval (atEntry l w e) = y.eval (atEntry l w e) := by
   have use {q} (h : paired reduced hints [] false x q = true) :
       x.eval (atEntry l w e) = q.eval (atEntry l w e) := by
     unfold Language.Product.paired at h
     have eq := compared h (atEntry l w e)
     rw [reduced.law,reduced.law,universalChange hints [] _ _ _ len,
        universalChange hints [] _ _ _ len] at eq
     exact eq
   rw [matchesAt,Bool.or_eq_true] at agreement
   exact agreement.elim use (fun h => (use h).trans (lifted _ _))

set_option maxHeartbeats 84000 in
theorem nativeCode {m : Image} {base hints fuel x y}
    (src : sourceTree m.source base = some x) (safe : priceSafe m = true)
    (goal : targetTree m base hints fuel = some y)
    (agreement : matchesAt hints x y = true) :
    Language.Variable.Preserves Language.Variable.read m := by
  simp only [sourceTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at src
  obtain ⟨p,hp,_,ok,eq⟩ := src
  have start : p.field.base = base := by
    split at ok
    next h => exact h
    cases ok
  cases eq
  subst base
  simp only [targetTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at goal
  obtain ⟨z,checked,_,paid,eq⟩ := goal
  have room : z.bound.Fits m.reserve := by
    split at paid
    next h => exact h
    cases paid
  cases eq
  have valid := Language.Variable.accepted hp
  have srcOk : Language.Variable.read m.source = some p.asModel := by
    rw [Language.Variable.read,hp];rfl
  refine Language.Variable.assemble srcOk (Language.Variable.interface p.field.slot valid) safe ?_
  intro c t
  exact descends t valid rfl checked room (compareAt agreement)

open Harvest.Driver (Proposal)
open Language.Variable (Generated Preserves read)

structure Row where
  file : Bytes
  declaredBase : Word
  hints : List Shape
  steps : Nat
  compiled : Proposal
  plain : Proposal
  gas : Proposal
  size : Proposal

def Row.Holds (r : Row) :=
   Generated (r.compiled.claim r.file) ∧
   Preserves read (r.plain.claim r.file) ∧
   Preserves read (r.gas.claim r.file) ∧
   Preserves read (r.size.claim r.file)

def Verified (rows : List Row) := ∀ r ∈ rows, r.Holds

theorem singleton {r} (h : Row.Holds r) : Verified [r] := by
  intro item hitem
  cases List.mem_singleton.mp hitem
  exact h

theorem combine {a b} (u : Verified a) (v : Verified b) : Verified (a++b) :=
   fun k h => (List.mem_append.mp h).elim (u k) (v k)
end Reaching
end LedgerVM

end
