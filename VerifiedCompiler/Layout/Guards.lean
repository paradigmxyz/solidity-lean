import VerifiedCompiler.Layout.Trace

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
open WordVM Width
namespace Packing

/-! Strip redundant casts on the positive branch of a successful
decode. Writing a bool occupies a byte, even though a valid argument
can only use its low bit. -/

def also (h : Shape) : List Shape :=
   match h.ty with
   | .bit => [h,⟨.uint 0,h.x⟩]
   | _ => [h]

theorem extended (a : Input) (h : Shape) (ok : canonical h.ty (h.x.eval a)) :
   Admitted a (also h) := by
   intro y hy
   unfold also at hy
   split at hy
   next eq =>
     rw [eq] at ok
     rcases List.mem_cons.mp hy with rfl|mem
     · exact eq.symm ▸ ok
     cases List.mem_singleton.mp mem
     change (h.x.eval a).toNat < 256
     change (h.x.eval a).toNat < 2 at ok
     omega
   cases List.mem_singleton.mp hy
   exact ok

def recognizes (ts : List Shape) (cond : Signal) :=
   ts.find? (fun h => decide (cond = test h.ty h.x))

theorem assumeWell {ts cond h} (a : Input)
    (ok : recognizes ts cond = some h) (hit : cond.eval a ≠ 0) :
    Admitted a (also h) := by
   unfold recognizes at ok
   have p0 := List.find?_some ok
   have p : cond = test h.ty h.x := of_decide_eq_true p0
   rw [p,inspect,flagWord] at hit
   split at hit
   next right => exact extended _ _ right
   contradiction

def affirm (ts : List Shape) : Tree → List Shape → Tree
   | .halt exit,g => .halt (scrub g exit)
   | .ask raw x y,g =>
     let t := clean g raw
     let justified := match recognizes ts t with
       | none => g
       | some h => also h ++ g
     .ask t (affirm ts x justified) (affirm ts y g)

theorem affirmLaw (ts : List Shape) (a : Input) (t : Tree) {g} (ok : Admitted a g) :
     (affirm ts t g).eval a = t.eval a := by
   induction t generalizing g with
   | halt exit => exact responseOK ok exit
   | ask c x y left right =>
      rw [affirm,Tree.eval,cleaned ok,Tree.eval]
      split
      · exact right ok
      next ne =>
        apply left
        cases equality : recognizes ts (clean g c) with
        | none => exact ok
        | some h =>
          intro v hv
          rcases List.mem_append.mp hv with mem|mem
          · exact assumeWell a equality (by rw [cleaned ok];exact ne) v mem
          exact ok v mem

def release (ts : List Shape) : Rewrite :=
    ⟨fun t => affirm ts t [],fun a t => affirmLaw _ a t (by intro _ h;contradiction)⟩

theorem clearHigh (k m x : Word) (h : k.toNat < 256)
    (ok : m &&& lowMask (256-k.toNat) = lowMask (256-k.toNat)) :
    Evm.and m (Evm.shr k x) = Evm.shr k x := by
   have fit : (Evm.shr k x).toNat < 2^(256-k.toNat) := by
     have a : k.ult 256 = true := BitVec.ult_iff_toNat_lt.mpr h
     rw [Evm.shr,a]
     change (x >>> k.toNat).toNat < _
     rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
        Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←Nat.pow_add,Nat.sub_add_cancel (by omega)]
     exact x.isLt
   have small : lowMask (256-k.toNat) &&& Evm.shr k x = Evm.shr k x :=
      masked (by omega) _ fit
   rw [Evm.and,←small,←BitVec.and_assoc,ok]

def padding (op : Binary) (x y : Signal) : Signal :=
   match op,x,y with
   | .band,.literal m,.binary .shr (.literal k) _ =>
      if k.toNat < 256 ∧ m &&& lowMask (256-k.toNat) = lowMask (256-k.toNat) then y
      else .binary op x y
   | _,_,_ => .binary op x y

theorem paddingLaw (op : Binary) (x y : Signal) (a : Input) :
    (padding op x y).eval a = op.apply (x.eval a) (y.eval a) := by
   unfold padding
   split
   next m k v =>
     split
     next h => exact (clearHigh k m (v.eval a) h.1 h.2).symm
     rfl
   rfl

def padFree := Path.RewriteBinary.lift ⟨padding,paddingLaw⟩
def tidy (hints : List Shape) :=
   (((preprocess hints).thenDo slices).thenDo Path.prepare).thenDo
       ((release hints).thenDo padFree)

end Packing
end Language
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
open WordVM Width
namespace Packing

/-! Standalone deployments do not begin with arbitrary padding.
A field write preserves any zero bits above every declared field.
Prove this for the high-level semantics, including reverted calls,
before using it to reason about optimized stores. -/

def Above (fs : Fields) (k : Loc) (i : Nat) :=
   ∀ f ∈ fs, f.key = k → f.part.hi ≤ i

def Clear (fs : Fields) (w : Store Word) :=
   ∀ k i, i < 256 → Above fs k i → (w k).getLsbD i = false

theorem clearEmpty (fs : Fields) : Clear fs (fun _ => 0) := by
   intro k i _ _
   simp

theorem clearWrite {fs : Fields} {f : Field} {w : Store Word} (x : Word)
    (ok : Clear fs w) (inside : f ∈ fs) :
    Clear fs (put w f.key (f.part.write x (w f.key))) := by
   intro k i bound high
   unfold put
   split
   next eq =>
      subst k
      rw [Span.write,changed _ _ _ i bound,ite_eq_right (fun a => Nat.not_lt.mpr (high f inside rfl) a.2)]
      exact ok _ _ bound high
   exact ok _ _ bound high

open LedgerVM.Source (Proceed use reply)

def Holds (fs : Fields) (k : Proceed) :=
   ∀ v w, Clear fs w → Clear fs ((k v w).next w)

theorem keepsReply {fs : Fields} {w : Store Word} (ok : Clear fs w)
    (xs : Except Word (List Word)) : Clear fs ((reply w xs).next w) := by
   cases xs <;> exact ok

theorem revertFrame {fs : Fields} {old updated : Store Word} {b : Behavior}
    (prior : Clear fs old) (next : Clear fs (b.next updated)) :
    Clear fs (b.next old) := by
   cases b
   · exact next
   all_goals exact prior

theorem storeInvariant (d : World) {k : Proceed} (h : Holds d.fields k)
    (i : Nat) (x : Word) : Holds d.fields (d.store i x k) := by
   intro v w hi
   rw [World.store]
   cases ent : d.entry i with
   | none => exact h _ _ hi
   | some f =>
      have inside : f ∈ d.fields := by
         unfold World.entry at ent
         split at ent
         · contradiction
         exact List.mem_of_getElem? ent
      simp only
      split
      · exact hi
      exact revertFrame hi (h v _ (clearWrite x hi inside))

theorem blockInvariant (d : World) (b : Width.Block) {k : Proceed}
    (ok : Holds d.fields k) : Holds d.fields (d.denote b k) := by
   induction b generalizing k with
   | skip => exact ok
   | seq _ _ ih it => exact ih (it ok)
   | put i e =>
      intro v w hi
      simp only [World.denote]
      cases e.run (d.visible v w) with
      | error => exact hi
      | ok x => exact storeInvariant d ok i x v w hi
   | check e =>
      intro v w hi
      simp only [World.denote]
      cases e.run (d.visible v w) with
      | error => exact hi
      | ok x =>
         simp only [use]
         split
         · exact hi
         exact ok _ _ hi
   | give es =>
      intro v w hi
      exact keepsReply hi (Width.columns (d.visible v w) es)
   | branch e _ _ ix iy =>
      intro v w hi
      simp only [World.denote]
      cases e.run (d.visible v w) with
      | error => exact hi
      | ok x =>
         simp only [use]
         split
         · exact iy ok v w hi
         exact ix ok v w hi

theorem methodInvariant {fs : Fields} (m : Width.Method) (e : Env) {w : Store Word}
    (ok : Clear fs w) : Clear fs ((call fs m e w).next w) := by
    unfold call
    split
    · dsimp only
      split
      · let d : World := ⟨fs,m.args.length,e.isStatic⟩
        let finish : Proceed := fun v p =>
           reply p (Width.columns (d.visible v p) (m.returns.map Expr.ref))
        have h : Holds fs finish := fun v p h =>
           keepsReply h (Width.columns (d.visible v p) (m.returns.map Expr.ref))
        exact blockInvariant d m.body h (d.locals (Tape.args e.input)) w ok
      exact ok
    exact ok

theorem invariant (p : Contract) (e : Env) {w : Store Word} (clear : Clear p.fields w) :
    Clear p.fields ((p.logical.meaning e w).next w) := by
    simp only [Contract.logical]
    split
    · exact clear
    induction p.methods with
    | nil => exact clear
    | cons m ms ih =>
       rw [selectCall];split
       · exact methodInvariant m e clear
       exact ih

/-- For each physical word, the mask of all high bits never owned by
a packed field at that key. -/
def extent (fs : Fields) (k : Loc) : Nat :=
   match fs with
   | [] => 0
   | f::fs =>
     let rest := extent fs k
     if f.key = k then max f.part.hi rest else rest

theorem extentHigh (fs : Fields) (k : Loc) (i : Nat) (ok : extent fs k ≤ i) :
    Above fs k i := by
    induction fs with
    | nil => intro f hf;contradiction
    | cons f fs ih =>
       simp only [extent] at ok
       intro x hx hit
       rcases List.mem_cons.mp hx with rfl|mem
       · rw [ite_eq_left hit] at ok
         exact (Nat.max_le.mp ok).1
       refine ih ?_ _ mem hit
       split at ok
       · exact (Nat.max_le.mp ok).2
       exact ok

def dirt (fs : Fields) (k : Loc) : Signal :=
   .binary .band (.literal (~~~(lowMask (extent fs k)))) (ref ((table fs).idxOf k))

theorem alwaysClean {fs : Fields} {k : Loc} (h : k ∈ table fs)
    (ok : (extent fs k) < 256)
    {w : Journal} {e : Env} (size : Layout.Valid (table fs))
    (right : Clear fs (field w e.address)) :
    (dirt fs k).eval (atEntry (table fs) w e) = 0 := by
   change (~~~(lowMask (extent fs k))) &&&
      (view (atEntry (table fs) w e) (initial (table fs)) k) = 0
   rw [first size h]
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   rw [BitVec.getLsbD_and,BitVec.getLsbD_not,keepMask _ (Nat.le_of_lt ok),decide_eq_true hi]
   by_cases low : i < extent fs k
   · simp only [decide_eq_true low];simp
   rw [right k i hi (extentHigh fs k i (Nat.le_of_not_lt low))]
   simp

def dropHigh (fs : Fields) : Layout → Tree → Tree
  | [],t => t
  | k::ks,t =>
     let next := if extent fs k < 256 then assumeBit (dirt fs k) 0 t else t
     dropHigh fs ks next

theorem cleans {fs : Fields} {w : Journal} {e : Env} (size : Layout.Valid (table fs))
    (right : Clear fs (field w e.address)) (keys : Layout)
    (valid : keys ⊆ table fs) (t : Tree) :
    (dropHigh fs keys t).eval (atEntry (table fs) w e) = t.eval (atEntry (table fs) w e) := by
   induction keys generalizing t with
   | nil => rfl
   | cons k ks ih =>
      rw [dropHigh,ih (fun _ m => valid (List.mem_cons_of_mem _ m))]
      split
      next h => exact assumed _ _ _ _ (alwaysClean (valid List.mem_cons_self) h size right)
      rfl

end Packing
end Language
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
open WordVM Width
namespace Packing

open Persistent (invoke ready atHome)
open WordVM.Routes (Call)

/-! A refinement over *all* histories from deployment is a
different claim from one for all pre-states. The invariant is proved
from the source description and the empty deployment, not supplied as
an assumption on the receiving contract. Neither conclusion quotients
the final storage by the padding bits. -/

def Tracks (p : Contract) (m : Image) (c : Config) :=
   ∀ (w : Journal) (e : Env) n g, ready w e.address m.target.code →
    Adequate m.reserve e n g → Clear p.fields (field w e.address) → ∃ r,
       invoke c n g w e = .ok r ∧
       Done p.logical.layout w e.address m.target.code g m.reserve
         (p.logical.meaning e (field w e.address)) r

def Ports (p : Contract) (m : Image) (c : Config) :=
   ∀ u ∈ p.logical.ports, (∃ xs, u.use xs) ∧
    ∀ xs, u.use xs → ∀ (w : Journal) (e : Env), ready w e.address m.target.code →
    Clear p.fields (field w e.address) →
    ∃ r, invoke c m.reserve.steps m.reserve.gas w (portCall u xs e) = .ok r ∧
       Done p.logical.layout w e.address m.target.code m.reserve.gas m.reserve
        (u.body e.isStatic (values xs) (field w e.address)) r

def ExactAfterCreate (m : Image) :=
   ∃ p, read m.source = some p ∧ source.read m.source = some p.logical ∧
      Clean p.fields ∧ p.logical.Protocol ∧
      m.target.code.length ≤ 24576 ∧ m.target.required < 2^64 ∧ m.reserve.gas < 2^64 ∧
      ∀ c, Fees c →
        m.target.Creates c ∧ Tracks p m c ∧ Ports p m c ∧
        Booted p.logical.layout m.reserve m.target c p.logical.meaning ∧
        Boot c m p.logical

theorem trackedPorts {p m c} (ok : Tracks p m c) (valid : p.logical.Protocol) :
    Ports p m c := by
   intro u mem
   obtain ⟨has,beh⟩ := valid.2.2.2.2 u mem
   refine ⟨has,?_⟩
   intro xs use w e live pad
   obtain ⟨bound,chosen⟩ := beh xs use
   have step := ok w (portCall u xs e) _ _ live ⟨bound,(Nat.le_refl _),(Nat.le_refl _)⟩ pad
   rw [chosen] at step
   exact step

theorem allTraces {p m c} (ok : Tracks p m c) (valid : p.logical.Protocol)
    {a : Address} (qs : List Call)
    (enough : ∀ q ∈ qs, Adequate m.reserve q.env q.fuel q.budget)
    (s : Store Word) (w : Journal) (live : ready w a m.target.code) (eq : field w a = s)
    (pad : Clear p.fields s) :
    Sessions p.logical.layout m.reserve m.target.code c p.logical.meaning a s w qs := by
   induction qs generalizing s w with
   | nil => exact .nil live eq
   | cons q qs ih =>
      cases eq
      obtain ⟨r,hit,obs⟩ := ok w (atHome q.env a) q.fuel q.budget live
         (enough q List.mem_cons_self) pad
      refine .add live rfl hit obs (ih (fun i mem => enough i (List.mem_cons_of_mem _ mem))
         _ _ obs.retained ?_ (invariant _ _ pad))
      exact obs.commitment live (valid.2.2.2.1 _ _)

theorem tracesFromInit {p m c} (ok : Tracks p m c) (valid : p.logical.Protocol) :
    Booted p.logical.layout m.reserve m.target c p.logical.meaning := by
   intro checkpoint a g qs enough
   obtain ⟨live,h,t⟩ := m.target.installed c checkpoint a g
   refine ⟨h,t,allTraces ok valid qs enough _ _ live ?_ (clearEmpty _)⟩
   funext i
   simp [field,Gate.readSlot,h,t,slotsRead]

theorem stepCheck {p : Contract} {m : Image} {c : Config} {n z x}
    (k : Fees c) (valid : p.logical.Protocol)
    (proof : scanBytes n p.logical.layout m.target.code = some z)
    (room : z.bound.Fits m.reserve)
    (read : ∀ (e : Env) w, e.input.length < 2^256 →
       Tree.eval (atEntry p.logical.layout w e) x =
       encode p.logical.layout (p.logical.meaning e (field w e.address)))
    (one : ∀ (e : Env) w, e.input.length < 2^256 → Clear p.fields (field w e.address) →
       x.eval (atEntry p.logical.layout w e) = z.tree.eval (atEntry p.logical.layout w e)) :
    Tracks p m c := by
   intro w e fuel gas has args good
   obtain ⟨len,n0,g0⟩ := args
   obtain ⟨r,h,view,saved,cost⟩ := runsBytes k valid.1 proof w e fuel gas
       (Nat.le_trans room.2 n0) (Nat.le_trans room.1 g0)
   refine ⟨settled w r,?_,settles has ⟨?_,saved,cost.grow room⟩⟩
   · rw [invoke,has.1,SolarTV.EVM.State.execute,h];rfl
   rw [←read _ _ len,one _ _ len good]
   exact view

theorem unpack {p : Contract} {m : Image} {n y} {h : Circuit source}
   (parsed : read m.source = some p)
   (good : h.admissible (.packed p) = true)
   (code : nativeTree m p.logical.layout n = some y)
   (agree : ∀ e w, e.input.length < 2^256 → Clear p.fields (field w e.address) →
      (h.tree (.packed p)).eval (atEntry p.logical.layout w e) =
        Tree.eval (atEntry p.logical.layout w e) y) : ExactAfterCreate m := by
   have front : source.read m.source = some p.logical := by
      simp [Front.read,source,ingest,parsed,Item.meaning]
   obtain ⟨protocol,correct⟩ := h.proof _ good
   change p.logical.Protocol at protocol
   simp only [nativeTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at code
   obtain ⟨_,init,z,path,_,cost,ty⟩ := code
   cases ty
   have opening : priceSafe m = true := by split at init <;> first | assumption | contradiction
   have enough : z.bound.Fits m.reserve := by
     split at cost
     next budget => exact budget
     contradiction
   simp only [priceSafe,Bool.and_eq_true,decide_eq_true_eq] at opening
   have deploy := opening.1
   simp only [admissibleImage,Bool.and_eq_true,decide_eq_true_eq] at deploy
   refine ⟨p,parsed,front,(checkedLayout parsed).1,protocol,deploy.1.2.2,
      opening.2.1,opening.2.2,?_⟩
   intro config fees
   have one := stepCheck fees protocol path enough correct agree
   have create := installs fees.toSchedule opening.1
   have sessions := tracesFromInit one protocol
   exact ⟨create,one,trackedPorts one protocol,sessions,created create sessions⟩

open FromSource

def impossible : Signal → Bool
   | .binary .eq (.literal k) x => decide (x = headKey ∧ Select.low k ≠ 0)
   | _ => false

theorem absentOnShort {l : Layout} {w : Journal} {e : Env} (len : e.input.length < 4)
   {x : Signal} (no : impossible x = true) :
    x.eval (atEntry l w e) = 0 := by
   unfold impossible at no
   split at no
   next k u =>
      rw [decide_eq_true_eq] at no
      rw [no.1]
      change Evm.eq k (Gate.selector e.input) = 0
      rw [eqTest,flagWord,ite_eq_right (fun held : k = Gate.selector e.input => no.2 (by rw [held];exact Select.padded _ len))]
   contradiction

def pruneShort : Tree → Tree
   | .halt x => .halt x
   | .ask c t f => if impossible c then pruneShort f
        else .ask c (pruneShort t) (pruneShort f)

theorem pruneShortLaw {l : Layout} {w : Journal} {e : Env} (len : e.input.length < 4)
    (t : Tree) : (pruneShort t).eval (atEntry l w e) = t.eval (atEntry l w e) := by
    induction t with
    | halt => rfl
    | ask c x y left right =>
       rw [pruneShort,Tree.eval]
       split
       next h => rw [absentOnShort len h,ite_eq_left rfl,right]
       rw [Tree.eval,left,right]

def completePrefix : Tree → Tree
    | .ask c x y => .ask c (if c = Path.short then pruneShort x else x) y
    | t => t

theorem prefixLaw {l : Layout} {w : Journal} {e : Env} (len : e.input.length < 2^256)
    (t : Tree) : (completePrefix t).eval (atEntry l w e) = t.eval (atEntry l w e) := by
    cases t
    case halt => rfl
    case ask c x y =>
      rw [completePrefix,Tree.eval,Tree.eval]
      by_cases h : c = Path.short
      · subst c
        have t : Path.short.eval (atEntry l w e) = flagWord (e.input.length < 4) := by
           change Evm.lt (Series.w e.input.length) (4:Word) = _
           rw [ltTest,natWord _ len]
           rfl
        rw [ite_eq_left rfl,t,flagWord]
        split
        next short => rw [ite_eq_right (by decide),pruneShortLaw short,ite_eq_right (by decide)]
        rfl
      rw [ite_eq_right h]

end Packing
end Language
end LedgerVM

end
