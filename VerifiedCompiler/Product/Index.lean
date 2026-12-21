import VerifiedCompiler.Product.History

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Indexed
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

/-! A finite choice of statement bodies selected by unsimplified
uint256 indices. A failed public getter has an empty revert; an
explicit indexed access fails with Panic(0x32). Neither failure
runs the store or checks write permission. -/

inductive Action where
   | code (s : Flow.Stmt)
   | stopped (boundsError : Bool)

inductive Plan where
   | leaf (action : Action)
   | branch (column : Fin bottom) (limit : Word) (l r : Plan)

def select (a : Input) : Plan → Action
   | .leaf t => t
   | .branch i n l r =>
       if (a i).toNat < n.toNat then select a l else select a r

structure Method where
    name : WordVM.Reader.Text
    args : List ScalarType
    payable : Bool
    returns : List Nat
    body : Plan

abbrev Context := Packing.Fields

def Method.atBody (m : Method) (s : Flow.Stmt) : Flow.Method :=
    ⟨m.name,m.args,m.payable,m.returns,s⟩

def Method.tag (m : Method) := (m.atBody .nop).tag
def Method.sized (m : Method) := decide (m.args.length ≤ bottom)

def runAction (fs : Context) (m : Method) (ro : Bool) (a : Input) (w : Store Word) :
    Action → Behavior
   | .code stmt => Flow.behavior fs (m.atBody stmt) ro a w
   | .stopped boundsError => .failure (if boundsError then report 50 else [])

def behavior (fs : Context) (m : Method) (ro : Bool) (a : Input) (w : Store Word) :=
    runAction fs m ro a w (select a m.body)

theorem outsideLayout {fs : Context} (m : Method) (ro a) (p : Store Word)
    {k : Loc} (absent : k ∉ Packing.table fs) : (behavior fs m ro a p).next p k = p k := by
   rw [behavior]
   cases select a m.body with
   | code stmt => exact Flow.outsideLayout (m.atBody stmt) ro a p absent
   | stopped => rfl

theorem paddingRemains {fs : Context} (m : Method) (ro a)
    {p : Store Word} (ok : Clear fs p) : Clear fs ((behavior fs m ro a p).next p) := by
   rw [behavior]
   cases select a m.body with
   | code stmt => exact Flow.paddingRemains (m.atBody stmt) ro a ok
   | stopped => exact ok

def path (fs : Context) (kit : Path.Rule) (m : Method) : Plan → Tree
   | .leaf (.code stmt) => Flow.entry fs kit (m.atBody stmt)
   | .leaf (.stopped boundsError) => if boundsError then .halt (.panic (.literal 50)) else .halt .refuse
   | .branch i n l r =>
       .ask (.binary .lt (readIndex i) (.literal n)) (path fs kit m l) (path fs kit m r)

theorem pathLaw {fs : Context} (valid : Layout.Valid (Packing.table fs))
    (kit : Path.Rule) (m : Method) (bound : m.args.length ≤ bottom) (w : Journal) (e : Env)
    (safe : kit.valid (atEntry (Packing.table fs) w e)) (s : Plan) :
    (path fs kit m s).eval (atEntry (Packing.table fs) w e) =
      encode (Packing.table fs) (runAction fs m e.isStatic (Tape.args e.input)
         (field w e.address) (select (Tape.args e.input) s)) := by
   induction s with
   | leaf action =>
     cases action with
     | code stmt => exact Flow.executed valid kit (m.atBody stmt) bound _ _ safe
     | stopped boundsError => cases boundsError <;> rfl
   | branch i n l r hl hr =>
     rw [path,Tree.eval,select,Signal.eval,Binary.apply,ltTest,readIndexValue _ _ _ _ i.isLt]
     rw [Signal.eval]
     split
     next guard =>
       have negative : ¬ (Tape.args e.input i).toNat < n.toNat := by
          intro positive
          simp [flagWord,positive] at guard
       rw [ite_eq_right negative]
       exact hr
     next guard =>
       have positive : (Tape.args e.input i).toNat < n.toNat := by
         apply Classical.byContradiction
         intro neg
         apply guard
         simp [flagWord,neg]
       rw [ite_eq_left positive]
       exact hl

def entry (fs : Context) (kit : Path.Rule) (m : Method) := path fs kit m m.body

theorem executed {fs : Context} (valid : Layout.Valid (Packing.table fs))
    (kit : Path.Rule) (m : Method) (bound : m.args.length ≤ bottom) (w : Journal) (e : Env)
    (safe : kit.valid (atEntry (Packing.table fs) w e)) :
    (entry fs kit m).eval (atEntry (Packing.table fs) w e) =
      encode (Packing.table fs) (behavior fs m e.isStatic (Tape.args e.input) (field w e.address)) :=
    pathLaw valid kit m bound w e safe m.body

def Method.port (fs : Context) (m : Method) : Port :=
   ⟨m.tag,fun xs => xs.length = m.args.length ∧ accepts (values xs) 0 m.args = true,
       behavior fs m⟩

def interact (fs : Context) (m : Method) (e : Env) (s : Store Word) : Behavior :=
   if (e.value = 0 ∨ m.payable = true) ∧ 4+32*m.args.length ≤ e.input.length then
     if accepts (Tape.args e.input) 0 m.args then
        behavior fs m e.isStatic (Tape.args e.input) s
     else .failure []
   else .failure []

def look (fs : Context) (e : Env) (s : Store Word) : List Method → Behavior
   | [] => .failure []
   | m::ms =>
       if e.input.take 4 = m.tag.bytes then interact fs m e s
       else look fs e s ms

def mean (fs : Context) (ms : List Method) (e : Env) (s : Store Word) :=
   if e.input.length < 4 then Behavior.failure [] else look fs e s ms

structure Contract where
    fields : Context
    methods : List Method

def model (p : Contract) : Model :=
   ⟨Packing.table p.fields,p.methods.map (Method.port p.fields),mean p.fields p.methods⟩

theorem footprint (fs : Context) (ds : List Method) :
    Local (Packing.table fs) (mean fs ds) := by
   intro e s key miss
   unfold mean
   split
   · rfl
   induction ds with
   | nil => rfl
   | cons m ds ih =>
      rw [look];split
      · unfold interact
        split
        · split
          · exact outsideLayout _ _ _ _ miss
          rfl
        rfl
      exact ih

def keys (ds : List Method) := ds.map (·.tag.key)

theorem receives (fs : Context) (ds : List Method) {d : Method}
    (index : (keys ds).Nodup) (mem : d ∈ ds)
    (xs : List Word) (good : (d.port fs).use xs) (e : Env) (s : Store Word) :
    mean fs ds (portCall (d.port fs) xs e) s =
       behavior fs d e.isStatic (values xs) s := by
  let ce := portCall (d.port fs) xs e
  obtain ⟨arity,parts⟩ := good
  have len : ce.input.length = 4 + 32*d.args.length := by
    change (wire d.tag xs).length = _
    rw [emitSize,arity]
  have hit : ce.input.take 4 = d.tag.bytes := exactBytes _ _
  rw [mean,ite_eq_right (show ¬ ce.input.length < 4 by omega)]
  change look fs ce s ds = _
  induction ds with
  | nil => contradiction
  | cons first ds ih =>
    rw [look]
    rw [keys,List.map_cons,List.nodup_cons] at index
    rcases List.mem_cons.mp mem with same|later
    · subst first
      have allowed :
         (ce.value = 0 ∨ d.payable = true) ∧ 4+32*d.args.length ≤ ce.input.length :=
           ⟨Or.inl rfl,Nat.le_of_eq len.symm⟩
      have data : Tape.args ce.input = values xs := wordsRead _ _
      rw [ite_eq_left hit,interact,ite_eq_left allowed,data,ite_eq_left parts]
      rfl
    have miss : ce.input.take 4 ≠ first.tag.bytes := by
      intro v
      have h1 := (alignedTag d.tag ce (by omega)).mpr hit
      have h2 := (alignedTag first.tag ce (by omega)).mpr v
      exact index.1 (List.mem_map.mpr ⟨d,later,h1.trans h2.symm⟩)
    rw [ite_eq_right miss]
    exact ih index.2 later

def eligible (p : Contract) :=
    let ms := p.methods
    decide (Layout.Valid (Packing.table p.fields)) && !ms.isEmpty &&
      decide (keys ms).Nodup && ms.all Method.sized

theorem validPorts {p : Contract} (ok : eligible p = true) :
    (model p).Protocol := by
   simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨valid,yes⟩,distinct⟩,typed⟩ := ok
   refine ⟨valid,?_,?_,footprint _ _,?_⟩
   · simpa [model] using yes
   · simpa only [keys,model,List.map_map,Function.comp_def,Method.port] using distinct
   intro m inside
   obtain ⟨u,mem,rfl⟩ := List.mem_map.mp inside
   have cap : u.args.length ≤ bottom :=
      of_decide_eq_true (List.all_eq_true.mp typed u mem)
   refine ⟨⟨List.replicate u.args.length 0,List.length_replicate,acceptsZero _ _ _⟩,?_⟩
   intro xs good
   have len : xs.length = u.args.length := good.1
   refine ⟨?_,receives p.fields _ distinct mem xs good⟩
   rw [emitSize,len]
   unfold bottom at cap
   omega

open FromSource (rejectCall)

def route (kit : Path.Strategy) (fs : Context) (paid : Bool) (m : Method) : Tree :=
  if paid && !m.payable then rejectCall else
    .ask (.binary .lt width (.literal (Series.w (4+32*m.args.length))))
      rejectCall (gates (entry fs (kit.rules m.args) m) 0 m.args)

def routes (kit : Path.Strategy) (fs : Context) (paid : Bool) : List Method → Tree
  | [] => rejectCall
  | m::ms =>
       .ask (.binary .eq (.literal m.tag.key) headKey)
          (route kit fs paid m) (routes kit fs paid ms)

def program (kit : Path.Strategy) (fs : Context) (ms : List Method) : Tree :=
  .ask coin (if ms.any Method.payable then routes kit fs true ms else rejectCall)
      (routes kit fs false ms)

theorem countGuard (l : Layout) (w : Journal) (e : Env)
    (len : e.input.length < 2^256) {n : Nat} (bound : n ≤ bottom) :
    (Signal.binary .lt width (.literal (Series.w (4+32*n)))).eval (atEntry l w e) =
       flagWord (e.input.length < 4+32*n) := by
   change Evm.lt (Series.w e.input.length) (Series.w (4+32*n)) = _
   rw [ltTest,natWord _ len,natWord _ (by unfold bottom at bound;omega)]

theorem routing (kit : Path.Strategy) {fs : Context} (ok : Layout.Valid (Packing.table fs))
    (w : Journal) (e : Env) (bound : e.input.length < 2^256) (d : Method) (good : d.sized = true) :
   (route kit fs (decide (e.value ≠ 0)) d).eval (atEntry (Packing.table fs) w e) =
     encode (Packing.table fs) (interact fs d e (field w e.address)) := by
  have arity : d.args.length ≤ bottom := of_decide_eq_true good
  have permit : ((decide (e.value ≠ 0) && !d.payable) = true) ↔
      ¬(e.value = 0 ∨ d.payable = true) := by simp
  simp only [route,interact,permit]
  split
  next fail => rw [ite_eq_right (fun h => fail h.1)];rfl
  next active =>
    rw [Tree.eval,countGuard _ w e bound arity]
    by_cases short : e.input.length < 4+32*d.args.length
    · rw [flagWord,ite_eq_left short,ite_eq_right (show (1:Word) ≠ 0 by decide),
        ite_eq_right (fun h => Nat.not_le_of_lt short h.2)]
      rfl
    have admittedCall := Classical.not_not.mp active
    rw [flagWord,ite_eq_right short,ite_eq_left rfl,
      ite_eq_left ⟨admittedCall,Nat.le_of_not_lt short⟩,screened _ _ _ _ _ _ (by omega)]
    split
    next ready => exact executed ok _ _ arity w e (kit.justifies _ _ _ _ arity ready)
    rfl

theorem raw (kit : Path.Strategy) {fs : Context} (ok : Layout.Valid (Packing.table fs)) (w : Journal) (e : Env)
    (bound : e.input.length < 2^256) (ds : List Method) (valid : ds.all Method.sized = true) :
    (routes kit fs (decide (e.value ≠ 0)) ds).eval (atEntry (Packing.table fs) w e) =
       encode (Packing.table fs) (mean fs ds e (field w e.address)) := by
   induction ds with
   | nil => simp only [mean,look,ite_self];rfl
   | cons d ds ih =>
      obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp valid
      have sel : (Signal.binary .eq (.literal d.tag.key) headKey).eval (atEntry (Packing.table fs) w e) =
         flagWord (d.tag.key = Gate.selector e.input) := eqTest _ (Gate.selector e.input)
      rw [routes,Tree.eval,sel,routing kit ok _ _ bound _ head,ih rest,mean,mean,look]
      by_cases short : e.input.length < 4
      · have no : interact fs d e (field w e.address) = .failure [] := by
          rw [interact,ite_eq_right (fun h => Nat.not_le_of_lt short (by have := h.2;omega : 4 ≤ e.input.length))]
        rw [ite_eq_left short,ite_eq_left short,no,ite_self]
      simp only [ite_eq_right short,flagWord,alignedTag d.tag e (by omega)]
      by_cases hit : e.input.take 4 = d.tag.bytes
      · rw [ite_eq_left hit,ite_eq_left hit,ite_eq_right (by decide)]
      rw [ite_eq_right hit,ite_eq_right hit,ite_eq_left rfl]

theorem allFree (fs : Context) (e : Env) (s : Store Word)
    (paid : e.value ≠ 0) (ds : List Method) (none : ds.any Method.payable = false) :
    mean fs ds e s = .failure [] := by
  rw [mean]
  split
  · rfl
  induction ds with
  | nil => rfl
  | cons p ds ih =>
     simp only [List.any_cons,Bool.or_eq_false_iff] at none
     simp only [look,interact,paid,none.1,Bool.false_eq_true,or_self,false_and,
       ite_false,ih none.2,ite_self]

theorem programLaw (kit : Path.Strategy) {fs : Context} {ds} (ok : eligible ⟨fs,ds⟩ = true)
    (e : Env) (w : Journal) (bound : e.input.length < 2^256) :
    (program kit fs ds).eval (atEntry (Packing.table fs) w e) = encode (Packing.table fs) (mean fs ds e (field w e.address)) := by
   have well := (validPorts ok).1
   have valid := ((Bool.and_eq_true _ _).mp ok).2
   have whole := raw kit (fs:=fs) well w e bound ds valid
   rw [program,Tree.eval,show coin.eval (atEntry (Packing.table fs) w e) = e.value from rfl]
   split
   next free => simpa only [free,ne_eq,not_true_eq_false,decide_false] using whole
   next paid =>
     rw [decide_eq_true paid] at whole
     cases no : ds.any Method.payable with
     | true => exact whole
     | false => rw [allFree _ _ _ paid ds no];rfl

def language (read : Bytes → Option Contract) : Front Contract := ⟨read,model⟩

def generator (kit : Path.Strategy) (read : Bytes → Option Contract) :
    Circuit (language read) where
  tree p := contractTests (program kit p.fields p.methods)
  admissible := eligible
  proof p ok :=
    ⟨validPorts ok,fun e w bound => (reduced _ _).trans
       (programLaw kit (fs:=p.fields) (ds:=p.methods) ok e w bound)⟩

theorem full (kit : Path.Strategy) (read : Bytes → Option Contract) :
    Guarantee (generator kit read) := every _

theorem preservedRaw (fs : Context) (ds : List Method) (e : Env) {s : Store Word}
    (ok : Clear fs s) : Clear fs ((mean fs ds e s).next s) := by
    rw [mean];split
    · exact ok
    induction ds
    case nil => exact ok
    case cons m ms ih =>
       rw [look];split
       · unfold interact;split
         · split
           · exact paddingRemains _ _ _ ok
           exact ok
         exact ok
       exact ih

/-! Array lookup is full-word unsigned indexing. This is not a
modulo reduction or a truncated address. Prove a decision tree selects
exactly the named element, and returns the designated error on every
out-of-bounds word. -/

def staircase (i : Fin bottom) (bad : Plan) : Nat → List Plan → Plan
   | _,[] => bad
   | k,p::ps => .branch i (Series.w (k+1)) p (staircase i bad (k+1) ps)

theorem exactIndex (a : Input) (i : Fin bottom) (bad : Plan)
    (k : Nat) (xs : List Plan) (cap : k + xs.length < 2^256)
    (lo : k ≤ (a i).toNat) :
    select a (staircase i bad k xs) =
      select a ((xs[(a i).toNat-k]?).getD bad) := by
   induction xs generalizing k with
   | nil => simp [staircase]
   | cons x xs ih =>
      rw [List.length_cons] at cap
      rw [staircase,select,natWord _ (by omega)]
      split
      next h =>
        rw [show (a i).toNat-k=0 by omega];rfl
      next h =>
        rw [show (a i).toNat-k=((a i).toNat-(k+1))+1 by omega,
          List.getElem?_cons_succ]
        exact ih (k+1) (by omega) (by omega)

def casesAt (i : Fin bottom) (bad : Plan) (xs : List Plan) : Plan :=
   .branch i (Series.w xs.length) (staircase i bad 0 xs) bad

theorem decision (a : Input) (i : Fin bottom) (bad : Plan)
    (xs : List Plan) (cap : xs.length < 2^256) :
    select a (casesAt i bad xs) = select a ((xs[(a i).toNat]?).getD bad) := by
   rw [casesAt,select,natWord _ cap]
   split
   · exact exactIndex _ _ _ _ _ (by omega) (by omega)
   next h => rw [List.getElem?_eq_none (by omega)];rfl

def access (i : Fin bottom) (panicOnError : Bool) :=
   casesAt i (.leaf (.stopped panicOnError))

theorem inBounds (a : Input) (i : Fin bottom) (t : Bool)
    (xs : List Plan) (cap : xs.length < 2^256)
    (near : (a i).toNat < xs.length) :
    select a (access i t xs) = select a xs[(a i).toNat] := by
   rw [access,decision a i _ xs cap,List.getElem?_eq_getElem near];rfl

theorem badIndex (a : Input) (i : Fin bottom) (t : Bool)
    (xs : List Plan) (cap : xs.length < 2^256)
    (far : xs.length ≤ (a i).toNat) :
    select a (access i t xs) = .stopped t := by
   rw [access,decision a i _ xs cap,List.getElem?_eq_none far];rfl

theorem explicitVsGetter (m : Method) (fs : Context) (a : Input) (i : Fin bottom)
    (xs : List Plan) (cap : xs.length < 2^256)
    (far : xs.length ≤ (a i).toNat) (ro : Bool) (s : Store Word) :
    behavior fs {m with body := access i true xs} ro a s = .failure (report 50) ∧
    behavior fs {m with body := access i false xs} ro a s = .failure [] := by
   simp only [behavior,badIndex a i _ xs cap far];exact ⟨rfl,rfl⟩
end Indexed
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
namespace Indexed
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

open WordVM.Reader (Tokens Text word identifier nat? eat)
open Product (Key Trail Link Index Var)

structure Pin where
  key : Nat
  rest : Trail
  row : Link

def rooted (idx : Index) (name : Text) : List Pin :=
   idx.zipIdx.filterMap fun (x,k) =>
      if x.root = name then some ⟨k,x.path,x⟩ else none

def children (pins : List Pin) (k : Key) : List Pin :=
   pins.filterMap fun x =>
      match x.rest with
      | a::t => if k = a then some {x with rest:=t} else none
      | [] => none

def aperture (pins : List Pin) : Option Nat := do
   let seq ← pins.mapM (fun x => do
       let .element i :: _ := x.rest | none
       return i+1)
   let n := seq.foldl Nat.max 0
   guard (0 < n && n ≤ 4096)
   return n

theorem bound {pins n} (ok : aperture pins = some n) : 0 < n ∧ n < 2^256 := by
   simp only [aperture,guard,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at ok
   obtain ⟨xs,_,_,q,r⟩ := ok
   cases r
   split at q
   next good => simp only [Bool.and_eq_true,decide_eq_true_eq] at good;omega
   contradiction

theorem fromRoot {idx name p} (h : p ∈ rooted idx name) :
    idx[p.key]? = some p.row ∧ p.row.root = name ∧ p.rest = p.row.path := by
    obtain ⟨⟨x,i⟩,member,eq⟩ := List.mem_filterMap.mp h
    simp only at eq
    split at eq
    next hit =>
      cases eq
      exact ⟨List.mem_zipIdx_iff_getElem?.mp member,hit,rfl⟩
    contradiction

theorem fromChild {xs k p} (h : p ∈ children xs k) :
    {p with rest := k::p.rest} ∈ xs := by
   obtain ⟨q,mem,eq⟩ := List.mem_filterMap.mp h
   obtain ⟨a,rest,row⟩ := q
   cases rest with
   | nil => contradiction
   | cons head tail =>
     dsimp only at eq
     split at eq
     next yes =>
       subst k
       cases eq
       exact mem
     contradiction

inductive FieldStep where
 | fixed (key : Key)
 | argument (index : Fin bottom)
  deriving Repr

def point (a : Input) : FieldStep → Key
   | .fixed k => k
   | .argument i => .element (a i).toNat

abbrev Finish := List Pin → Option Plan

def build (bad : Bool) (cont : Finish) : List FieldStep → List Pin → Option Plan
  | [],pins => cont pins
  | .fixed k::ts,pins => build bad cont ts (children pins k)
  | .argument i::ts,pins => do
     let n ← aperture pins
     let xs ← (List.range n).mapM (fun j => build bad cont ts (children pins (.element j)))
     return access i bad xs

theorem numbered {α β : Type} (f : α → Option β) {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧
      ∀ (i : Nat) (a : α), xs[i]? = some a → ∃ b, ys[i]? = some b ∧ f a = some b := by
   induction xs generalizing ys with
   | nil =>
      simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at h
      subst ys;simp
   | cons x xs ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
      obtain ⟨b,p,z,q,eq⟩ := h
      cases eq
      obtain ⟨len,same⟩ := ih q
      refine ⟨by rw [List.length_cons,List.length_cons,len],?_⟩
      intro i a hit
      cases i with
      | zero =>
         have hax : x = a := Option.some.inj hit
         subst a
         exact ⟨_,rfl,p⟩
      | succ i => exact same i _ hit

/-- Direct source traversal reads the runtime index as a mathematical
unsigned word. The target decision diagram and these lookups are
different programs: each edge of the diagram must reproduce a lookup. -/
def follow (a : Input) : List FieldStep → List Pin → Option (List Pin)
  | [],ps => some ps
  | .fixed k::steps,ps => follow a steps (children ps k)
  | .argument i::steps,ps => do
     let n ← aperture ps
     guard ((a i).toNat < n)
     follow a steps (children ps (.element (a i).toNat))

theorem selects (a : Input) {b f ts ps r} (ok : build b f ts ps = some r) :
   ((follow a ts ps = none) ∧ select a r = .stopped b) ∨
      ∃ qs v, follow a ts ps = some qs ∧ f qs = some v ∧ select a r = select a v := by
   induction ts generalizing ps r with
   | nil => exact Or.inr ⟨ps,r,rfl,ok,rfl⟩
   | cons st ts ih =>
     cases st with
     | fixed k => exact ih (ps:=children ps k) ok
     | argument i =>
       simp only [build,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
       obtain ⟨n,read,steps,elements,eq⟩ := ok
       cases eq
       obtain ⟨len,accessed⟩ := numbered _ elements
       rw [List.length_range] at len
       have cap := bound read
       rw [follow,read,Option.bind_eq_bind,Option.bind_some]
       by_cases inside : (a i).toNat < n
       · obtain ⟨v,index,item⟩ :=
           accessed (a i).toNat _ (List.getElem?_range inside)
         simp only [guard,ite_eq_left inside,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
         rw [access,decision _ _ _ _ (by omega),index]
         exact ih item
       exact Or.inl ⟨by simp [guard,inside],badIndex _ _ _ _ (by omega) (by omega)⟩

theorem remains {a : Input} {ts ps qs} (ok : follow a ts ps = some qs)
    {p : Pin} (mem : p ∈ qs) :
    {p with rest := ts.map (point a) ++ p.rest} ∈ ps := by
   induction ts generalizing ps with
   | nil =>
      cases ok;exact mem
   | cons step ts ih =>
     simp only [List.map_cons,List.cons_append]
     apply fromChild (p:={p with rest := ts.map (point a) ++ p.rest})
     apply ih
     cases step with
     | fixed k => exact ok
     | argument i =>
        simp only [follow,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
        exact ok.choose_spec.2.choose_spec.2

def Beyond (a : Input) : List FieldStep → List Pin → Prop
  | [],_ => False
  | .fixed k::ts,ps => Beyond a ts (children ps k)
  | .argument i::ts,ps => ∃ n, aperture ps = some n ∧
     (n ≤ (a i).toNat ∨ Beyond a ts (children ps (.element (a i).toNat)))

theorem far {a : Input} {b f ts ps r} (ok : build b f ts ps = some r) :
   follow a ts ps = none ↔ Beyond a ts ps := by
   induction ts generalizing ps r with
   | nil => exact iff_of_false (by intro h;contradiction) id
   | cons st ts ih =>
     cases st with
     | fixed k => exact ih (ps:=children ps k) ok
     | argument i =>
       simp only [build,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
       obtain ⟨n,read,steps,elements,_⟩ := ok
       have accessed := (numbered _ elements).2
       simp only [Beyond,follow,read,Option.bind_eq_bind,Option.bind_some,Option.some.injEq,
          exists_eq_left']
       by_cases inside : (a i).toNat < n
       · obtain ⟨_,_,item⟩ := accessed _ _ (List.getElem?_range inside)
         simp only [guard,ite_eq_left inside,Option.pure_def,
           Option.bind_some,ih item,Nat.not_le_of_lt inside,false_or]
       simp only [guard,ite_eq_right inside,
          Nat.le_of_not_lt inside,true_or]
       exact iff_of_true rfl trivial

theorem scopeLaw (a : Input) {idx name b f ts r} (ok : build b f ts (rooted idx name) = some r) :
   (Beyond a ts (rooted idx name) ∧ select a r = .stopped b) ∨
      ∃ qs v, f qs = some v ∧ select a r = select a v ∧
        ∀ x ∈ qs, idx[x.key]? = some x.row ∧ x.row.root = name ∧
          ts.map (point a) ++ x.rest = x.row.path := by
   rcases selects a ok with ⟨miss,cut⟩ | ⟨qs,v,good,last,act⟩
   · exact Or.inl ⟨(far ok).mp miss,cut⟩
   exact Or.inr ⟨qs,v,last,act,fun _ mem => fromRoot (remains good mem)⟩
end Indexed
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
namespace Indexed
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

open WordVM.Reader (Tokens Text word identifier eat nat?)
open Product (Key Trail Link Index Var)

/-! Front-end for fixed-length arrays, nested records and indexed leaves.
The declaration determines the number of alternatives, not an inferred
test bound. Only a previously typed unsigned input may select dynamically.
A method using a projection must not assign to its index before access. -/

def subscript (args : Locals) (x : Text) : Option FieldStep := do
    if let some i := nat? x then return .fixed (.element i)
    let some s := named args x | none
    let .uint _ := s.ty | none
    if h : s.index < bottom then return .argument ⟨s.index,h⟩
    none

def descend (args : Locals) : Nat → Tokens → Option (List FieldStep × Tokens)
  | 0,_ => none
  | n+1,[46]::x::xs => do
      guard (identifier x)
      let (trail,tail) ← descend args n xs
      return (.fixed (.member x) :: trail,tail)
  | n+1,[91]::k::[93]::xs => do
      let v ← subscript args k
      let (trail,tail) ← descend args n xs
      return (v :: trail,tail)
  | _+1,[46]::_ | _+1,[91]::_ => none
  | _+1,xs => some ([],xs)

structure Place where
    name : Text
    route : List FieldStep

def reference (args : Locals) (ts : Tokens) : Option (Place × Tokens) := do
   let name::xs := ts | none
   let (trail,tail) ← descend args (xs.length+1) xs
   return (⟨name,trail⟩,tail)

def usePath (idx : Index) (p : Place) (k : Pin → Option Plan) : Option Plan :=
    build true (fun ps => do
       let [q] := ps | none
       guard q.rest.isEmpty
       k q) p.route (rooted idx p.name)

theorem pinLaw (a : Input) {idx p k t} (hit : usePath idx p k = some t) :
    (Beyond a p.route (rooted idx p.name) ∧ select a t = .stopped true) ∨
    ∃ q v, k q = some v ∧ select a t = select a v ∧
       idx[q.key]? = some q.row ∧ q.row.root = p.name ∧
       q.row.path = p.route.map (point a) := by
    unfold usePath at hit
    rcases scopeLaw a hit with bad | ⟨qs,v,finish,same,links⟩
    · exact Or.inl bad
    split at finish
    next q =>
       have proof := links q List.mem_cons_self
       simp only [guard,Option.bind_eq_bind] at finish
       split at finish
       next good =>
          rw [List.isEmpty_iff.mp good,List.append_nil] at proof
          exact Or.inr ⟨q,v,finish,same,proof.1,proof.2.1,proof.2.2.symm⟩
       contradiction
    contradiction

def dimensions : Trail → Nat
    | .element _::xs => dimensions xs + 1
    | _ => 0

def dimensionSteps : Nat → Nat → Option (List FieldStep)
    | _,0 => some []
    | i,n+1 => do
        if h : i < bottom then
           return .argument ⟨i,h⟩ :: (← dimensionSteps (i+1) n)
        none

def automatic (idx : Index) (x : Var) : Option Method := do
    let pins := rooted idx x.name
    let some p := pins.head? | none
    let n := dimensions p.rest
    let dims ← dimensionSteps 0 n
    let body ← build false (fun ps => do
      guard (!ps.isEmpty && ps.all (fun z => Product.recordView z.rest))
      return .leaf (.code (.give (ps.map fun z => .ref (n+z.key))))) dims pins
    return ⟨x.name,List.replicate n (.uint 31),false,[],body⟩

def autoMethods (xs : List Var) :=
    (xs.filter (·.exposed)).mapM (automatic (Product.labels xs))

/-! Keep fixed projections, the entire old statement language and
new indexed operations in a single contract. A dynamic address must
be resolved on every reachable arm, before a write or a return.
Expressions with side effects on address evaluation are not silently
rewritten. -/
def indexed (idx : Index) (inputs scope : Locals) (rets : List ScalarType)
    (ts : Tokens) : Option Plan := do
   let first::more := ts | none
   let simple := fun (seq : Tokens) => do
      let ctx : Flow.Scope := ⟨scope.length,rets,false,false⟩
      let (s,[]) ← Flow.statement ctx (seq.length+1) scope seq | none
      return Plan.leaf (.code s)
   if first == word "return" then
      let (place,[[59]]) ← reference inputs more | none
      return ← usePath idx place (fun q => simple [first,q.row.symbol,[59]])
   if first == word "delete" then
      let (place,[[59]]) ← reference inputs more | none
      return ← usePath idx place (fun q => simple [first,q.row.symbol,[59]])
   let (place,tail) ← reference inputs ts
   usePath idx place fun q => do
      if let [op,[59]] := tail then
        guard (op == [43,43] || op == [45,45])
        return ← simple (q.row.symbol :: tail)
      let op::rhs := tail | none
      guard (op == [61] || (assignmentOp op).isSome)
      if let [v,[59]] := rhs then
        if (named inputs v).isSome || (nat? v).isSome || v == word "true" || v == word "false" then
          return ← simple (q.row.symbol :: tail)
      let (expr,[[59]]) ← reference inputs rhs | none
      usePath idx expr (fun src => simple [q.row.symbol,op,src.row.symbol,[59]])

def endBlock : Nat → Tokens → Option (Tokens × Tokens)
    | _,[] => none
    | 0,[125]::ts => some ([],ts)
    | k,x::xs => do
        let m := if x == [123] then k+1 else if x == [125] then k-1 else k
        let (items,after) ← endBlock m xs
        return (x :: items,after)

def method (ds : List Var) (ts : Tokens) : Option (Method × Tokens) := do
    let (name,args,paid,after) ← headSignature ts
    guard (!Flow.builtin name)
    let inputs ← Width.start [] args
    let vars ← Width.start inputs ((Product.declarations ds).map (fun f => Param.mk f.name f.ty))
    let (rets,tokens) ← if let some s := eat (word "returns") after then params s else some ([],after)
    let inner ← Width.start vars rets
    let idx := Product.labels ds
    guard (idx.all (fun x => (named inputs x.root).isNone &&
              (named inner x.root).isNone && name != x.root))
    let (items,rest) ← endBlock 0 (← eat [123] tokens)
    let results := rets.map Param.ty
    let ctx : Flow.Scope := { floor := vars.length, results }
    let action ← if let some body := Product.resolve idx items then do
        let (s,[]) ← Flow.block ctx (body.length+2) inner (body ++ [[125]]) | none
        pure (Plan.leaf (.code s))
      else indexed idx inputs inner results items
    return (⟨name,args.map Param.ty,paid,(List.range rets.length).map (vars.length + ·),action⟩,rest)

def functions (ds : List Var) : Nat → Tokens → Option (List Method)
   | _,[[125]] => some []
   | 0,_ => none
   | fuel+1,ts => do
      let (f,rest) ← method ds ts
      return f::(← functions ds fuel rest)

def resolve (u : Product.Unit) : Option Contract := do
   let slots ← Product.arrange (Product.plan u.data) (startAt u.atSlot)
   guard (Product.safeIndex (Product.labels u.data) u.body)
   let getters ← autoMethods u.data
   let user ← functions u.data (u.body.length+1) u.body
   guard (!(getters ++ user).isEmpty)
   return ⟨slots,getters ++ user⟩

def read (src : Bytes) : Option Contract := (Product.analyze src).bind resolve
def source := language read
def forChoice (sel : Path.Selection) := generator (Path.strategy sel) read
def compiler := forChoice (Path.allWidths false)

theorem compilerCorrect : Guarantee compiler := every _
def parses (s : String) :=
   ((read (WordVM.Reader.raw (word ("contract C { "++s++" }")))).map
       (fun t => (t.fields.length, t.methods.length)))

theorem concrete :
   parses "uint256[3] public book; function get(uint256 i) external view returns (uint256) {return book[i];} function replace(uint256 i, uint256 n) external { book[i] = n; }" = some (3,3) ∧
   parses "struct P { uint32 a; uint64 b; } P[3] public all; function copy(uint i, uint j) external { all[i].b = all[j].b; }" = some (6,2) ∧
   parses "uint32[2][2] public book; function get(uint i, uint j) external view returns (uint32) {return book[i][j];}" = some (4,2) ∧
   parses "uint8[2] arr; function drop(uint i) external { delete arr[i]; }" = some (2,1) ∧
   parses "uint8[2] arr; function f(int i) external { arr[i]++; }" = none ∧
   parses "uint8[2] arr; function f(uint i) external { i++; arr[i]++; }" = none ∧
   parses "uint8[2] arr; function f(uint i) external { arr[i] = zzMember0; }" = none ∧
   parses "uint[3] book; function pick(uint i) external view returns (uint) {return book[3];}" = none := by
   decide +kernel
theorem layout {s c} (ok : read s = some c) :
   ∃ u, Product.analyze s = some u ∧
     Product.arrange (Product.plan u.data) (startAt u.atSlot) = some c.fields ∧
     Product.safeIndex (Product.labels u.data) u.body = true ∧
     Clean c.fields ∧
     c.fields.map (fun f => f.part.ty) = (Product.labels u.data).map Link.ty ∧
     c.fields.length = (Product.labels u.data).length ∧
     (Product.declarations u.data).map Packing.Decl.name =
        (Product.labels u.data).map Link.symbol := by
   simp only [read,resolve,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def] at ok
   obtain ⟨u,original,fs,placed,_,fresh,_,_,_,_,_,_,same⟩ := ok
   cases same
   exact ⟨u,original,placed,by split at fresh <;> first | assumption | contradiction,
      Product.binding placed⟩

def Generated (m : Image) := Domain compiler m.source ∧
    baseline compiler m.source = some m ∧ Preserves source.read m

def wasCompiled (m : Image) : Bool :=
   match baseline compiler m.source with
   | some out => Sealed.identical out m
   | none => false

theorem cameFrom {m : Image} (ok : wasCompiled m = true) : Generated m := by
   unfold wasCompiled at ok
   split at ok
   next b cut =>
     cases Sealed.exactBytes.mp ok
     obtain ⟨dom,_,law⟩ := Language.issued compiler cut
     exact ⟨dom,cut,law⟩
   contradiction
end Indexed
end Language
end LedgerVM

end
