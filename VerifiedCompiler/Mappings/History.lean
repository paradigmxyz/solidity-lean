import VerifiedCompiler.Mappings.Key

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Variable
open WordVM Timeline
open WordVM.Routes (Call)
open Persistent (ready invoke atHome)
open LedgerVM.Source (Proceed use reply)

/-! Dynamic footprints are chosen by the source *at each invocation*.
The all-calls judgment still constrains every physical storage slot.
No disjointness between keys in the same or different transactions is
assumed. The frame can change only the footprint it actually denotes. -/

structure Interface where
  foot : Env → Layout
  ports : List Port
  meaning : Eval

def Interface.Protocol (d : Interface) : Prop :=
   (∀ e, (d.foot e).Valid) ∧ d.ports ≠ [] ∧ (d.ports.map (·.label.key)).Nodup ∧
   (∀ e s k, k ∉ d.foot e → (d.meaning e s).next s k = s k) ∧
   ∀ p ∈ d.ports, (∃ xs, p.use xs) ∧
     ∀ xs, p.use xs → (wire p.label xs).length < 2^256 ∧
       ∀ e s, d.meaning (portCall p xs e) s = p.body e.isStatic (values xs) s

def Models (c : Config) (m : Image) (d : Interface) : Prop :=
   ∀ (w : Journal) (e : Env) n g, ready w e.address m.target.code →
    Adequate m.reserve e n g → ∃ r,
       invoke c n g w e = .ok r ∧
       Done (d.foot e) w e.address m.target.code g m.reserve
        (d.meaning e (field w e.address)) r

def Complete (c : Config) (m : Image) (d : Interface) :=
   ∀ p ∈ d.ports, (∃ xs, p.use xs) ∧
    ∀ xs, p.use xs → ∀ (w : Journal) (e : Env), ready w e.address m.target.code →
    ∃ r, invoke c m.reserve.steps m.reserve.gas w (portCall p xs e) = .ok r ∧
       Done (d.foot (portCall p xs e)) w e.address m.target.code m.reserve.gas m.reserve
        (p.body e.isStatic (values xs) (field w e.address)) r

theorem complete {c : Config} {m : Image} {d : Interface} (p : d.Protocol)
    (ok : Models c m d) : Complete c m d := by
  intro f mem
  obtain ⟨has,beh⟩ := p.2.2.2.2 f mem
  refine ⟨has,?_⟩
  intro xs use w e live
  obtain ⟨bound,chosen⟩ := beh xs use
  have step := ok w (portCall f xs e) _ _ live ⟨bound,(Nat.le_refl _),(Nat.le_refl _)⟩
  rw [chosen] at step
  exact step

inductive Chain (m : Image) (d : Interface) (a : Address) (c : Config) :
    Store Word → Journal → List Event → Prop where
  | done {s w} (live : ready w a m.target.code) (endState : field w a = s) :
       Chain m d a c s w []
  | split {s w tail} (live : ready w a m.target.code) (state : field w a = s)
      (remaining : Chain m d a c (reset s) (restart w) tail) :
       Chain m d a c s w (.newTransaction::tail)
  | call {s w tail} {q : Call} {r} (live : ready w a m.target.code) (state : field w a = s)
      (actual : invoke c q.fuel q.budget w (atHome q.env a) = .ok r)
      (matchCall : Done (d.foot (atHome q.env a)) w a m.target.code q.budget m.reserve
         (d.meaning (atHome q.env a) s) r)
      (remaining : Chain m d a c ((d.meaning (atHome q.env a) s).next s) r.world tail) :
       Chain m d a c s w (.call q::tail)

theorem traces {m d c} (p : Interface.Protocol d) (h : Models c m d)
    {a : Address} (ev : List Event)
    (enough : ∀ q ∈ ev, Allowed m.reserve q)
    (s : Store Word) (w : Journal) (live : ready w a m.target.code)
    (eq : field w a = s) : Chain m d a c s w ev := by
    induction ev generalizing s w with
    | nil => exact .done live eq
    | cons e es ih =>
        cases eq
        have budget := enough e List.mem_cons_self
        specialize ih (fun i mem => enough i (List.mem_cons_of_mem _ mem))
        cases e with
        | newTransaction =>
           exact .split live rfl (ih _ _ (Timeline.unchanged live) (Timeline.storage w a))
        | call q =>
           obtain ⟨r,hit,obs⟩ := h w (atHome q.env a) q.fuel q.budget live budget
           exact .call live rfl hit obs (ih _ _ obs.retained
              (obs.commitment live (p.2.2.2.1 _ _)))

def Replay (m : Image) (d : Interface) (c : Config) :=
    ∀ checkpoint a g (ev : List Event), (∀ q ∈ ev, Allowed m.reserve q) →
      let w := (m.target.deposit c checkpoint a g).world
      Chain m d a c (fun _ => 0) w ev

theorem deploys {m d c} (p : Interface.Protocol d) (h : Models c m d) : Replay m d c := by
   intro checkpoint a g ev enough
   obtain ⟨live,x,t⟩ := m.target.installed c checkpoint a g
   refine traces p h ev enough _ _ live ?_
   funext i
   simp [field,Gate.readSlot,x,t,slotsRead]

def Boot (c : Config) (m : Image) (d : Interface) : Prop :=
  let a := Found.sampleAddress
  let w := (Sealed.entry c m).world
  a ≠ 0 ∧
  executeCreation (run 10 c) c Found.initial Found.root none 0
    m.target.init m.target.required = .ok (Sealed.entry c m) ∧
  ready w a m.target.code ∧
  (account w a).storage = [] ∧ (account w a).transient = [] ∧
  ∀ (qs : List Event), (∀ q ∈ qs, Allowed m.reserve q) →
      Chain m d a c (fun _ => 0) w qs

theorem created {c : Config} {m : Image} {d : Interface}
    (creation : m.target.Creates c)
    (hist : Replay m d c) : Boot c m d := by
  obtain ⟨free,loc,nz,valid⟩ := Found.ready []
  have addr : Found.named (Found.creator Found.initial Found.root) none m.target.init =
      Found.sampleAddress := loc
  rw [loc] at nz valid
  have ok := creation Found.initial Found.root none 0 m.target.required 10 (Nat.le_refl _) (Nat.le_refl _)
  simp only [Pair.prediction,free,addr,valid,Bool.false_eq_true,ite_false,ite_true] at ok
  obtain ⟨live,store,tmp⟩ := m.target.installed c Sealed.checkpoint Found.sampleAddress m.target.required
  exact ⟨nz,ok,live,store,tmp,
    fun qs enough => hist Sealed.checkpoint Found.sampleAddress m.target.required qs enough⟩

abbrev Read := Bytes → Option Interface

def Preserves (read : Read) (m : Image) : Prop :=
  ∃ d, read m.source = some d ∧ d.Protocol ∧
    m.target.code.length ≤ 24576 ∧ m.target.required < 2^64 ∧ m.reserve.gas < 2^64 ∧
    ∀ c, Keyed.Tariff c →
       m.target.Creates c ∧ Models c m d ∧ Complete c m d ∧ Replay m d c ∧ Boot c m d

theorem assemble {f : Read} {m : Image} {d : Interface}
    (read : f m.source = some d) (protocol : d.Protocol) (safe : priceSafe m = true)
    (step : ∀ c, Keyed.Tariff c → Models c m d) : Preserves f m := by
  rw [priceSafe,Bool.and_eq_true] at safe
  obtain ⟨deploy,bounds⟩ := safe
  have check := deploy
  simp only [admissibleImage,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨hi,cap⟩ := of_decide_eq_true bounds
  refine ⟨d,read,protocol,check.1.2.2,hi,cap,?_⟩
  intro c k
  have code := installs k.toSchedule deploy
  have valid := step c k
  have play := deploys protocol valid
  exact ⟨code,valid,complete protocol valid,play,created code play⟩

/-- A one-cell circuit depends on its reference number and contents, not
    the name of its physical slot. This is not true of an arbitrary raw
    EVM program; it is proved for source compilation here. -/
theorem sameCircuit (k k' : Loc) (n : Nat) (s : Symbols) {p p' : Registers}
    (eq : p k = p' k') (b : Body) :
    Symbolic.compile [k] n s p b = Symbolic.compile [k'] n s p' b := by
  induction b generalizing s p p' with
  | give es =>
    simp only [Symbolic.compile,onExit,List.map_cons,List.map_nil,eq]
  | check e t ih => simp only [Symbolic.compile,ih s eq]
  | branch e x y a b => simp only [Symbolic.compile,a s eq,b s eq]
  | write i e t ih =>
    rw [Symbolic.compile,Symbolic.compile]
    apply congrArg
    funext x
    unfold Source.locate
    by_cases low : i < n
    · simpa only [ite_eq_left low] using ih (record s i x) eq
    rw [ite_eq_right low,ite_eq_right low]
    cases i - n with
    | zero =>
       have updated : put p k x k = put p' k' x k' := by simp [put]
       simp only [List.getElem?_cons_zero,ih (record s i x) updated]
    | succ j =>
       simp only [List.getElem?_cons_succ,List.getElem?_nil,ih (record s i x) eq]

theorem sameMethod (k k' : Loc) (d : WordVM.Reader.Decl) :
    Symbolic.method [k] d = Symbolic.method [k'] d := by
  have seeds : Symbolic.seed [k] d.inputs = Symbolic.seed [k'] d.inputs := by
    funext i
    unfold Symbolic.seed
    split
    · rfl
    cases i - d.inputs <;> simp [LedgerVM.initial]
  rw [Symbolic.method,Symbolic.method,seeds]
  apply sameCircuit
  simp [LedgerVM.initial]

theorem sameProgram (k k' : Loc) (ds : List Entry) :
    program [k] ds = program [k'] ds := by
   have same (paid : Bool) : table [k] paid ds = table [k'] paid ds := by
     induction ds with
     | nil => rfl
     | cons d ds ih => simp only [table,route,sameMethod k k',ih]
   simp only [program,same]

abbrev Addressing := Input → Word

def port (atKey : Addressing) (d : Entry) : Port :=
  ⟨d.tag,fun xs => xs.length = d.decl.inputs ∧ accepts (values xs) 0 d.types = true,
    fun ro input => Source.method (Keyed.layout (atKey input)) d.decl ro input⟩

def model (atKey : Addressing) (ds : List Entry) : Interface :=
   let foot := fun e : Env => Keyed.layout (atKey (Tape.args e.input))
   ⟨foot,ds.map (port atKey),fun e => mean (foot e) ds e⟩

theorem interface (atKey : Addressing) {ds} (ok : eligible (Keyed.layout 0) ds = true) :
    (model atKey ds).Protocol := by
   simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨_,somePort⟩,distinct⟩,typed⟩ := ok
   refine ⟨fun e => Keyed.good _,?_,?_,fun e => footprint _ ds e,?_⟩
   · simpa [model] using somePort
   · simpa only [keys,model,List.map_map,Function.comp_def,port] using distinct
   intro p mem
   obtain ⟨d,inside,rfl⟩ := List.mem_map.mp mem
   have ar : d.decl.inputs ≤ bottom :=
      (of_decide_eq_true (List.all_eq_true.mp typed d inside)).2
   refine ⟨portInhabited [] _,?_⟩
   intro xs hx
   have len : xs.length = d.decl.inputs := hx.1
   refine ⟨?_,?_⟩
   · rw [emitSize,len]
     unfold bottom at ar
     omega
   intro e s
   change mean (Keyed.layout (atKey (Tape.args (wire d.tag xs)))) ds
     (portCall (port atKey d) xs e) s = _
   rw [wordsRead]
   exact receives (Keyed.layout (atKey (values xs))) ds distinct inside xs hx e s

def Denotes (atKey : Addressing) (path : Stack) : Prop :=
  path.all Keyed.portable = true ∧ ∀ (l : Layout) (e : Env) w,
    Keccak.hash (flatten (path.map (Signal.eval (atEntry l w e)))) = atKey (Tape.args e.input)

theorem dynamic {atKey : Addressing} {ds}
    (ok : eligible (Keyed.layout 0) ds = true) (w : Journal) (e : Env)
    (bounded : e.input.length < 2^256) :
    let d := model atKey ds
    (program (Keyed.layout 0) ds).eval (atEntry (d.foot e) w e) =
      encode (d.foot e) (d.meaning e (field w e.address)) := by
   let x := atKey (Tape.args e.input)
   have fit : eligible (Keyed.layout x) ds = true := by
     simpa only [eligible,Keyed.good x,Keyed.good 0,decide_true] using ok
   unfold Keyed.layout
   rw [sameProgram (false,0) (false,x)]
   exact programLaw fit e w bounded

theorem runs {atKey : Addressing} {path : Stack} {ds m n z c}
    (t : Keyed.Tariff c) (ok : eligible (Keyed.layout 0) ds = true)
    (rep : Denotes atKey path)
    (checked : Keyed.analyze path n (Image.target m).code = some z)
    (room : z.bound.Fits m.reserve)
    (same : ∀ a, (program (Keyed.layout 0) ds).eval a = z.tree.eval a) :
    Models c m (model atKey ds) := by
  intro w e fuel gas has args
  obtain ⟨len,n0,g0⟩ := args
  obtain ⟨r,h,view,saved,cost⟩ := Keyed.machine t checked w e (atKey (Tape.args e.input))
    rep.1 (rep.2 _ _ _) fuel gas (Nat.le_trans room.2 n0) (Nat.le_trans room.1 g0)
  refine ⟨settled w r,?_,settles has ⟨?_,saved,cost.grow room⟩⟩
  · rw [invoke,has.1,SolarTV.EVM.State.execute,h]
    rfl
  rw [←dynamic ok w e len,same]
  exact view

def keyAt (base : Word) (a : Input) := Keccak.hash (wordBytes (a 0) ++ wordBytes base)
def mapPreimage (base : Word) : Stack := [readIndex 0, .literal base]

theorem mapKey (base : Word) : Denotes (keyAt base) (mapPreimage base) := by
  refine ⟨rfl,?_⟩
  intro l e w
  simp only [mapPreimage,List.map_cons,List.map_nil,readIndexValue l w e 0 (by decide),
    keyAt,Signal.eval,flatten,List.flatMap_cons,List.flatMap_nil,List.append_nil]
end Variable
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
namespace Variable
open WordVM Timeline
open Persistent (ready invoke atHome)
open LedgerVM.Source (Proceed use reply)

open WordVM.Reader

/-! Parse braced and unbraced control flow without manufacturing an
else clause. A nested if consumes its own else before control returns
to the outer parser. Block locals never escape either arm. -/

mutual
def sequence (c : WordVM.Reader.Context) : Nat → Tokens → Option (Stmt × Tokens)
 | 0,_ | _,[] => none
 | _+1,[125]::tail => some (.skip,tail)
 | n+1,tokens => do
   let (first,scope,tail) ← item c n tokens
   let (more,rest) ← sequence {c with scope} n tail
   return (.seq first more,rest)

def item (c : WordVM.Reader.Context) : Nat → Tokens → Option (Stmt × WordVM.Reader.Scope × Tokens)
 | 0,_ | _,[] => none
 | n+1,x::xs => do
    if x == [123] then
      let (b,t) ← sequence c n xs
      return (b,c.scope,t)
    if x == word "unchecked" then
      guard c.checked
      let (b,t) ← sequence {c with checked := false} n (← eat [123] xs)
      return (b,c.scope,t)
    if x == word "if" then
      let (e,t) ← WordVM.Reader.test c xs
      let (yes,ts) ← arm c n t
      if let some els := eat (word "else") ts then
        let (no,more) ← arm c n els
        return (.cond e yes no,c.scope,more)
      return (.cond e yes .skip,c.scope,ts)
    if x == word "for" then
      let (i,scope,limit,t) ← counter c.scope xs
      let (b,tail) ← arm {c with scope} n t
      return (← protectedLoop i limit b,c.scope,tail)
    command c (n+1) x xs

def arm (c : WordVM.Reader.Context) : Nat → Tokens → Option (Stmt × Tokens)
 | 0,_ | _,[] => none
 | n+1,x::xs => do
    guard ((typename x).isNone && x != word "unchecked")
    let (b,_,tail) ← item c n (x::xs)
    return (b,tail)
end

def statements (c : WordVM.Reader.Context) (ts : Tokens) :=
   sequence c (4*ts.length+4) ts

def simple (s : String) : Option Stmt := do
   let ts ← lex (WordVM.Reader.raw (word s))
   let (b,[]) ← statements ⟨[],true,[]⟩ ts | none
   return b

theorem scopes :
    (simple "if (true) uint hidden; }").isNone = true ∧
    (simple "if (true) {uint inner;} inner = 1; }").isNone = true ∧
    (simple "if (true) if (false) assert(false); else assert(true); }").isSome = true ∧
    (simple "if (true) assert(false); else assert(true); }").isSome = true := by
  decide +kernel
end Variable
end Language
end LedgerVM

end
