import VerifiedCompiler.Layout.Fields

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
open LedgerVM.Source (reply use Proceed assign)

namespace World
variable (d : World)

/-! Denote each storage name by a typed value, looking it up
afresh after each effect. A local has no persistent projection. -/

def store (i : Nat) (x : Word) (k : Proceed) : Proceed := fun v w =>
   match d.entry i with
   | none => k (record v i x) w
   | some f =>
      if d.readonly then .violation
      else k v (put w f.key (f.part.write x (w f.key)))

def denote : Width.Block → Proceed → Proceed
   | .skip,k => k
   | .put i x,k => fun v w =>
      use (x.run (d.visible v w)) (fun x => d.store i x k v w)
   | .check x,k => fun v w =>
      use (x.run (d.visible v w))
         (fun y => if y=0 then .failure (report 1) else k v w)
   | .give es,_ => fun v w => reply w (Width.columns (d.visible v w) es)
   | .seq s t,k => denote s (denote t k)
   | .branch c t e,k => fun v w =>
      use (c.run (d.visible v w))
        (fun y => if y=0 then denote e k v w else denote t k v w)

def statement : Width.Block → Width.Block
   | .skip => .skip
   | .put i x =>
      match d.entry i with
      | none => .put i (d.code x)
      | some f =>
         let n := d.index f.key
         .put n (f.part.merge n (d.code x))
   | .check x => .check (d.code x)
   | .give es => .give (es.map d.code)
   | .seq s t => .seq (statement s) (statement t)
   | .branch c t e => .branch (d.code c) (statement t) (statement e)

def Aligned (source compiled : Proceed) :=
   ∀ v p u, d.Represents v p u → compiled u p = source v p

theorem writes {k j : Proceed} (same : d.Aligned k j) (i : Nat) (e : Expr) :
    d.Aligned (d.denote (.put i e) k) ((d.statement (.put i e)).run d.env j) := by
   intro v p u ok
   rw [statement,denote]
   cases h : d.entry i with
   | none =>
     have localOnly := d.absentAt h
     simp only [Width.Block.run,d.expression ok]
     cases value : e.run (d.visible v p) with
     | error code => rfl
     | ok x =>
        rw [use,use,assign,store,h]
        change (match LedgerVM.Source.locate d.env.fields d.arity i with
           | none => j (record u i x) p
           | some key => if d.readonly then .violation else j (record u i x) (put p key x)) = _
        rw [localOnly]; exact same _ _ _ (d.recordLocal ok h x)
   | some f =>
     have mem := d.fieldMember h
     have key := d.accessSlot mem
     simp only [Width.Block.run,lowerWrite,d.expression ok,ok.stored f.key mem]
     cases value : e.run (d.visible v p) with
     | error code => rfl
     | ok x =>
        let r := f.part.write x (p f.key)
        change assign d.env (d.index f.key) r j u p = d.store i x k v p
        rw [store,h,assign]
        have loc : LedgerVM.Source.locate d.env.fields d.env.arity (d.index f.key) =
           some f.key := key
        rw [loc]
        change (if d.readonly then Behavior.violation else
            j (record u (d.index f.key) r) (put p f.key r)) = _
        rw [same _ _ _ (d.recordSlot ok mem r)]
theorem follows (program : Width.Block) {k j : Proceed} (same : d.Aligned k j) :
   d.Aligned (d.denote program k) ((d.statement program).run d.env j) := by
   induction program generalizing k j with
   | skip => exact same
   | put i e => exact d.writes same i e
   | seq s t a b => exact a (b same)
   | give es =>
      intro v p u ok
      simp only [denote,statement,Width.Block.run,d.resultList ok]
   | check e =>
      intro v p u ok
      simp only [denote,statement,Width.Block.run,d.expression ok,same v p u ok]
   | branch c t e yes no =>
      intro v p u ok
      simp only [denote,statement,Width.Block.run,d.expression ok,
        yes same v p u ok,no same v p u ok]

end World

variable (fs : Fields)

def act (f : Width.Method) (ro : Bool) (a : Input) (w : Store Word) : Behavior :=
    let d : World := ⟨fs,f.args.length,ro⟩
    d.denote f.body (fun v p =>
      reply p (Width.columns (d.visible v p) (f.returns.map Expr.ref))) (d.locals a) w

def compile (f : Width.Method) : Width.Method :=
    let d : World := ⟨fs,f.args.length,false⟩
    { f with
      returns := []
      body := .seq (d.statement f.body) (.give ((f.returns.map Expr.ref).map d.code)) }

theorem independent (n : Nat) (ro : Bool) :
    World.code ⟨fs,n,false⟩ = World.code ⟨fs,n,ro⟩ := by
   funext x
   induction x <;> simp only [World.code, *]
   rfl

theorem staticFrame (n : Nat) (ro : Bool) (x : Width.Block) :
    World.statement ⟨fs,n,false⟩ x = World.statement ⟨fs,n,ro⟩ x := by
   induction x <;> simp only [World.statement,independent fs n ro, *]
   rfl

theorem agreement (f : Width.Method) (ro : Bool) (ys : Input) (w : Store Word) :
    (compile fs f).action (table fs) ro ys w = act fs f ro ys w := by
   let d : World := ⟨fs,f.args.length,ro⟩
   let finish : Proceed := fun v p =>
      reply p (Width.columns (d.visible v p) (f.returns.map Expr.ref))
   let resume : Proceed := fun u p =>
      reply p (Width.columns u ((f.returns.map Expr.ref).map d.code))
   have endLaw : d.Aligned finish resume := by
      intro v p u ok
      unfold resume finish
      rw [d.resultList ok]
   simp only [Width.Method.action,compile,Width.Block.run,staticFrame fs f.args.length ro,
     independent fs f.args.length ro]
   exact d.follows f.body endLaw _ _ _ (d.start ys w)
def call (f : Width.Method) (e : Env) (p : Store Word) : Behavior :=
   if (e.value = 0 ∨ f.payable = true) ∧ 4+32*f.args.length ≤ e.input.length then
      let ys := Tape.args e.input
      if accepts ys 0 f.args then act fs f e.isStatic ys p else .failure []
   else .failure []

theorem called (f : Width.Method) (e : Env) (p : Store Word) :
   Width.Method.call (table fs) (compile fs f) e p = call fs f e p := by
   simp only [call,←agreement]
   rfl

def selectCall (e : Env) (s : Store Word) : List Width.Method → Behavior
    | [] => .failure []
    | f::xs => if e.input.take 4 = f.label.bytes
        then call fs f e s else selectCall e s xs

def port (m : Width.Method) : Port :=
   ⟨m.label,fun xs => xs.length = m.args.length ∧ accepts (values xs) 0 m.args = true,
       act fs m⟩

theorem ports (m : Width.Method) : (compile fs m).port (table fs) = port fs m := by
   have step : (compile fs m).action (table fs) = act fs m := by
      funext ro a w;exact agreement fs m ro a w
   rw [Width.Method.port,step];rfl

theorem calls (e : Env) (w : Store Word) (ms : List Width.Method) :
    Width.search (table fs) e w (ms.map (compile fs)) = selectCall fs e w ms := by
    induction ms with
    | nil => rfl
    | cons h t ih =>
       rw [List.map_cons,Width.search,called,selectCall,ih]
       rfl

structure Contract where
    fields : Fields
    methods : List Width.Method

def Contract.logical (c : Contract) : Model :=
   ⟨table c.fields,c.methods.map (port c.fields),fun e s =>
      if e.input.length < 4 then .failure [] else selectCall c.fields e s c.methods⟩

def Contract.physical (c : Contract) : Width.Contract :=
   ⟨table c.fields,c.methods.map (compile c.fields)⟩

theorem sameModel (c : Contract) : c.physical.model = c.logical := by
    simp only [Width.Contract.model,Contract.logical,Contract.physical,
       calls,List.map_map,Function.comp_def,ports]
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

/-! Solidity allocation, first-fit from the low byte of the
current word. Two disjoint cursors; only persistent slots inherit
the contract's custom base. Do not wrap past the end of storage. -/

structure Place where
    n : Nat
    used : Nat
    deriving Repr

abbrev Cursors := Bool → Place

structure Decl where
    name : WordVM.Reader.Text
    ty : ScalarType
    temporary : Bool
    publicGetter : Bool
    deriving Repr

def startAt (base : Nat) : Cursors :=
    fun transient => if transient then ⟨0,0⟩ else ⟨base,0⟩

def countBytes (t : ScalarType) := (unitSize t).val+1
theorem countOK (t : ScalarType) : 1 ≤ countBytes t ∧ countBytes t ≤ 32 := by
   unfold countBytes;omega

def beginAt (p : Place) (t : ScalarType) : Place :=
    if p.used+countBytes t ≤ 32 then p else ⟨p.n+1,0⟩

theorem room (p : Place) (t : ScalarType) : (beginAt p t).used + countBytes t ≤ 32 := by
    rw [beginAt]
    split
    next ok => exact ok
    exact Nat.zero_add _ ▸ (countOK t).2

def whereAt (p : Place) (t : ScalarType) : Span :=
   ⟨t,⟨(beginAt p t).used, by have := room p t; have := (countOK t).1;omega⟩⟩

def extend (p : Place) (t : ScalarType) : Place :=
    ⟨(beginAt p t).n,(beginAt p t).used+countBytes t⟩

def advance (p : Cursors) (u : Decl) : Cursors := fun k =>
    if k = u.temporary then extend (p k) u.ty else p k

def cell (p : Cursors) (u : Decl) : Field :=
    let at0 := beginAt (p u.temporary) u.ty
    ⟨(u.temporary,Series.w at0.n),whereAt (p u.temporary) u.ty⟩

def available (p : Cursors) (u : Decl) :=
   (beginAt (p u.temporary) u.ty).n < 2^256

instance (p : Cursors) (u : Decl) : Decidable (available p u) := by
    unfold available;infer_instance

def allocate : List Decl → Cursors → Option Fields
    | [],_ => some []
    | x::xs,p => do
      guard (available p x)
      return cell p x :: (← allocate xs (advance p x))

def earlier (f : Field) (p : Cursors) : Prop :=
    let here := p f.key.1
    f.key.2.toNat < here.n ∨ (f.key.2.toNat = here.n ∧ f.part.hi ≤ 8 * here.used)

theorem slotBits (p : Place) (t : ScalarType) :
   (whereAt p t).hi = 8 * (extend p t).used := by
   simp only [whereAt,Span.hi,Span.lo,Span.count,bits,extend,countBytes,Nat.mul_add]

theorem safe (p : Cursors) (u : Decl) : (cell p u).part.Safe := by
   unfold Span.Safe
   simp only [cell,slotBits]
   have := room (p u.temporary) u.ty
   simp only [extend];omega

theorem moved (p : Cursors) (u : Decl) (ok : available p u) :
    earlier (cell p u) (advance p u) := by
   simp only [earlier,cell,advance,ite_true,slotBits,natWord _ ok]
   right
   exact ⟨rfl,(Nat.le_refl _)⟩

theorem preserved {f : Field} {p : Cursors} (h : earlier f p) (u : Decl) :
   earlier f (advance p u) := by
    simp only [earlier,advance] at h ⊢
    split
    · simp only [extend,beginAt]
      split
      · omega
      try dsimp only
      omega
    exact h

theorem fresh {f : Field} {p : Cursors} (h : earlier f p) {u : Decl} (ok : available p u) :
    disjoint f (cell p u) := by
   unfold disjoint
   by_cases eq : f.key = (cell p u).key
   · right
     left
     simp only [earlier,eq,cell,natWord _ ok] at h
     simp only [cell,whereAt,Span.lo]
     simp only [beginAt] at h ⊢
     split at h
     next fit =>
       rw [ite_eq_left fit];exact h.resolve_left (Nat.lt_irrefl _)|>.2
     dsimp only at h;omega
   exact Or.inl eq

theorem advanceAll {f : Field} {p : Cursors} {ds : List Decl} {fs}
    (h : earlier f p) (ok : allocate ds p = some fs) :
   ∀ x ∈ fs, disjoint f x := by
   induction ds generalizing p fs with
   | nil => cases ok;intro x m;cases m
   | cons d ds ih =>
      by_cases room : available p d
      · simp only [allocate,guard,room,ite_true,Option.bind_eq_bind,
             Option.bind_some,Option.bind_eq_some_iff,Option.pure_def] at ok
        obtain ⟨ys,rest,eq⟩ := ok
        cases eq
        intro x m
        rcases List.mem_cons.mp m with rfl|mem
        · exact fresh h room
        exact ih (preserved h d) rest x mem
      simp only [allocate, guard, ite_eq_right room] at ok; cases ok

theorem allocation {p : Cursors} {ds : List Decl} {fs : Fields}
    (ok : allocate ds p = some fs) :
    fs.length = ds.length ∧ Clean fs ∧
    fs.map (fun f => (f.key.1,f.part.ty)) = ds.map (fun d => (d.temporary,d.ty)) := by
    induction ds generalizing fs p with
    | nil =>
       cases ok;exact ⟨rfl,⟨(by intro f h; cases h),List.Pairwise.nil⟩,rfl⟩
    | cons d ds ih =>
       by_cases room : available p d
       · simp only [allocate,guard,room,ite_true,Option.bind_eq_bind,
              Option.bind_some,Option.bind_eq_some_iff,Option.pure_def] at ok
         obtain ⟨ys,rest,eq⟩ := ok
         cases eq
         obtain ⟨len,⟨bound,apart⟩,shapes⟩ := ih rest
         refine ⟨by simp only [List.length_cons,len],⟨?_,?_⟩,?_⟩
         · intro f member
           rcases List.mem_cons.mp member with rfl|inside
           · exact safe _ _
           exact bound f inside
         · exact List.pairwise_cons.mpr ⟨advanceAll (moved p d room) rest,apart⟩
         rw [List.map_cons,List.map_cons,shapes]
         rfl
       simp only [allocate, guard, ite_eq_right room] at ok; cases ok

theorem limitSlot {p : Cursors} (u : Decl) (ds : List Decl)
    (h : 2^256 ≤ (p u.temporary).n) : allocate (u::ds) p = none := by
   have bad : ¬ available p u := by
      simp only [available,beginAt]
      split <;> first | omega | (dsimp only;omega)
   simp [allocate,guard,bad]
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

open WordVM.Reader (Text Tokens word identifier lex eat version)

/-! Literal packed storage declarations and typed method bodies.
No storage offset, ABI selector or variable type comes from the target. -/

def nextField : Tokens → Option (Decl × Tokens)
  | label::tail => do
     let ty ← scalar label
     let more := if ty == .addr then ((eat (word "payable") tail).getD tail) else tail
     let (tr,post) := match eat (word "transient") more with
         | some ts => (true,ts)
         | none => (false,more)
     let vis::xs := post | none
     let exposed := vis == word "public"
     let after := if exposed || vis == word "internal" || vis == word "private"
        then xs else post
     let (late,tokens) := match eat (word "transient") after with
        | some ts => (true,ts)
        | none => (false,after)
     guard (!(tr && late))
     let name::[59]::rest := tokens | none
     guard (identifier name && (scalar name).isNone)
     return (⟨name,ty,tr || late,exposed⟩,rest)
  | _ => none

def fields : Nat → Tokens → Option (List Decl × Tokens)
   | 0,_ => none
   | budget+1,ts => do
      let head::_ := ts | none
      if head == word "function" || head == [125] then return ([],ts)
      let (d,s) ← nextField ts
      let (ds,next) ← fields budget s
      return (d::ds,next)

def getter (i : Nat) (d : Decl) : Width.Method :=
    ⟨d.name,[],false,[],.give [.ref i]⟩

def getterList (i : Nat) : List Decl → List Width.Method
   | [] => []
   | d::ds =>
      let rest := getterList (i+1) ds
      if d.publicGetter then getter i d::rest else rest

def function (context : List Decl) (ts : Tokens) : Option (Width.Method × Tokens) := do
    let (name,args,paid,after) ← headSignature ts
    let vars ← Width.start [] (args ++ context.map (fun f => Param.mk f.name f.ty))
    let (rets,tokens) ← if let some s := eat (word "returns") after then params s else some ([],after)
    let inner ← Width.start vars rets
    let (stmt,rest) ← Width.block false (rets.map Param.ty) (tokens.length+1) inner (← eat [123] tokens)
    return (⟨name,args.map Param.ty,paid,(List.range rets.length).map (vars.length + ·),stmt⟩,rest)

def functions (ctx : List Decl) : Nat → Tokens → Option (List Width.Method)
   | _,[[125]] => some []
   | 0,_ => none
   | budget+1,ts => do
      let (f,rest) ← function ctx ts
      return f::(← functions ctx budget rest)

structure Unit where
    base : Nat
    declarations : List Decl
    methods : List Width.Method

def parse (s : Bytes) : Option Unit := do
    let keyword::name::body ← version (← lex s) | none
    guard (keyword == word "contract" && identifier name)
    let (base,openBrace) ← LedgerVM.Reader.base body
    guard (base < 2^256)
    let ts ← eat [123] openBrace
    let (ds,rest) ← fields (ts.length+1) ts
    guard (decide (ds.map Decl.name).Nodup)
    let ms := getterList 0 ds ++ (← functions ds (rest.length+1) rest)
    guard (!ms.isEmpty)
    return ⟨base,ds,ms⟩

def Unit.prepare (u : Unit) : Option Contract := do
   return ⟨← allocate u.declarations (startAt u.base),u.methods⟩

def read (s : Bytes) : Option Contract := (parse s).bind Unit.prepare

theorem checkedLayout {s c} (ok : read s = some c) :
    Clean c.fields ∧ (table c.fields).Nodup ∧
    ∃ unit, parse s = some unit ∧ c.fields.length = unit.declarations.length ∧
      c.fields.map (fun f => (f.key.1,f.part.ty)) =
      unit.declarations.map (fun d => (d.temporary,d.ty)) := by
   obtain ⟨u,parsed,prep⟩ := Option.bind_eq_some_iff.mp ok
   simp only [Unit.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at prep
   obtain ⟨fs,placed,same⟩ := prep
   cases same
   obtain ⟨count,good,types⟩ := allocation placed
   exact ⟨good,tableDistinct fs,u,parsed,count,types⟩
inductive Item where
    | packed (c : Contract)
    | plain (c : Width.Program)

def Item.meaning : Item → Model
   | .packed c => c.logical
   | .plain c => c.model

def Item.toWidth : Item → Width.Program
   | .packed c => .typed c.physical
   | .plain c => c

theorem Item.equivalent (p : Item) : p.toWidth.model = p.meaning := by
    cases p with
    | packed c => exact sameModel c
    | plain => rfl

def ingest (s : Bytes) : Option Item := (Item.packed <$> read s) <|> (Item.plain <$> Width.file s)

def source : Front Item := ⟨ingest,Item.meaning⟩

def specialize (c : Circuit (Width.source Width.file)) : Circuit source where
   tree p := c.tree p.toWidth
   admissible p := c.admissible p.toWidth
   proof p ok := by
      have h := c.proof p.toWidth ok
      change p.toWidth.model.Protocol ∧ _ at h
      simp only [Width.source,Item.equivalent] at h
      exact h

def small := specialize Width.arithmetic
def optimize (k : Path.Selection) := specialize (Path.target k)

theorem wellFormed (p : Circuit (Width.source Width.file)) : Guarantee (specialize p) :=
    every _

theorem acceptsWidth {src : Bytes} {c : Width.Program} (h : Width.file src = some c) :
    ∃ t, ingest src = some t := by
    cases e : read src with
    | none => exact ⟨.plain c,by simp [ingest,e,h]⟩
    | some p => exact ⟨.packed p,by simp [ingest,e]⟩
def sampleSlots (txt : String) : Option (List (Bool × Nat × Nat × Nat)) := do
   let c ← read (WordVM.Reader.raw (word txt))
   return c.fields.map (fun f => (f.key.1,f.key.2.toNat,f.part.lo,f.part.count))

theorem exampleOrder :
   sampleSlots "contract House layout at 6 {uint8 public a; bool transient b; int248 c; address public t; bytes12 e; bytes1 transient f; bool g;}" =
    some [(false,6,0,8),(true,0,0,8),(false,6,8,248),(false,7,0,160),
          (false,7,160,96),(true,0,8,8),(false,8,0,8)] ∧
   sampleSlots "contract R {uint8 public x; bytes32 y; uint8 public z;}" =
    some [(false,0,0,8),(false,1,0,256),(false,2,0,8)] ∧
   sampleSlots "contract R {uint8 public x; bool x;}" = none ∧
   sampleSlots "contract R layout at 115792089237316195423570985008687907853269984665640564039457584007913129639935 {uint256 public x; uint8 public y;}" = none := by
    decide +kernel
end Packing
end Language
end LedgerVM

end
