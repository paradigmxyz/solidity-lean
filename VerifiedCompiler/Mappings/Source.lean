import VerifiedCompiler.Mappings.Trail

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Cascades
open WordVM Timeline
open Persistent (ready invoke atHome)
open LedgerVM.Source (Proceed use reply)

open WordVM.Reader
open Variable (label statements)

/-! Keys bind positionally. A method may call the same location
    more than once. Each address is derived from the actual mapping
    nesting, custom layout and ABI words, not a slot hint from the
    compiler or a list of test keys. -/
structure Field where
   base : Word
   name : Text
   keys : List ScalarType
   exposed : Bool

def Field.slot (p : Field) := Atlas.atCell p.base p.keys.length

def layers : Nat → Tokens → Option (List ScalarType × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let k::rest ← eat [40] (← eat (word "mapping") ts) | none
    let key ← scalar k
    let val::more ← label [61,62] rest | none
    if typename val == some .uint then
       return ([key],← label [41] more)
    let (middle,post) ← layers n (val::more)
    return (key::middle,← label [41] post)

def fieldAt (n : Nat) (ts : Tokens) : Option (Field × Tokens) := do
   guard (n < 2^256)
   let (keys,endOfType) ← layers ts.length ts
   let vis::tail := endOfType | none
   let pub := vis == word "public"
   let named := if pub || vis == word "private" || vis == word "internal" then tail else vis::tail
   let name::[59]::after := named | none
   guard (identifier name)
   return (⟨Series.w n,name,keys,pub⟩,after)

def stable (rank : Nat) : Stmt → Bool
  | .store i _ => decide (rank ≤ i)
  | .seq a b | .cond _ a b => stable rank a && stable rank b
  | _ => true

def suffix : List Param → Tokens → Option Tokens
  | [],ts => some ts
  | p::ps,[91]::x::[93]::ts => do
      guard (x == p.name)
      suffix ps ts
  | _,_ => none

def project (root : Text) (ks : List Param) : Nat → Tokens → Option Tokens
  | _,[] => some []
  | 0,_ => none
  | n+1,t::ts => do
      if t == word "delete" then
        let expr ← eat root ts
        let [59]::rest ← suffix ks expr | none
        return root :: [61] :: [48] :: [59] :: (← project root ks n rest)
      if t == root then
        return root :: (← project root ks n (← suffix ks ts))
      guard (ks.all (fun p => p.ty == .uint 31 || t != p.name))
      return t :: (← project root ks n ts)

def method (p : Field) (ts : Tokens) : Option (Entry × Tokens) := do
   let (name,args,paid,post) ← headSignature ts
   let ks := args.take p.keys.length
   let fields : StateFields := [⟨p.name,(false,0),false⟩]
   guard (ks.map Param.ty == p.keys && ks.all (identifier ·.name) &&
     distinct fields args && name != p.name)
   let params := (ks.map (fun q => {q with ty := .uint 31})) ++ args.drop p.keys.length
   let inputs ← LedgerVM.Reader.register (← bindArgs [] params) fields
   let (scope,rets,more) ← sigEnd inputs post
   let (items,rest) ← Indexed.endBlock 0 (← eat [123] more)
   let projected ← project p.name ks items.length items
   let (body,[]) ← statements ⟨scope,true,rets⟩ (projected ++ [[125]]) | none
   guard (stable p.keys.length body)
   return (⟨⟨name,args.length,rets,body⟩,args.map Param.ty,paid⟩,rest)

def functions (p : Field) : Nat → Tokens → Option (List Entry)
   | _,[[125]] => some []
   | 0,_ => none
   | fuel+1,ts => do
      let (f,next) ← method p ts
      return f :: (← functions p fuel next)

def getter (p : Field) : Entry :=
   ⟨⟨p.name,p.keys.length,[⟨[],0,.uint⟩],.leave [.var p.keys.length]⟩,p.keys,false⟩

structure Unit where
   field : Field
   entries : List Entry

def declarations (src : Bytes) : Option Unit := do
   let t::name::tail ← version (← lex src) | none
   guard (t == word "contract" && identifier name)
   let (n,more) ← LedgerVM.Reader.base tail
   let (p,post) ← fieldAt n (← eat [123] more)
   let user ← functions p (post.length+1) (explicitZero post)
   let ds := if p.exposed then getter p :: user else user
   return ⟨p,ds⟩

def parse (src : Bytes) : Option Unit := do
   let p ← declarations src
   guard (eligible (Keyed.layout 0) p.entries && decide (0 < p.field.keys.length ∧ Atlas.home+p.field.keys.length ≤ top))
   return p

def Unit.asModel (p : Unit) := Variable.model p.field.slot p.entries
def read (src : Bytes) := (parse src).map Unit.asModel

theorem accepted {src p} (ok : parse src = some p) :
   eligible (Keyed.layout 0) p.entries = true ∧ 0 < p.field.keys.length ∧ Atlas.home+p.field.keys.length ≤ top := by
   simp only [parse,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def] at ok
   obtain ⟨q,_,_,g,eq⟩ := ok
   cases eq
   split at g
   next h => simpa only [Bool.and_eq_true,decide_eq_true_eq] using h
   contradiction

private def parses (s : String) := (parse (WordVM.Reader.raw (word s))).isSome

theorem syntaxCases :
    parses "contract C { mapping(uint => mapping(address => uint)) public book; }" = true ∧
    parses "contract C { mapping(uint => mapping(address => uint)) book; function f(uint i,address a) external { book[i][a] += i; } }" = true ∧
    parses "contract C { mapping(address => mapping(uint=>mapping(uint=>uint))) book; function f(address a,uint i,uint j) external { delete book[a][i][j]; } }" = true ∧
    parses "contract C { mapping(uint => mapping(uint => uint)) book; function f(uint a, uint b) external {book[b][a]=1;} }" = false ∧
    parses "contract C { mapping(uint => mapping(uint => uint)) book; function f(uint a, uint b) external {b++;book[a][b]=1;} }" = false := by
   decide +kernel
end Cascades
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
namespace Cascades
open WordVM Timeline
open Persistent (ready invoke atHome)
open LedgerVM.Source (Proceed use reply)

/-! Code generation starts from the literal declaration, not a
compiler-supplied selector list, slot, layout or preimage. -/
def Unit.tree (p : Unit) := program (Keyed.layout 0) p.entries
def Unit.body (p : Unit) := MultiEmit.build p.field.base (p.field.keys.length-1) p.tree
def Unit.output (p : Unit) (src : Bytes) := Language.assemble src p.body.piece

def eligibleProduct (p : Unit) (src : Bytes) :=
   p.body.fits && priceSafe (p.output src)

set_option maxHeartbeats 160000 in
theorem original {src : Bytes} {p : Unit} (parseOK : parse src = some p)
    (valid : eligibleProduct p src = true) : Variable.Preserves read (p.output src) := by
  obtain ⟨fit,safe⟩ := (Bool.and_eq_true _ _).mp valid
  obtain ⟨good,key,fitKey⟩ := accepted parseOK
  have range : p.field.keys.length-1 < bottom := by
    unfold Atlas.home bottom top at fitKey
    unfold bottom
    omega
  have meaning := Variable.interface p.field.slot good
  have srcOk : read (p.output src).source = some p.asModel := by
    change read src = _
    rw [read,parseOK];rfl
  refine Variable.assemble srcOk meaning safe ?_
  have length : p.body.piece.bytes.length ≤ 24576 := by
    simp only [priceSafe,admissibleImage,Bool.and_eq_true,decide_eq_true_eq] at safe
    exact safe.1.1.2.2
  intro c prog w e n g live args
  obtain ⟨size,work,gas⟩ := args
  obtain ⟨r,hit,t,frame,cost⟩ := MultiEmit.execution (t:=p.tree)
      prog p.field.base (p.field.keys.length-1) range fit length w e n g work gas
  rw [Nat.sub_add_cancel key] at t frame
  refine ⟨settled w r,?_,settles live ⟨?_,frame,cost⟩⟩
  · rw [Persistent.invoke,live.1,SolarTV.EVM.State.execute]
    simp only [Unit.output,Unit.body,Language.assemble,hit]
    rfl
  rw [Unit.asModel,←Variable.dynamic good w e size]
  exact t

/-- The parser and physical limits define the domain without invoking
any translation validator or compiler proposal. -/
def Domain (src : Bytes) := ∃ p, parse src = some p ∧ eligibleProduct p src = true

def baseline (src : Bytes) : Option Image := do
   let p ← parse src
   guard (eligibleProduct p src)
   return p.output src

theorem total {src} (admitted : Domain src) : ∃ b, baseline src = some b := by
   obtain ⟨p,h,ok⟩ := admitted
   simp [baseline,guard,h,ok]

theorem issued {s m} (built : baseline s = some m) :
    Domain s ∧ m.source = s ∧ Variable.Preserves read m := by
  simp only [baseline,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at built
  obtain ⟨p,parsed,_,h,eq⟩ := built
  cases eq
  simp only [guard] at h
  split at h
  next ok => exact ⟨⟨p,parsed,ok⟩,rfl,original parsed ok⟩
  contradiction

structure Task where
   base : Word
   rank : Nat
   hints : List Shape
   semantics : Tree

def sourceTree (src : Bytes) : Option Task := do
   let p ← parse src
   return ⟨p.field.base,p.field.keys.length,
     p.field.keys.zipIdx.map (fun v => ⟨v.1,readIndex v.2⟩), p.tree⟩

def runCode (m : Image) (q : Task) (n : Nat) : Option Tree := do
   let z ← Atlas.analyze (Atlas.directory q.base q.rank) q.hints n m.target.code
   guard (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps)
   return z.tree

def linedUp (q : Task) (t : Tree) (j : Nat) :=
   Reaching.matchesAt q.hints q.semantics t || agrees j q.semantics t

def judge (m : Image) (n j : Nat) : Bool := Id.run do
  if !priceSafe m then return false
  let some q := sourceTree m.source | return false
  let some y := runCode m q n | return false
  return linedUp q y j

theorem composed {m q y n j}
    (safe : priceSafe m = true) (file : sourceTree m.source = some q)
    (hit : runCode m q n = some y) (eq : linedUp q y j = true) : judge m n j = true := by
   simp [judge,safe,file,hit,eq]

set_option maxHeartbeats 130000 in
theorem aligned {q : Task} {z : Tree} {j : Nat}
    (ok : linedUp q z j = true) (l w) (e : Env) (enough : e.input.length < 2^256) :
    q.semantics.eval (atEntry l w e) = z.eval (atEntry l w e) := by
  rw [linedUp,Bool.or_eq_true] at ok
  exact ok.elim (fun a => Reaching.compareAt a l w e enough) (fun a => compared a (atEntry l w e))

set_option maxHeartbeats 140000 in
theorem validated {m n j} (ok : judge m n j = true) : Variable.Preserves read m := by
  simp only [judge,Id.run] at ok
  split at ok
  · contradiction
  next safe =>
   split at ok
   next q file =>
    split at ok
    next y hit =>
      change linedUp q y j = true at ok
      have same := aligned ok
      have pass : priceSafe m = true := by simpa using safe
      obtain ⟨p,hp,built⟩ := Option.bind_eq_some_iff.mp file
      simp only [Option.pure_def,Option.some.injEq] at built
      subst q
      simp only [runCode,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hit
      obtain ⟨z,checked,_,paid,eq⟩ := hit
      have room : z.bound.Fits m.reserve := by
        split at paid
        next h => exact h
        cases paid
      cases eq
      have source : read m.source = some p.asModel := by rw [read,hp];rfl
      have valid := accepted hp
      refine Variable.assemble source (Variable.interface p.field.slot valid.1) pass ?_
      intro c t
      refine Atlas.follows t valid.2.2 valid.1 checked room ?_
      exact same
    cases ok
   cases ok

open Harvest.Driver (Proposal)

/-- Search for a validated native artifact. No checksum, name or
    producer success flag can bypass validation of the actual object. -/
def prefer (s : Bytes) (n j : Nat) : List Proposal → Option Image
  | [] => none
  | x::xs =>
    let m := x.claim s
    if judge m n j then some m else prefer s n j xs

theorem chosen {s n j offers m} (h : prefer s n j offers = some m) :
    m.source = s ∧ Variable.Preserves read m ∧ ∃ x ∈ offers, m = x.claim s := by
  induction offers with
  | nil => contradiction
  | cons x xs ih =>
    simp only [prefer] at h
    split at h
    next pass =>
      cases h
      exact ⟨rfl,validated pass,x,by simp,rfl⟩
    obtain ⟨a,b,y,c,d⟩ := ih h
    exact ⟨a,b,y,List.mem_cons_of_mem _ c,d⟩

def compile (s : Bytes) (n j : Nat) (offers : List Proposal) : Option Image := do
   let fall ← baseline s
   return (prefer s n j offers).getD fall

theorem issues {s n j offers m} (out : compile s n j offers = some m) :
    Domain s ∧ m.source = s ∧ Variable.Preserves read m := by
  obtain ⟨b,built,select⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨dom,pin,valid⟩ := issued built
  refine ⟨dom,?_⟩
  change some ((prefer s n j offers).getD b) = _ at select
  cases select
  cases choice : prefer s n j offers with
  | none => exact ⟨pin,valid⟩
  | some y => exact ⟨(chosen choice).1,(chosen choice).2.1⟩

theorem fromBaseline {s n j offers m} (built : baseline s = some m)
    (empty : prefer s n j offers = none) :
    compile s n j offers = some m ∧ Variable.Preserves read m := by
  refine ⟨?_,(issued built).2.2⟩
  rw [compile,built,empty]
  rfl

def Guarantee : Prop :=
  (∀ s n j offers, Domain s ↔
    ∃ m, compile s n j offers = some m ∧ m.source = s ∧ Variable.Preserves read m) ∧
  (∀ s n j offers m, compile s n j offers = some m →
    Domain s ∧ m.source = s ∧ Variable.Preserves read m) ∧
  (∀ s n j offers m, Domain s → prefer s n j offers = some m →
    compile s n j offers = some m ∧ Variable.Preserves read m ∧ ∃ x ∈ offers, m = x.claim s) ∧
  (∀ s n j offers, prefer s n j offers = none → compile s n j offers = baseline s)

theorem every : Guarantee := by
  refine ⟨?_,fun _ _ _ _ _ out => issues out,?_,?_⟩
  · intro s n j offers
    constructor
    · intro eligible
      obtain ⟨b,built⟩ := total eligible
      have go : compile s n j offers = some ((prefer s n j offers).getD b) := by
        rw [compile,built];rfl
      exact ⟨_,go,(issues go).2⟩
    · rintro ⟨_,hit,_⟩
      exact (issues hit).1
  · intro s n j os m dom found
    obtain ⟨b,built⟩ := total dom
    refine ⟨?_,(chosen found).2⟩
    rw [compile,built,found]
    rfl
  intro s n j os empty
  unfold compile
  rw [empty]
  cases baseline s <;> rfl

theorem direct {s n j} {offer : Proposal} (accept : judge (offer.claim s) n j = true)
    (allowed : Domain s) (more : List Proposal) :
    compile s n j (offer::more) = some (offer.claim s) ∧ Variable.Preserves read (offer.claim s) := by
  have h : prefer s n j (offer::more) = some (offer.claim s) := by
    rw [prefer]
    simp only [accept,ite_true]
  have q := every.2.2.1 _ _ _ _ _ allowed h
  exact ⟨q.1,q.2.1⟩

def Generated (m : Image) := Domain m.source ∧ baseline m.source = some m ∧ Variable.Preserves read m
def wasCompiled (m : Image) :=
  match baseline m.source with
  | some out => Sealed.identical out m
  | none => false

theorem cameFrom {m : Image} (ok : wasCompiled m = true) : Generated m := by
  unfold wasCompiled at ok
  split at ok
  next b cut =>
     cases Sealed.exactBytes.mp ok
     obtain ⟨dom,_,law⟩ := issued cut
     exact ⟨dom,cut,law⟩
  contradiction

def Accepted (m : Image) (n j : Nat) :=
  judge m n j = true ∧ Variable.Preserves read m

def Row (src : Bytes) (own : Harvest.Driver.Proposal) (modes : List Harvest.Driver.Proposal)
    (n j : Nat) :=
    Generated (own.claim src) ∧
      ∀ proposal ∈ modes, Accepted (proposal.claim src) n j ∧
        ∀ rest, compile src n j (proposal::rest) = some (proposal.claim src)

theorem together {src own modes n j}
    (localCode : wasCompiled (Harvest.Driver.Proposal.claim own src) = true)
    (fresh : ∀ p ∈ modes, judge (Harvest.Driver.Proposal.claim p src) n j = true) :
    Row src own modes n j := by
   obtain good := cameFrom localCode
   refine ⟨good,?_⟩
   intro b mem
   have hit := fresh b mem
   exact ⟨⟨hit,validated hit⟩,fun rest => (direct hit good.1 rest).1⟩
end Cascades
end Language
end LedgerVM

end
