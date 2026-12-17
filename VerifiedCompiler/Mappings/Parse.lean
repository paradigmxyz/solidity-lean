import VerifiedCompiler.Mappings.History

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
open Persistent (ready invoke atHome)
open LedgerVM.Source (Proceed use reply)

open WordVM.Reader

/-! Solidity word-valued mappings. The entry's first ABI parameter
denotes the key. A different index, key reassignment or an access not
visible in the syntax is a refusal, never an alias assumption. -/

structure Field where
   base : Word
   name : Text
   key : ScalarType
   exposed : Bool

def Field.slot (p : Field) (a : Input) := keyAt p.base a

def label (d : Text) (xs : Tokens) : Option Tokens := do
   if let some more := eat d xs then return more
   let text::tail := xs | none
   guard (identifier text)
   eat d tail

def fieldAt (n : Nat) (ts : Tokens) : Option (Field × Tokens) := do
   guard (n < 2^256)
   let k::rest ← eat [40] (← eat (word "mapping") ts) | none
   let key ← scalar k
   let val::more ← label [61,62] rest | none
   guard (typename val == some .uint)
   let vis::tail ← label [41] more | none
   let pub := vis == word "public"
   let named := if pub || vis == word "private" || vis == word "internal" then tail else vis::tail
   let name::[59]::after := named | none
   guard (identifier name)
   return (⟨Series.w n,name,key,pub⟩,after)

def immutable : Stmt → Bool
   | .store i _ => i != 0
   | .seq x y | .cond _ x y => immutable x && immutable y
   | _ => true

def projectKey (root arg : Text) (wide : Bool) : Tokens → Option Tokens
   | [] => some []
   | t::ts => do
      if t == word "delete" then
        let m::[91]::x::[93]::[59]::rest := ts | none
        guard (m == root && x == arg)
        return root :: [61] :: [48] :: [59] :: (← projectKey root arg wide rest)
      if t == root then
        let [91]::x::[93]::rest := ts | none
        guard (x == arg)
        return root :: (← projectKey root arg wide rest)
      guard (wide || t != arg)
      return t :: (← projectKey root arg wide ts)

def method (p : Field) (ts : Tokens) : Option (Entry × Tokens) := do
   let (name,args,paid,post) ← headSignature ts
   let a::xs := args | none
   let fields : StateFields := [⟨p.name,(false,0),false⟩]
   guard (a.ty == p.key && identifier a.name && distinct fields args && name != p.name)
   -- A narrow key is opaque to the body: its name may occur only in an
   -- indexed expression. Its actual ABI type remains in the dispatcher.
   let keyParam : Param := ⟨a.name,.uint 31⟩
   let inputs ← LedgerVM.Reader.register (← bindArgs [] (keyParam :: xs)) fields
   let (scope,rets,more) ← sigEnd inputs post
   let (items,rest) ← Indexed.endBlock 0 (← eat [123] more)
   let projected ← projectKey p.name a.name (a.ty == .uint 31) items
   let (body,[]) ← statements ⟨scope,true,rets⟩ (projected ++ [[125]]) | none
   guard (immutable body)
   return (⟨⟨name,args.length,rets,body⟩,args.map Param.ty,paid⟩,rest)

def functions (p : Field) : Nat → Tokens → Option (List Entry)
   | _,[[125]] => some []
   | 0,_ => none
   | fuel+1,ts => do
      let (f,next) ← method p ts
      return f :: (← functions p fuel next)

def getter (p : Field) : Entry :=
   ⟨⟨p.name,1,[⟨[],0,.uint⟩],.leave [.var 1]⟩,[p.key],false⟩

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
   guard (eligible (Keyed.layout 0) p.entries)
   return p

def Unit.asModel (p : Unit) := model p.field.slot p.entries
def read (src : Bytes) := (parse src).map Unit.asModel

theorem accepted {src p} (ok : parse src = some p) :
   eligible (Keyed.layout 0) p.entries = true := by
   simp only [parse,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def] at ok
   obtain ⟨q,_,_,g,eq⟩ := ok
   cases eq
   split at g <;> first | assumption | contradiction

private def parses (s : String) := (parse (WordVM.Reader.raw (word s))).isSome

theorem syntaxCases :
    parses "contract C { mapping(uint256 => uint) public a; }" = true ∧
    parses "contract C { mapping(address k => uint qty) public a; function f(address x, uint y) external { a[x] = y; } }" = true ∧
    parses "contract C { mapping(uint=>uint) a; function f(uint x,uint v) external {a[x]+=v;} }" = true ∧
    parses "contract C { mapping(uint=>uint) a; function f(uint x) external {++a[x];} }" = true ∧
    parses "contract C { mapping(uint=>uint) a; function f(uint x) external {delete a[x];} }" = true ∧
    parses "contract C { mapping(uint=>uint) a; function f(uint x,uint y) external {a[y]=x;} }" = false ∧
    parses "contract C { mapping(uint=>uint) a; function f(uint x,uint y) external {x=y; a[x]=3;} }" = false := by
  decide +kernel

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

namespace MapEmit

open Emit
open Language.Variable (mapPreimage)

/-! Keep the two scratch words intact until all expressions have
    been evaluated. Hash that memory every time we need a slot, rather
    than emitting a constant address from one particular invocation. -/

def locate : Piece := ((push 64).join (push 0)).join (inst 0x20 42)
def fetch : Piece := locate.join (inst 0x54 2100)
def prime (base : Word) := output [] 0 (mapPreimage base)

structure Scope (o : Start) (base w : Word) : Prop where
  atSlot : o.layout = Keyed.layout w
  physical : Keyed.Physical o w (mapPreimage base)

variable {base w : Word} {c : Config} {o : Start} {xs : Stack} {s : Registers}
  (k : Keyed.Tariff c) (h : Scope o base w)

theorem Scope.valid (q : Scope o base w) : o.layout.Valid := by
  rw [q.atSlot]; exact Keyed.good _

theorem Scope.home (q : Scope o base w) : (false,w) ∈ o.layout := by
  rw [q.atSlot];simp [Keyed.layout]

theorem Scope.slot (q : Scope o base w) :
    initial o.layout (false,w) = ref 0 := by
  rw [q.atSlot];simp [initial,Keyed.layout]

theorem alignedLocate : Exact locate :=
  ((goodPush _).join (goodPush _)).join (goodInst _ _ (by decide))

theorem alignedFetch : Exact fetch :=
  alignedLocate.join (goodInst _ _ (by decide))

theorem alignedStart (base : Word) : Exact (prime base) := memoryAligned _ _ _

include k h

theorem beginFrame :
    Block c o (initial o.layout) (prime base) [] [] [] (mapPreimage base) := by
  have valid : (mapPreimage base).all (feasible o.layout 0) = true := by
    simp [mapPreimage,Language.readIndex,feasible,Emit.supported,present,Signal.depth,bottom]
  exact Emit.record k.toSchedule h.valid (a:=[]) (mapPreimage base) (by change 0+2 ≤ 2048;decide) valid

theorem atKey (room : xs.length+2 ≤ 1024) :
    Block c o s locate xs (.literal w :: xs) (mapPreimage base) (mapPreimage base) := by
  refine ((lit k.toSchedule 64 (by omega)).join (lit k.toSchedule 0 (by simp;omega))).join ?_
  intro pre post z tail
  exact Keyed.digest k (p:=⟨pre,post,xs,mapPreimage base⟩) room (by change 2 < 2048;decide)
    h.physical.2 tail

theorem stored (room : xs.length+2 ≤ 1024) :
    Block c o s fetch xs (s (false,w)::xs) (mapPreimage base) (mapPreimage base) := by
  refine (atKey k h room).join ?_
  intro pre post z tail
  exact LedgerVM.load k.toSchedule (p:=⟨pre,post,xs,mapPreimage base⟩)
      h.home (by change xs.length < 1024;omega) tail
def leaf (i : Fin 65536) : Piece :=
  if i.val = bottom then fetch else inputPart [] i

omit k h in
theorem alignedLeaf (i : Fin 65536) : Exact (leaf i) := by
   unfold leaf
   split
   · exact alignedFetch
   exact inputAligned _ _

theorem fromRegister (i : Fin 65536) (needed : present (Keyed.layout 0) i = true)
    (room : xs.length+2 < 1024) :
    Block c o (initial o.layout) (leaf i) xs (.arg i::xs) (mapPreimage base) (mapPreimage base) := by
  rw [leaf]
  simp only [present,Keyed.layout,List.length_cons,List.length_nil] at needed
  split
  next atRef =>
    have exactSlot : initial o.layout (false,w) = .arg i := by
      rw [h.slot]
      have e : i = ⟨bottom,by decide⟩ := Fin.ext atRef
      rw [e];rfl
    rw [←exactSlot]
    exact stored k h (Nat.le_of_lt room)
  next away =>
    have a : i.val < bottom ∨ top < i.val := by have := of_decide_eq_true needed;omega
    have same : inputPart [] i = inputPart o.layout i := by
      rcases a with small|big
      · rw [inputPart,ite_eq_left small,inputPart,ite_eq_left small]
      have upper : ¬i.val < top := by omega
      have lower : ¬i.val < bottom := by unfold top at big;unfold bottom;omega
      simp only [inputPart,ite_eq_right lower,ite_eq_right upper]
    rw [same]
    exact Emit.register k.toSchedule h.valid _ (by simp [present,h.atSlot,Keyed.layout];omega) (by omega)
def gen : Signal → Piece
 | .arg i => leaf i
 | .literal x => push x
 | .unary k x => (gen x).join (inst k.code k.gas)
 | .binary k x y => ((gen y).join (gen x)).join (inst k.code k.gas)
 | .triple k x y z => (((gen z).join (gen y)).join (gen x)).join (inst k.code k.gas)

omit k h in
theorem aligned (e : Signal) : Exact (gen e) := by
  induction e with
  | arg i => exact alignedLeaf _
  | literal x => exact goodPush x
  | unary k x ix => exact ix.join (goodInst k.code _ (by cases k <;> decide))
  | binary k x y ix iy => exact (iy.join ix).join (goodInst k.code _ (by cases k <;> decide))
  | triple k x y z ix iy iz =>
    exact ((iz.join iy).join ix).join (goodInst k.code _ (by cases k <;> decide))

theorem expression (e : Signal)
    (refs : Emit.supported (Keyed.layout 0) e = true) (room : xs.length+e.depth+1 < 1024) :
    Block c o (initial o.layout) (gen e) xs (e::xs) (mapPreimage base) (mapPreimage base) := by
  induction e generalizing xs with
  | arg i => exact fromRegister k h i refs room
  | literal x => exact lit k.toSchedule x (by omega)
  | unary op x ix =>
      have := depth_pos x
      simp only [Signal.depth] at room
      refine (ix refs room).join (ordinary ?_)
      exact Runs.pure _ (Unary.acts k.toSchedule op _ _ (by simp;omega))
  | binary op x y ix iy =>
      obtain ⟨xok,yok⟩ := (Bool.and_eq_true _ _).mp refs
      have := depth_pos x
      simp only [Signal.depth] at room
      refine ((iy (xs:=xs) yok (by omega)).join
        (ix xok (by simp;omega))).join (ordinary ?_)
      exact Runs.pure _ (Binary.acts k.toSchedule op _ _ _ (by simp;omega))
  | triple op x y z ix iy iz =>
      simp only [Emit.supported,Bool.and_eq_true] at refs
      obtain ⟨⟨xok,yok⟩,zok⟩ := refs
      have := depth_pos x
      simp only [Signal.depth] at room
      refine (((iz (xs:=xs) zok (by omega)).join
        (iy yok (by simp;omega))).join (ix xok (by simp;omega))).join (ordinary ?_)
      exact Runs.pure _ (Triple.acts k.toSchedule op _ _ _ _ (by simp;omega))

def stage : Stack → Piece
  | [] => blank
  | x::ys => (stage ys).join (gen x)

def supports (n : Nat) (t : Signal) :=
  Emit.supported (Keyed.layout 0) t && decide (n + t.depth + 1 < 1024)

def admitted : Stack → Bool
  | [] => true
  | x::ys => supports ys.length x && admitted ys

omit k h in
theorem stages (es : Stack) : Exact (stage es) := by
  induction es with
  | nil => exact Align.empty
  | cons x xs ih => exact ih.join (aligned _)

theorem prep (es : Stack) (valid : admitted es = true) :
    Block c o (initial o.layout) (stage es) [] es (mapPreimage base) (mapPreimage base) := by
  induction es with
  | nil => exact stay
  | cons x xs go =>
    obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp valid
    obtain ⟨refs,depth⟩ := (Bool.and_eq_true _ _).mp head
    exact (go rest).join (expression k h x refs (of_decide_eq_true depth))
end MapEmit
end LedgerVM

end
