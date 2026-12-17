import VerifiedCompiler.Scalar.ABI

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! Signature-level Solidity scalars, before lowering any expression.
    A width is measured in bytes. Reject both malformed spellings and
    invalid widths; only the bare aliases uint and int are normalized. -/
open WordVM.Reader

def widthOf (n : Nat) : Option (Fin 32) :=
  if ok : 1 ≤ n ∧ n ≤ 32 then some ⟨n-1,by omega⟩ else none

def scalar (txt : Text) : Option ScalarType := do
  if txt == word "uint" then return .uint 31
  if txt == word "int" then return .sint 31
  if txt == word "address" then return .addr
  if txt == word "bool" then return .bit
  let t ← (if starts (word "uint") txt then
      do pure (ScalarType.uint (← widthOf ((← nat? (txt.drop 4)) / 8)))
    else if starts (word "int") txt then
      do pure (ScalarType.sint (← widthOf ((← nat? (txt.drop 3)) / 8)))
    else if starts (word "bytes") txt then
      do pure (ScalarType.bytes (← widthOf (← nat? (txt.drop 5))))
    else none)
  guard (txt == word (abiName t))
  return t

def shapes : List ScalarType :=
  [.addr,.bit] ++ (List.finRange 32).flatMap fun w => [.uint w,.sint w,.bytes w]

theorem completeShapes : shapes.length = 98 ∧ shapes.Nodup ∧
   shapes.all (fun t => scalar (word (abiName t)) == some t) = true := by
   decide +kernel

theorem malformedNames :
    ["uint0","bytes0","int7","uint26","uint0176","bytes33","int264","b00l","address0","byte"].all
      (fun s => (scalar (word s)).isNone) = true := by decide +kernel

structure Param where
  name : Text
  ty : ScalarType

def fields : Nat → Tokens → Option (List Param × Tokens)
 | 0,_ => none
 | gas+1,t::after => do
   let ty ← scalar t
   let (name,tail) ← match after with
      | ([41]::_) | ([44]::_) => some ([],after)
      | id::xs => do
         guard (identifier id)
         pure (id,xs)
      | [] => none
   let p : Param := ⟨name,ty⟩
   match tail with
   | [41]::more => return ([p],more)
   | [44]::more => do
       let (params,last) ← fields gas more
       guard (!params.isEmpty)
       return (p::params,last)
   | _ => none
 | _,[] => none

def params (ts : Tokens) : Option (List Param × Tokens) := do
   let more ← eat [40] ts
   if let [41]::rest := more then return ([],rest)
   fields (more.length+1) more

def mode (ts : Tokens) : Option (Bool × Tokens) := do
  let a::b::after := ts | none
  if visibility a && b == word "payable" || a == word "payable" && visibility b then
     return (true,after)
  return (false,← modifiers ts)

def headSignature (ts : Tokens) : Option (Text × List Param × Bool × Tokens) := do
  let keyword::name::rest := ts | none
  guard (keyword == word "function" && identifier name)
  let (args,post) ← params rest
  let (paid,next) ← mode post
  return (name,args,paid,next)

/-- In the grammar, a local introduced directly as a for initializer
    is fresh, so default initialization gives the all-zero word. Do
    not rewrite mentions of an existing counter or a field. -/
def explicitZero : Tokens → Tokens
 | [] => []
 | head::tail =>
    let rest := explicitZero tail
    if head == word "for" then
      match rest with
      | [40]::t::x::[59]::ys =>
        if typename t == some .uint && identifier x then
           head::[40]::t::x::[61]::[48]::[59]::ys
        else head::rest
      | _ => head::rest
    else head::rest

def wordsFor (s : String) := (lex (WordVM.Reader.raw (word s))).map explicitZero

theorem counters :
    wordsFor "for(uint i;i<3;++i){}" = wordsFor "for(uint i=0;i<3;++i){}" ∧
    wordsFor "for(i;i<3;++i){}" ≠ wordsFor "for(i=0;i<3;++i){}" ∧
    wordsFor "for(uint8 i;i<3;++i){}" ≠ wordsFor "for(uint8 i=0;i<3;++i){}" := by
   decide +kernel

def smallType : ScalarType → Option Ty
  | .uint n => if n.val == 31 then some .uint else none
  | .bit => some .boolean
  | _ => none

def bindArgs : Scope → List Param → Option Scope
  | s,[] => some s
  | s,p::ps => do
     let t ← smallType p.ty
     if p.name.isEmpty then return ← bindArgs (⟨[],s.length,t⟩::s) ps
     bindArgs (← declare s p.name t).2 ps

def wideMethod (st : List LedgerVM.Reader.Field)
    (args : List Param) (post : Tokens) : Option (List Bound × Stmt × Tokens) := do
  let inputs ← LedgerVM.Reader.register (← bindArgs [] args) st
  let (scope,rets,more) ← sigEnd inputs post
  let (body,tail) ← parseStatements ⟨scope,true,rets⟩ (← eat [123] more)
  return (rets,body,tail)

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

/-! Checked projections, before they are allowed into the untyped word
    machine. ABI widening preserves the whole canonical word for unsigned
    and signed integers and for left-aligned fixed byte strings. -/
open WordVM.Reader

def widens : ScalarType → ScalarType → Prop
  | .uint a, .uint b | .sint a,.sint b | .bytes a,.bytes b => a ≤ b
  | .bit,.bit | .addr,.addr => True
  | _,_ => False

instance (a b : ScalarType) : Decidable (widens a b) := by
   unfold widens
   split <;> infer_instance

theorem sameWidth (a : ScalarType) : widens a a := by
  cases a <;> simp [widens]

theorem lengthMonotone {a b : Fin 32} (h : a ≤ b) : bits a ≤ bits b := by
   have : a.val ≤ b.val := h
   unfold bits;omega

theorem preservesEncoding {a b : ScalarType} {x : Word}
    (ok : widens a b) (before : canonical a x) : canonical b x := by
  cases a <;> cases b <;> simp only [widens] at ok
  case uint.uint a b =>
    exact Nat.lt_of_lt_of_le before (Nat.pow_le_pow_right (by decide) (lengthMonotone ok))
  case sint.sint a b =>
    have wide : half a ≤ half b :=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (lengthMonotone ok) 1)
    simp only [canonical,signed] at before ⊢
    omega
  case bytes.bytes a b =>
    have z : 2^(256-bits b) ∣ 2^(256-bits a) :=
       Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left (lengthMonotone ok) 256)
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans z (Nat.dvd_of_mod_eq_zero before))
  all_goals exact before

def project (methodName : Text) (n : Nat)
    (slots : List Nat) : Decl :=
   ⟨methodName,n,[],.leave (slots.map Term.var)⟩

theorem projection (l : Layout) (name : Text) (n : Nat) (slots : List Nat)
   (ok : ∀ i ∈ slots, i < n) (ro : Bool) (a : Input) (state : Store Word) :
   Source.method l (project name n slots) ro a state =
     .normal state (flatten (slots.map a)) := by
   simp only [Source.method,project,Source.execute]
   suffices collect (Source.slots l n a state) (slots.map Term.var) =
      .ok (slots.map a) by rw [this];rfl
   induction slots with
   | nil => rfl
   | cons i slots g =>
     rw [List.map_cons,collect,Term.eval,g (fun j p => ok j (by simp [p]))]
     simp only [Source.slots,ite_eq_left (ok i (by simp)),List.map_cons]
     rfl

def column (args : List Param) (name : Text)
    (t : ScalarType) : Option Nat := do
   guard (!name.isEmpty)
   let i := args.findIdx (fun a => a.name == name)
   let p ← args[i]?
   guard (widens p.ty t)
   return i

theorem columnIndex {args : List Param} {name : Text} {t : ScalarType} {i : Nat}
    (hit : column args name t = some i) :
    i < args.length ∧ ∃ p, args[i]? = some p ∧ widens p.ty t := by
   simp only [column,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hit
   obtain ⟨_,_,p,page,_,ok,eq⟩ := hit
   cases eq
   refine ⟨?_,p,page,?_⟩
   · exact (List.getElem?_eq_some_iff.mp page).choose
   unfold guard at ok
   split at ok
   next h => exact h
   contradiction

def columns (args : List Param) : List Param → Tokens → Option (List Nat × Tokens)
  | [],_ => none
  | out::more,n::tail => do
    guard out.name.isEmpty
    let i ← column args n out.ty
    if more.isEmpty then return ([i],tail)
    let (xs,s) ← columns args more (← eat [44] tail)
    return (i::xs,s)
  | _,[] => none

def picker (args : List Param) (post : Tokens) : Option (List Nat × Tokens) := do
   let (outs,r) ← params (← eat (word "returns") post)
   let ts ← eat (word "return") (← eat [123] r)
   let multi := 1 < outs.length
   let (xs,tail) ← columns args outs (← (if multi then eat [40] ts else some ts))
   let next ← (if multi then eat [41] tail else some tail)
   let [59]::[125]::endSig := next | none
   guard (xs.all fun i => i < args.length)
   return (xs,endSig)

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

/-! Parser for whole-slot fields, any combination of scalar ABI
    projection methods, and uint256 / bool state transitions. A narrow
    arithmetic operand cannot enter a uint256 expression by erasing a
    type annotation. -/
open WordVM.Reader
abbrev StateFields := List LedgerVM.Reader.Field

def distinct (fields : StateFields) (args : List Param) :=
    let publicNames := (args.map Param.name).filter (fun s => !s.isEmpty)
    decide (publicNames ++ fields.map LedgerVM.Reader.Field.name).Nodup

abbrev MethodParser := StateFields → Text → List Param → Tokens → Option (Decl × Tokens)

def projectBody : MethodParser := fun _ name args ts => do
   let (js,rest) ← picker args ts
   return (project name args.length js,rest)

def wordBody : MethodParser := fun st name args post => do
   let (rets,b,more) ← wideMethod st args post
   return (⟨name,args.length,rets,b⟩,more)

def bodies : MethodParser := fun st name args post =>
   wordBody st name args post <|> projectBody st name args post

def methods (read : MethodParser) (st : StateFields) : Nat → Tokens → Option (List Entry)
  | _,[[125]] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (name,args,paid,post) ← headSignature ts
    guard (distinct st args)
    let (d,rest) ← read st name args post
    let more ← methods read st fuel rest
    return ⟨d,args.map Param.ty,paid⟩::more

def readWith (read : MethodParser) (src : Bytes) : Option File := do
  let tokens ← version (← lex src)
  let t::name::rest := explicitZero tokens | none
  guard (t == word "contract" && identifier name)
  let (n,more) ← LedgerVM.Reader.base rest
  let ts ← eat [123] more
  let (state,post) ← LedgerVM.Reader.storage (ts.length+1) n 0 ts
  guard (distinct state [])
  let getters := (LedgerVM.Reader.getters 0 state).map fun d => Entry.mk d [] false
  let externalMethods ← methods read state (post.length+1) post
  let table := getters ++ externalMethods
  guard (!table.isEmpty)
  return ⟨state.map (·.key),table⟩

def scalarFile := readWith bodies
def compileScalar := compile (generator scalarFile)
def scalarSemantics := (language scalarFile).read
def readString (s : String) := scalarFile (WordVM.Reader.raw (word s))

theorem expanded : Guarantee (generator scalarFile) := certified _

theorem noSilentWidening :
    (readString "contract C { function id(uint8 x) external returns(uint) {return x + 1;} }").isNone ∧
    (readString "contract C { function id(int8 x) external returns(uint8) {return x;} }").isNone ∧
    (readString "contract C { function id(uint x) external returns(uint8) {return x;} }").isNone ∧
    (readString "contract C { function id(bytes32 x) external returns(bytes4) {return x;} }").isNone ∧
    (readString "contract C { function id(bool x) external returns(uint256) {return x;} }").isNone := by
    decide +kernel

theorem expandedInputs :
    (readString "contract C { function id(uint8 x,int8 y,bytes2 z) public pure returns(int256,uint256,bytes8) {return (y,x,z);} }").isSome ∧
    (readString "contract C { function id(address x) public payable returns(address) {return x;} }").isSome ∧
    (readString "contract C { uint public x; function f(bool b,uint v) external payable { if(b){ x=v; } } }").isSome ∧
    (readString "contract C { uint public x; function f(uint y) external { for(uint i; i<3;++i){ x+=y; } } }").isSome := by
    decide +kernel

end Language
end LedgerVM

end
