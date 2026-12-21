import VerifiedCompiler.Source.Expression

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 5600000
set_option maxRecDepth 17000

open Compact

open Source (ascii)
namespace Reader

/-! Function boundaries, declarations and updates. Named return slots
    and uninitialized locals start at the Solidity zero value. Lexical
    slots are distinct even when an argument has no name. -/

def parameters (arguments : Bool) : Nat → Scope → Tokens → Option (Scope × List Bound × Tokens)
 | 0,_,_ => none
 | n+1,s,ty::rest => do
   let t ← typename ty
   if arguments then guard (t == .uint)
   let (b,scope,tail) ← match rest with
     | ([41]::_) | ([44]::_) =>
        let b : Bound := ⟨[],s.length,t⟩
        some (b,b::s,rest)
     | name::tail => do
       let (b,scope) ← declare s name t
       pure (b,scope,tail)
     | _ => none
   match tail with
   | [41]::ts => return (scope,[b],ts)
   | [44]::ts => do
     let (ss,more,r) ← parameters arguments n scope ts
     return (ss,b::more,r)
   | _ => none
 | _,_,_ => none

def arguments (ts : Tokens) : Option (Scope × Tokens) := do
  let [40]::rest := ts | none
  if let [41]::r := rest then return ([],r)
  let (s,_,next) ← parameters true (ts.length+1) [] rest
  return (s,next)

def sigEnd (s : Scope) (ts : Tokens) : Option (Scope × List Bound × Tokens) := do
  let t::tail := ts | none
  if t != word "returns" then return (s,[],ts)
  let rest ← eat [40] tail
  parameters false (ts.length+1) s rest

def finish (xs : List Bound) : Body := .give (xs.map fun x => .var x.index)

def get (s : Scope) (wrap : Bool) (t : Ty) (ts : Tokens) : Option (Term × Tokens) := do
  let (x,rest) ← expression s wrap ts
  guard (assignable t x.ty)
  return (x.term,rest)

def tuple (s : Scope) (wrap : Bool) : List Bound → Tokens → Option (List Term × Tokens)
 | [],ts => some ([],ts)
 | b::bs,ts => do
   let (v,rest) ← get s wrap b.ty ts
   if bs.isEmpty then return ([v],rest)
   let (us,tail) ← tuple s wrap bs (← eat [44] rest)
   return (v::us,tail)

def leave (s : Scope) (wrap : Bool) (rets : List Bound) (ts : Tokens) :
    Option (Stmt × Tokens) := do
  if let [59]::rest := ts then
    guard (rets.all fun b => !b.name.isEmpty)
    return (.leave (rets.map fun b => .var b.index),rest)
  guard (!rets.isEmpty)
  let many := rets.length > 1
  let args ← if many then eat [40] ts else some ts
  let (vs,tail) ← tuple s wrap rets args
  let rest ← if many then eat [41] tail else some tail
  return (.leave vs,← eat [59] rest)

def localBinding (s : Scope) (wrap : Bool) (t : Ty) (ts : Tokens) :
    Option (Stmt × Scope × Tokens) := do
  let name::tail := ts | none
  let (b,scope) ← declare s name t
  match tail with
   | [59]::rest => return (.store b.index (.lit 0),scope,rest)
   | [61]::more => do
      let (e,rest) ← get s wrap t more
      return (.store b.index e,scope,← eat [59] rest)
   | _ => none

def assignment : Text → Option UIntOp
 | [43,61] => some .add
 | [45,61] => some .sub
 | [42,61] => some .mul
 | [47,61] => some .div
 | [37,61] => some .mod
 | [38,61] => some .band
 | [124,61] => some .bor
 | [94,61] => some .bxor
 | [60,60,61] => some .shl
 | [62,62,61] => some .shr
 | _ => none

def incOp (x : Text) : Option UIntOp :=
   if x == [43,43] then some .add else if x == [45,45] then some .sub else none

def increment (wrap : Bool) (b : Bound) (op : UIntOp) : Option Stmt := do
  guard (b.ty == .uint)
  return .store b.index (.pair wrap op (.var b.index) (.lit 1))

def update (s : Scope) (wrap : Bool) (x : Text) (ts : Tokens) :
    Option (Stmt × Tokens) := do
  let op::tail := ts | none
  if let some tag := incOp x then
    return (← increment wrap (← find s op) tag,← eat [59] tail)
  let b ← find s x
  if let some tag := incOp op then
    return (← increment wrap b tag,← eat [59] tail)
  let (rhs,next) ← get s wrap b.ty tail
  let rest ← eat [59] next
  if op == [61] then return (.store b.index rhs,rest)
  guard (b.ty == .uint)
  return (.store b.index (.pair wrap (← assignment op) (.var b.index) rhs),rest)

theorem initialLocals (s : Scope) (t : Ty) (name : Text) (b : Bound) (outer : Scope)
    (d : declare s name t = some (b,outer))
    (args : Nat) (xs : List Byte) (h : args ≤ s.length) :
    WordVM.arguments args xs b.index = 0 := by
  rw [WordVM.arguments,(uniqueBinding d).1,ite_eq_right (Nat.not_lt.mpr h)]

end Reader
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 5600000
set_option maxRecDepth 17000

open Compact

open Source (ascii)
namespace Reader

/-! Scope management is explicit. Braced branches and loop bodies restore
    the outer lexical frame. The only accepted counted loop has a fresh
    uint256 counter, fixed exclusive end and mandatory unit increment. -/
structure Context where
  scope : Scope
  checked : Bool
  result : List Bound

def test (c : Context) (ts : Tokens) : Option (Term × Tokens) := do
  let (e,tail) ← get c.scope (!c.checked) .boolean (← eat [40] ts)
  return (e,← eat [41] tail)

def counter (s : Scope) (tokens : Tokens) : Option (Nat × Scope × Nat × Tokens) := do
  let [40]::ty::x::[61]::[48]::[59]::y::[60]::last::[59]::u::v::[41]::rest := tokens | none
  guard (typename ty == some .uint && x == y)
  guard ((u == [43,43] && v == x) || (u == x && v == [43,43]))
  let (b,s') ← declare s x .uint
  let n ← nat? last
  guard (n ≤ 256)
  return (b.index,s',n,rest)

def protectedLoop (i n : Nat) (b : Stmt) : Option Stmt :=
  if b.writes i || n > 256 then none else some (Stmt.forCount i n b)

theorem loopSemantics (i n : Nat) (b c : Stmt) (k : Input → Reply)
    (s : Input) (h : protectedLoop i n b = some c) :
    c.run k s = Stmt.drive i n b k n (record s i 0) := by
  unfold protectedLoop at h
  split at h
  · contradiction
  · rename_i ok
    cases h
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at ok
    exact Stmt.counted _ _ _ _ (by simpa using ok.1) (by unfold limit; omega) _

mutual
def block (c : Context) : Nat → Tokens → Option (Stmt × Tokens)
 | 0,_ => none
 | _+1, [] => none
 | _+1,[125]::tail => some (.skip,tail)
 | n+1,x::xs => do
    let (a,scope,ts) ← command c n x xs
    let (b,rest) ← block {c with scope} n ts
    return (.seq a b,rest)

def command (c : Context) : Nat → Text → Tokens → Option (Stmt × Scope × Tokens)
 | 0,_,_ => none
 | n+1,x,xs => do
    if x == [59] then return (.skip,c.scope,xs)
    if x == [123] then
      let (b,t) ← block c n xs
      return (b,c.scope,t)
    if x == word "unchecked" then
      guard c.checked
      let (b,t) ← block { c with checked := false } n (← eat [123] xs)
      return (b,c.scope,t)
    if x == word "if" then
      let (e,t) ← test c xs
      let (yes,ts) ← block c n (← eat [123] t)
      if let some els := eat (word "else") ts then
        let (no,more) ← block c n (← eat [123] els)
        return (.cond e yes no,c.scope,more)
      return (.cond e yes .skip,c.scope,ts)
    if x == word "for" then
      let (idx,s',count,ts) ← counter c.scope xs
      let (b,rest) ← block {c with scope:=s'} n (← eat [123] ts)
      return (← protectedLoop idx count b,c.scope,rest)
    if x == word "return" then
      let (b,ts) ← leave c.scope (!c.checked) c.result xs
      return (b,c.scope,ts)
    if x == word "assert" then
      let (e,ts) ← test c xs
      return (.assertThat e,c.scope,← eat [59] ts)
    if let some tx := typename x then
      localBinding c.scope (!c.checked) tx xs
    else
      let (b,t) ← update c.scope (!c.checked) x xs
      return (b,c.scope,t)
end

def parseStatements (c : Context) (xs : Tokens) : Option (Stmt × Tokens) :=
  block c (2*xs.length+4) xs

def rejectBody (s : String) : Bool := (do
  let ts ← lex (ascii s)
  let (_,[]) ← parseStatements ⟨[],true,[]⟩ ts | none
  return true).isNone

theorem refused :
  rejectBody "for (uint i=0; i<4; i++) { i++; } }" ∧
  rejectBody "unchecked { unchecked { } } }" ∧
  rejectBody "uint x; uint x = 1; }" ∧
  rejectBody "bool b = 2; }" ∧
  rejectBody "if (true) { uint x; } x++; }" ∧
  rejectBody "uint x = 1; x += 5; " := by decide +kernel

end Reader
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 5600000
set_option maxRecDepth 17000

open Compact

open Source (ascii)
namespace Reader

/-! Single-unit external methods, public or external, with a default
    constructor. All declarations and all input bytes must be consumed.
    No HIR, AST or signature supplied by a producer is trusted. -/
structure Decl where
  name : Text
  inputs : Nat
  results : List Bound
  statement : Stmt

structure File where
  name : Text
  methods : List Decl

def visibility (t : Text) := t == word "public" || t == word "external"
def effects (t : Text) := t == word "view" || t == word "pure"

def modifiers : Tokens → Option Tokens
 | a::b::ts => do
    if visibility a then
      if effects b then return ts
      return b::ts
    guard (effects a && visibility b)
    return ts
 | _ => none

def method (ts : Tokens) : Option (Decl × Tokens) := do
  let keyword::name::rest := ts | none
  guard (keyword == word "function" && identifier name)
  let (args,post) ← arguments rest
  let (scope,rets,more) ← sigEnd args (← modifiers post)
  let (body,tail) ← parseStatements ⟨scope,true,rets⟩ (← eat [123] more)
  return (⟨name,args.length,rets,body⟩,tail)

def members : Nat → Tokens → Option (List Decl)
  | _, [[125]] => some []
  | 0,_ => none
  | n+1,ts => do
     let (decl,rest) ← method ts
     return decl :: (← members n rest)

def version (s : Tokens) : Option Tokens := do
  let t::ts := s | none
  if t != word "pragma" then return s
  let rest ← eat (word "solidity") ts
  let rest := (eat [94] rest).getD rest
  let [48]::[46]::[56]::[46]::v::[59]::tail := rest | none
  guard (v.all number)
  let n ← nat? v
  guard (n ≤ 39)
  return tail

def parse (file : List Byte) : Option File := do
   let t::name::[123]::rest ← version (← lex file) | none
   guard (t == word "contract" && identifier name)
   let ds ← members (rest.length+1) rest
   guard (!ds.isEmpty)
   return ⟨name,ds⟩

namespace Decl
variable (d : Decl)
def lower : Method :=
  ⟨raw d.name,d.inputs,d.results.length,d.statement.lower (finish d.results)⟩

def eval (s : Input) := d.statement.run (fun z => collect z
    (d.results.map fun v => .var v.index)) s

theorem lowering (s : Input) : d.lower.body.eval s = d.eval s :=
   d.statement.correct (finish d.results) s

def signature := raw d.name ++ [40] ++
   List.intercalate [44] (List.replicate d.inputs (ascii "uint256")) ++ [41]
def tag := Two.tag d.signature

theorem matchKey : d.tag = d.lower.key := rfl

def encode (xs : List Word) := wire d.tag xs
end Decl

def lookup (e : Env) : List Decl → Observation
  | [] => deny
  | d::ds =>
    if e.input.take 4 = d.tag.bytes then
      if e.value = 0 ∧ 4+32*d.inputs ≤ e.input.length then
        response (d.eval (WordVM.arguments d.inputs e.input))
      else deny
    else lookup e ds

namespace File
variable (f : File)
def lower : Program := f.methods.map Decl.lower
def eval (e : Env) : Observation :=
  if e.input.length < 4 then deny else lookup e f.methods

theorem calls (e : Env) : f.lower.denote e = f.eval e := by
  suffices ∀ ds, Program.matchInput e (ds.map Decl.lower) = lookup e ds by
    simp only [eval,lower,Program.denote,this]
  intro ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,Program.matchInput,lookup,ih,d.matchKey]
    simp only [show d.lower.args = d.inputs from rfl,d.lowering]

theorem canonical (h : f.lower.keys.Nodup) {d : Decl} (m : d ∈ f.methods)
    (e : Env) (xs : List Word) (arity : xs.length = d.inputs) :
    f.eval {e with value:=0,input:=d.encode xs} = response (d.eval (values xs)) := by
  rw [←calls,←Program.dispatch]
  rw [←d.lowering]
  exact Program.applyMethod f.lower h (f:=d.lower) (List.mem_map.mpr ⟨d,m,rfl⟩) e xs arity

end File
end Reader
end WordVM

end
