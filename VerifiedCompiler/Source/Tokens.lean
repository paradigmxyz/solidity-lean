import VerifiedCompiler.Codegen.Entry

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 5600000
set_option maxRecDepth 17000

open Compact

open Source (ascii)
namespace Reader

/-! Total byte lexer for the non-assembly, non-string reader.
    Maximal munch for word tokens and operators. Refuse control bytes,
    non-ASCII (including line separators), unfinished comments and
    unknown punctuation. -/
abbrev Text := List Nat
abbrev Tokens := List Text

def word (s : String) : Text := s.toList.map Char.toNat
def raw (x : Text) := x.map (BitVec.ofNat 8)
def space (x : Nat) := x == 32 || x == 9 || x == 13 || x == 10
def visible (x : Nat) := space x || (32 ≤ x && x < 127)
def number (x : Nat) := 48 ≤ x && x ≤ 57
def alpha (x : Nat) := (97 ≤ x && x ≤ 122) || (65 ≤ x && x ≤ 90) || x == 95 || x == 36
def nameChar (x : Nat) := alpha x || number x

def ignoreLine : Text → Text
 | [] => []
 | x::xs => if x == 10 || x == 13 then xs else ignoreLine xs

def ignoreBlock : Text → Option Text
 | [] => none
 | 42::47::xs => some xs
 | _::xs => ignoreBlock xs

def many (a : Nat) : Bool :=
  a == 43 || a == 45 || a == 38 || a == 124 || a == 60 || a == 62 ||
  a == 42 || a == 61

def fuse (a b : Nat) : Bool :=
   (a == b && many a) ||
   (b == 61 && ([33,37,38,42,43,45,47,60,62,94,124] : List Nat).contains a) ||
   (a == 61 && b == 62) || (a == 45 && b == 62) || (a == 58 && b == 61)

def punctuation (x : Nat) : Bool :=
  ([33,37,38,40,41,42,43,44,45,46,47,58,59,60,61,62,63,91,93,94,123,124,125,126] : List Nat).contains x

def symbol (x : Nat) : Text → Text × Text
  | [] => ([x],[])
  | y::ys =>
    if fuse x y then
      match ys with
      | 61::zs => if x == y && (x == 60 || x == 62) then ([x,y,61],zs) else ([x,y],ys)
      | _ => ([x,y],ys)
    else ([x],y::ys)

def tokenize : Nat → Text → Option Tokens
 | _, [] => some []
 | 0, _ => none
 | n+1, 47::47::xs => tokenize n (ignoreLine xs)
 | n+1, 47::42::xs => do tokenize n (← ignoreBlock xs)
 | n+1, x::xs =>
   if space x then tokenize n xs
   else if nameChar x then do
     let t := x::xs.takeWhile nameChar
     return t :: (← tokenize n (xs.dropWhile nameChar))
   else if punctuation x then do
     let (t,z) := symbol x xs
     return t :: (← tokenize n z)
   else none

def lex (file : List Byte) : Option Tokens := do
  let xs := file.map BitVec.toNat
  guard (xs.all visible)
  tokenize xs.length xs

def keyword (t : Text) : Bool :=
  (["abstract","after","alias","anonymous","apply","as","assembly","auto","bool","break","byte","bytes","calldata","case","catch","constant","constructor","continue","contract","copyof","days","default","define","delete","do","else","emit","enum","error","ether","event","external","fallback","false","final","finney","fixed","for","from","function","gwei","hex","hours","if","immutable","implements","import","in","indexed","inline","int","interface","internal","is","let","library","macro","mapping","match","memory","minutes","modifier","mutable","new","null","of","override","partial","payable","pragma","private","promise","public","pure","receive","reference","relocatable","return","returns","sealed","seconds","sizeof","static","storage","string","struct","supports","switch","szabo","this","throw","true","try","type","typedef","typeof","ufixed","uint","unchecked","unicode","using","var","view","virtual","weeks","wei","while","years","address","layout","transient","at"] : List String).any (fun x => t == word x)
def starts (x y : Text) := y.take x.length == x
def typeLike (x : Text) :=
  [word "int",word "uint",word "bytes",word "fixed",word "ufixed"].any (fun a =>
    starts a x && (x.drop a.length).all (fun d => number d || d == 120))
def identifier (x : Text) : Bool :=
  match x with
  | [] => false
  | a::as_ => alpha a && as_.all nameChar && !keyword x && !typeLike x &&
     x != [95] && x != word "msg" && x != word "block" && x != word "tx" &&
     x != word "mulmod" && x != word "addmod" && x != word "assert" && x != word "require" &&
     x != word "revert" && x != word "super" && x != word "abi"

def nibble (c : Nat) : Option Nat :=
   if number c then some (c-48)
   else if 65 ≤ c ∧ c ≤ 70 then some (c-55)
   else if 97 ≤ c ∧ c ≤ 102 then some (c-87)
   else none

def digits (b : Nat) : Bool → Nat → Text → Option Nat
  | ok,n,[] => if ok then some n else none
  | ok,n,95::xs => if ok then digits b false n xs else none
  | _,n,c::cs => do
    let v ← nibble c
    guard (v < b)
    let next := b*n+v
    guard (next < 2^256)
    digits b true next cs

def nat? : Text → Option Nat
  | [] => none
  | [48] => some 0
  | 48::120::xs => digits 16 false 0 xs
  | 48::_ => none
  | xs => digits 10 false 0 xs

theorem bytes (f : List Byte) : raw (f.map BitVec.toNat) = f := by
  induction f <;> simp [raw] at *
  assumption

theorem examples :
    lex (ascii "a>>=1;/* */b//n\n++x") =
      some [[97],[62,62,61],[49],[59],[98],[43,43],[120]] ∧
    lex (ascii "/* no end") = none ∧
    nat? (word "0xff_00") = some 65280 ∧
    nat? (word "12_") = none ∧
    nat? (word "0_1") = none ∧
    nat? (word "0x_f") = none ∧
    nat? (word "0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff") = none := by
  decide +kernel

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

/-! Frontend for side-effect-free expressions. Only the exact uint256
    domain and booleans here. Do not silently treat a rational literal
    expression as if it were machine arithmetic. -/
inductive Ty where
  | uint | boolean | numeral
  deriving DecidableEq, BEq, Repr

def typename : Text → Option Ty
  | [117,105,110,116] | [117,105,110,116,50,53,54] => some .uint
  | [98,111,111,108] => some .boolean
  | _ => none

structure Bound where
  name : Text
  index : Nat
  ty : Ty

abbrev Scope := List Bound

def find (s : Scope) (key : Text) : Option Bound := s.find? (fun v => v.name == key)

def declare (s : Scope) (name : Text) (ty : Ty) : Option (Bound × Scope) := do
  guard (identifier name && (find s name).isNone)
  let v := Bound.mk name s.length ty
  return (v,v::s)

structure Typed where
  term : Term
  ty : Ty

def Bound.read (b : Bound) : Typed := ⟨.var b.index,b.ty⟩

def atom (s : Scope) (x : Text) : Option Typed := do
  if x == word "true" then return ⟨.lit 1,.boolean⟩
  if x == word "false" then return ⟨.lit 0,.boolean⟩
  if let some n := nat? x then return ⟨.lit (Series.w n),.numeral⟩
  return (← find s x).read

def assignable (expected actual : Ty) : Bool :=
   expected == actual || (expected == .uint && actual == .numeral)
def numeric (t : Ty) := assignable .uint t

def arithmetic (wrap : Bool) (op : UIntOp) (x y : Typed) : Option Typed := do
  guard (numeric x.ty && numeric y.ty && (x.ty == .uint || y.ty == .uint))
  if op == .shl || op == .shr then guard (x.ty == .uint)
  return ⟨.pair wrap op x.term y.term,.uint⟩

def comparison (wrap : Bool) (op : UIntOp) (x y : Typed) : Option Typed := do
  guard ((numeric x.ty && numeric y.ty) ||
     ((op == .eq || op == .ne) && x.ty == .boolean && y.ty == .boolean))
  return ⟨.pair wrap op x.term y.term,.boolean⟩

def both (disj : Bool) (x y : Typed) : Option Typed := do
  guard (x.ty == .boolean && y.ty == .boolean)
  let value := if disj then x.term.orElse y.term else x.term.andThen y.term
  return ⟨value,.boolean⟩

def cond (c x y : Typed) : Option Typed := do
  guard (c.ty == .boolean)
  let kind ← if x.ty == y.ty && x.ty != .numeral then some x.ty
    else if numeric x.ty && numeric y.ty && (x.ty == .uint || y.ty == .uint)
      then some Ty.uint
    else none
  return ⟨.choose c.term x.term y.term,kind⟩

def modular (k : Triple) (x y n : Typed) : Option Typed := do
  guard (numeric x.ty && numeric y.ty && numeric n.ty)
  return ⟨.ternary k x.term y.term n.term,.uint⟩

def prefixOp (op : Text) (x : Typed) : Option Typed := do
  if op == [33] && x.ty == .boolean then return ⟨.single .complement x.term,.boolean⟩
  if op == [126] && x.ty == .uint then return ⟨.single .inv x.term,.uint⟩
  none

def precedence : Text → Nat
 | [42] | [47] | [37] => 11
 | [43] | [45] => 10
 | [60,60] | [62,62] => 9
 | [38] => 8
 | [94] => 7
 | [124] => 6
 | [60] | [62] | [60,61] | [62,61] => 5
 | [61,61] | [33,61] => 4
 | [38,38] => 3
 | [124,124] => 2
 | [63] => 1
 | _ => 0

def infixOp (wrap : Bool) (x y : Typed) : Text → Option Typed
 | [42] => arithmetic wrap .mul x y
 | [47] => arithmetic wrap .div x y
 | [37] => arithmetic wrap .mod x y
 | [43] => arithmetic wrap .add x y
 | [45] => arithmetic wrap .sub x y
 | [60,60] => arithmetic wrap .shl x y
 | [62,62] => arithmetic wrap .shr x y
 | [38] => arithmetic wrap .band x y
 | [94] => arithmetic wrap .bxor x y
 | [124] => arithmetic wrap .bor x y
 | [60] => comparison wrap .lt x y
 | [62] => comparison wrap .gt x y
 | [60,61] => comparison wrap .le x y
 | [62,61] => comparison wrap .ge x y
 | [61,61] => comparison wrap .eq x y
 | [33,61] => comparison wrap .ne x y
 | [38,38] => both false x y
 | [124,124] => both true x y
 | _ => none

theorem uniqueBinding {s : Scope} {x : Text} {t : Ty} {b : Bound} {next : Scope}
    (h : declare s x t = some (b,next)) :
    b.index = s.length ∧ b.name = x ∧ find s x = none ∧ find next x = some b := by
  unfold declare at h
  cases e : find s x with
  | some f => simp [e,guard,show (failure : Option Unit) = none from rfl] at h
  | none =>
    by_cases ok : identifier x = true
    · simp [e,ok,guard] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [find]
    simp [e,ok,guard,show (failure : Option Unit) = none from rfl] at h

end Reader
end WordVM

end
