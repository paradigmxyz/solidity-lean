import VerifiedCompiler.Arithmetic.Body

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM WordVM.Reader

/-! Resolve operators using the operand types, never the context's
    expected result. The unchecked flag is a lexical property of the
    source expression, not a flag supplied by the producer. -/
def boolean (x : Expr) := Value.term .bit x

def unary (wrap : Bool) (op : Text) : Value → Option Value
  | .literal k _ => if op == [45] then some (.literal (-k)) else none
  | .term ty x => do
     match ty,op with
     | .bit,[33] => return boolean (.unary .boolNot x)
     | .sint n,[45] => return .term ty (.binary (.sint n wrap .sub) (.lit 0) x)
     | .uint _,[126] | .sint _,[126] | .bytes _,[126] => return .term ty (.unary (.inv ty) x)
     | _,_ => none

def decimal (k : Int) : Option Value := do
   let t ← (List.finRange 32).find? fun n =>
       (if k<0 then decide (fitsInt n k) else decide (k < (modulus n : Int)))
   let label := if k < 0 then ScalarType.sint t else ScalarType.uint t
   return .term label (.lit (← bound label k 0))

def conditional (c x y : Value) : Option Value := do
   let .term .bit b := c | none
   let i ← (match x with | .literal k _ => decimal k | _ => some x)
   let j ← (match y with | .literal k _ => decimal k | _ => some y)
   let (ty,l,r) ← resolve i j
   return .term ty (.test b l r)

def logical (either : Bool) (x y : Value) : Option Value := do
   let .term .bit l := x | none
   let .term .bit r := y | none
   return boolean (if either then .test l (.lit 1) r else .test l r (.lit 0))

def mathOp (wrap : Bool) (ty : ScalarType) (l r : Expr) (k : Math) : Option Value :=
  match ty with
  | .uint n => some (.term ty (.binary (.uint n wrap k) l r))
  | .sint n => some (.term ty (.binary (.sint n wrap k) l r))
  | _ => none

def bitsOp (ty : ScalarType) (l r : Expr) (k : UIntOp) : Option Value :=
   match ty with
   | .uint _ | .sint _ | .bytes _ => some (.term ty (.binary (.word k) l r))
   | _ => none

def shiftOf (right : Bool) (x y : Value) : Option Value := do
   let .term t v := x | none
   let amount ← fit (.uint 31) y
   let op ← match t with
      | .uint _ | .bytes _ => some (if right then Shift.logical else Shift.left)
      | .sint _ => some (if right then Shift.arith else Shift.left)
      | _ => none
   return .term t (.binary (.shift t op) v amount)

def inequality (ty : ScalarType) (l r : Expr) (eq greater : Bool) : Option Value :=
   match ty with
   | .bit => none
   | .sint _ => some (boolean (if greater then .unary .boolNot (.binary (.ordered (!eq)) l r)
          else .binary (.ordered eq) l r))
   | _ => some (boolean (.binary (.word (if greater then (if eq then .ge else .gt) else
          (if eq then .le else .lt))) l r))

theorem signedOrder (a : Input) (n : Size) (x y v : Expr) (p q : Word)
   (l : x.run a = .ok p) (r : y.run a = .ok q)
   (ok : inequality (.sint n) x y false true = some (.term .bit v)) :
    v.run a = .ok (flagWord (p.toInt > q.toInt)) := by
   simp only [inequality,boolean,ite_true,Bool.not_false,Option.some.injEq, Value.term.injEq,true_and] at ok
   subst v
   rw [Expr.run,Expr.run,l,r]
   change Except.ok (flagWord (flagWord (p.toInt ≤ q.toInt) = 0)) = (_ : Scalar)
   congr 1
   apply flagCongr
   simp only [flagWord]
   split
   · exact iff_of_false (by decide) (by omega)
   exact iff_of_true rfl (by omega)
/-- Constant folds below are exact. In particular, refusing a
    fractional result is different from rounding it in uint256. -/
def constant (l r : Int) : Text → Option Int
  | [43] => some (l+r)
  | [45] => some (l-r)
  | [42] => some (l*r)
  | [47] => if r ≠ 0 ∧ l % r = 0 then some (l.tdiv r) else none
  | [37] => if r ≠ 0 then some (l.tmod r) else none
  | [42,42] => if 0 ≤ r ∧ r ≤ 512 then some (l^r.toNat) else none
  | [60,60] => if 0 ≤ r ∧ r ≤ 512 then some (l <<< r.toNat) else none
  | [62,62] => if 0 ≤ r ∧ r ≤ 512 then some (l >>> r.toNat) else none
  | _ => none

def infixOf (wrap : Bool) (x y : Value) (op : Text) : Option Value := do
   if let (.literal l _,.literal r _) := (x,y) then
      let k ← constant l r op
      guard (k.natAbs < (2^4096:Nat))
      return .literal k
   if op == [38,38] then return ← logical false x y
   if op == [124,124] then return ← logical true x y
   if op == [60,60] then return ← shiftOf false x y
   if op == [62,62] then return ← shiftOf true x y
   let (ty,l,r) ← resolve x y
   match op with
   | [42] => mathOp wrap ty l r .mul
   | [47] => mathOp wrap ty l r .div
   | [37] => mathOp wrap ty l r .mod
   | [43] => mathOp wrap ty l r .add
   | [45] => mathOp wrap ty l r .sub
   | [38] => bitsOp ty l r .band
   | [94] => bitsOp ty l r .bxor
   | [124] => bitsOp ty l r .bor
   | [60] => inequality ty l r false false
   | [62] => inequality ty l r false true
   | [60,61] => inequality ty l r true false
   | [62,61] => inequality ty l r true true
   | [61,61] => return boolean (.binary (.word .eq) l r)
   | [33,61] => return boolean (.binary (.word .ne) l r)
   | _ => none

def infer (x : Option Value) : Option ScalarType := do
   let .term t _ ← x | none
   return t

theorem respects :
   let x := Value.term (.uint 0) (.ref 0)
   let y := Value.term (.sint 1) (.ref 1)
   let z := Value.term (.sint 0) (.ref 2)
   infer (infixOf false x (.literal 1) [43]) = some (.uint 0) ∧
   infer (infixOf false x y [43]) = some (.sint 1) ∧
   infer (infixOf false x z [43]) = none ∧
   (infixOf true x (.literal 256) [43]).isNone ∧
   (infixOf true x (.literal (-1)) [62,62]).isNone ∧
   (infixOf false (.literal 3) (.literal 2) [47]).isNone := by
   decide +kernel
end Width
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
namespace Width
open WordVM WordVM.Reader

/-! Precedence climbing, except that the power operator groups right
    and both arms of ?: re-enter at the lowest precedence. -/
def binding (op : Text) := if op == [42,42] then 12 else precedence op

mutual
def parseExpr (s : Locals) (wrap : Bool) : Nat → Nat → Tokens → Option (Value × Tokens)
  | 0,_,_ => none
  | n+1,level,ts => do
     let (x,tail) ← simple s wrap n ts
     restOf s wrap n level x tail

def simple (s : Locals) (wrap : Bool) : Nat → Tokens → Option (Value × Tokens)
  | 0,_ | _,[] => none
  | n+1,[40]::ts => do
     let (x,t) ← parseExpr s wrap n 1 ts
     return (x,← eat [41] t)
  | n+1,x::[40]::ts => do
     if x == word "type" then
        let ty::[41]::[46]::label::tail := ts | none
        guard (label == word "min" || label == word "max")
        let t ← scalar ty
        let v ← limitOf t (label == word "max")
        return (.term t (.lit v),tail)
     if x == [45] || x == [33] || x == [126] then
        let (e,r) ← parseExpr s wrap n 1 ts
        return (← unary wrap x e,← eat [41] r)
     let t ← scalar x
     let (e,r) ← parseExpr s wrap n 1 ts
     return (← explicit t e,← eat [41] r)
  | n+1,x::xs => do
     if x == [45] || x == [33] || x == [126] then
        let (e,t) ← simple s wrap n xs
        return (← unary wrap x e,t)
     return (← atomOf s x,xs)

def restOf (s : Locals) (wrap : Bool) : Nat → Nat → Value → Tokens → Option (Value × Tokens)
  | 0,_,_,_ => none
  | _+1,_,v,[] => some (v,[])
  | n+1,level,v,op::xs => do
     let p := binding op
     if p < level then return (v,op::xs)
     if op == [63] then
       let (b,t) ← parseExpr s wrap n 1 xs
       let (c,u) ← parseExpr s wrap n 1 (← eat [58] t)
       return (← conditional v b c,u)
     let (rhs,rest) ← parseExpr s wrap n (if op == [42,42] then p else p+1) xs
     restOf s wrap n level (← infixOf wrap v rhs op) rest
end

def expression (s : Locals) (wrap : Bool) (ts : Tokens) :=
    parseExpr s wrap (4*ts.length+16) 1 ts

def required (s : Locals) (wrap : Bool) (ty : ScalarType) (ts : Tokens) : Option (Expr × Tokens) := do
   let (q,rest) ← Width.expression s wrap ts
   return (← fit ty q,rest)

def single (s : String) (wrap : Bool := false) : Option Expr := do
    let (.term _ e,[]) ← Width.expression [] wrap (← lex (WordVM.Reader.raw (word s))) | none
    return e

def evaluation (s : String) (wrap : Bool := false) : Option Scalar := do
   return (← single s wrap).run (fun _ => 0)

def returns (s : String) (v : Word) (wrap : Bool := false) : Bool :=
    match evaluation s wrap with
    | some (.ok w) => v == w
    | _ => false

def traps (s : String) (k : Word) (wrap : Bool := false) : Bool :=
    match evaluation s wrap with
    | some (.error t) => k == t
    | _ => false

theorem examples :
   traps "uint8(250)+6" 17 ∧ returns "uint8(250)+6" 0 true ∧
   traps "int8(-128)/(-1)" 17 ∧ returns "int8(-128)/(-1)" (-128) true ∧
   returns "int8(-15) % 7" (-1) ∧ returns "int8(-15) / 4" (-3) ∧
   returns "int8(-1) >> 500" (-1) ∧ returns "uint8(7) << 75" 0 ∧
   traps "uint8(1)/uint8(0)" 18 true ∧ traps "-type(int32).min" 17 ∧
   returns "int8(uint8(254))" (-2) ∧ returns "uint16(int16(-1))" 65535 ∧
   returns "uint24(3**2**2)" 81 ∧ traps "(true ? 250 : 40)+10" 17 ∧
   returns "uint16(bytes2(uint16(65535)))" 65535 ∧
   returns "int96(-3) > int96(-8)" 1 ∧ returns "int16(127)+uint8(1)" 128 := by
   decide +kernel
end Width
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
namespace Width
open WordVM WordVM.Reader

/-! Statement grammar with lexical scoping, simultaneous value
    selection at return, and the checked/unchecked context of each
    operation. Type annotations are never read from optimizer hints. -/

abbrev Targets := List ScalarType

def yieldList (s : Locals) (wrap : Bool) : Targets → Tokens → Option (List Expr × Tokens)
  | [],_ => none
  | t::ts,rest => do
     let (e,r) ← required s wrap t rest
     if ts.isEmpty then return ([e],r)
     let (es,endList) ← yieldList s wrap ts (← eat [44] r)
     return (e::es,endList)

def ending (s : Locals) (w : Bool) (outs : Targets) (ts : Tokens) : Option (Block × Tokens) := do
   if outs.isEmpty then return (.give [],← eat [59] ts)
   let many := outs.length > 1
   let (es,r) ← yieldList s w outs (← (if many then eat [40] ts else some ts))
   let tail ← if many then eat [41] r else some r
   return (.give es,← eat [59] tail)

def assignmentOp : Text → Option Text
   | [x,61] =>
     if ([43,45,42,47,37,38,124,94] : List Nat).contains x then some [x] else none
   | [60,60,61] => some [60,60]
   | [62,62,61] => some [62,62]
   | _ => none

def increment (s : Locals) (w : Bool) (x : Text) (op : Nat) : Option Block := do
   let a ← named s x
   let after ← infixOf w (.term a.ty (.ref a.index)) (.literal 1) [op]
   return .put a.index (← fit a.ty after)

def write (s : Locals) (w : Bool) : Tokens → Option (Block × Tokens)
  | [43,43]::x::[59]::ts | x::[43,43]::[59]::ts => do return (← increment s w x 43,ts)
  | [45,45]::x::[59]::ts | x::[45,45]::[59]::ts => do return (← increment s w x 45,ts)
  | x::op::xs => do
      if x == word "delete" then return (.put (← named s op).index (.lit 0),← eat [59] xs)
      let dst ← named s x
      let (v,r) ← Width.expression s w xs
      let value ← if op == [61] then some v else do
           infixOf w (.term dst.ty (.ref dst.index)) v (← assignmentOp op)
      return (.put dst.index (← fit dst.ty value),← eat [59] r)
  | _ => none

def localSlot (s : Locals) (w : Bool) : Tokens → Option (Block × Locals × Tokens)
  | t::x::xs => do
      let ty ← scalar t
      let more ← bindOne s ⟨x,ty⟩
      if let [59]::tail := xs then return (.put s.length (.lit 0),more,tail)
      let (v,r) ← required s w ty (← eat [61] xs)
      return (.put s.length v,more,← eat [59] r)
  | _ => none

mutual
def block (w : Bool) (outs : Targets) : Nat → Locals → Tokens → Option (Block × Tokens)
  | 0,_,_ | _,_,[] => none
  | _+1,_,[125]::ts => some (.skip,ts)
  | n+1,s,ts => do
     if let some (stmt,post,rest) := localSlot s w ts then
        let (after,tail) ← block w outs n post rest
        return (.seq stmt after,tail)
     let (stmt,rest) ← statement w outs n s ts
     let (after,tail) ← block w outs n s rest
     return (.seq stmt after,tail)

def statement (w : Bool) (outs : Targets) : Nat → Locals → Tokens → Option (Block × Tokens)
  | 0,_,_ | _,_,[] => none
  | n+1,s,[123]::ts => block w outs n s ts
  | n+1,s,x::xs => do
      if x == word "return" then return ← ending s w outs xs
      if x == word "unchecked" then
         guard (!w)
         return ← block true outs n s (← eat [123] xs)
      if x == word "if" || x == word "assert" then
         let (b,t) ← required s w .bit (← eat [40] xs)
         let more ← eat [41] t
         if x == word "assert" then return (.check b,← eat [59] more)
         let (yes,r) ← statement w outs n s more
         if let some ts := eat (word "else") r then
           let (no,tail) ← statement w outs n s ts
           return (.branch b yes no,tail)
         return (.branch b yes .skip,r)
      write s w (x::xs)
end

theorem untouched (s : Locals) (p : Param) (t : Locals) (h : bindOne s p = some t) :
      t.tail = s ∧ t.length = s.length+1 := by
   simp only [bindOne,guard,Option.bind_eq_bind,Option.pure_def] at h
   split at h
   · simp only [Option.bind_some,Option.some.injEq] at h
     cases h
     exact ⟨rfl,rfl⟩
   contradiction
def parseMethod (fields : StateFields) (ts : Tokens) : Option (Method × Tokens) := do
    let (name,args,paid,after) ← headSignature ts
    let registered ← start [] (args ++ fields.map fun x => Param.mk x.name (.uint 31))
    let (rets,tokens) ← if let some s := eat (word "returns") after then params s else some ([],after)
    let s ← start registered rets
    let (b,rest) ← block false (rets.map Param.ty) (tokens.length+1) s (← eat [123] tokens)
    return (⟨name,args.map Param.ty,paid,
        List.range rets.length |>.map (fun i => registered.length+i),b⟩,rest)

def declarations (fields : StateFields) : Nat → Tokens → Option (List Method)
   | _,[[125]] => some []
   | 0,_ => none
   | budget+1,ts => do
      let (p,t) ← parseMethod fields ts
      return p::(← declarations fields budget t)

def getters (i : Nat) : StateFields → List Method
  | [] => []
  | x::xs =>
     let more := getters (i+1) xs
     if x.exposed then ⟨x.name,[],false,[],.give [.ref i]⟩::more else more

def typed (src : Bytes) : Option Contract := do
    let t::name::rest ← version (← lex src) | none
    guard (t == word "contract" && identifier name)
    let (n,next) ← LedgerVM.Reader.base rest
    let ts ← eat [123] next
    let (fields,post) ← LedgerVM.Reader.storage (ts.length+1) n 0 ts
    guard (distinct fields [])
    let all := getters 0 fields ++ (← declarations fields (post.length+1) post)
    guard (!all.isEmpty)
    return ⟨fields.map (·.key),all⟩

def file : Parser := fun src =>
   (Program.typed <$> typed src) <|> (Program.base <$> fixedWidth src)
def sourceModel := (source file).read
def generator := build file
def compileFile := Language.compile generator

theorem compiledProgram : Guarantee generator := compiler file

def acceptsProgram (s : String) := (typed (WordVM.Reader.raw (word s))).isSome

theorem grammar :
   acceptsProgram "contract C {function mul(int256 a,int256 b) public pure returns(int256){return a*b;}}" ∧
   acceptsProgram "contract C {function f(int32 a,int8 b) external returns(int40 x){unchecked {x=a+b;} if (x<0) x=-x;}}" ∧
   acceptsProgram "contract C {uint public x;function debit(uint8 v) external {x-=v;}}" ∧
   acceptsProgram "contract C {function f(bytes4 x) external pure returns(bytes2,uint32){return (bytes2(x),uint32(x));}}" ∧
   ¬acceptsProgram "contract C {function f(uint8 x) external returns(uint256){return x+256;}}" ∧
   ¬acceptsProgram "contract C {function f(uint8 x) external returns(uint8){return uint(1)+x;}}" := by
   decide +kernel
end Width
end Language
end LedgerVM

end
