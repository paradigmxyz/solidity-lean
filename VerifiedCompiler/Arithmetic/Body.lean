import VerifiedCompiler.Arithmetic.Casts

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM

/-! The compositional expression language *before* integer lowering.
    No precondition about a variable's canonical representation is
    necessary for the lowering theorem. A selected failing branch,
    including the first failure of two operands, keeps its panic. -/

inductive One where
  | cast (to : ScalarType)
  | boolNot
  | inv (to : ScalarType)
  | pack (n : Size)
  | unpack (n : Size)
  deriving Repr

def One.run (v : Word) : One → Word
  | .cast t => tidy t v
  | .boolNot => flagWord (v = 0)
  | .inv t => tidy t (~~~v)
  | .pack n => leftBytes n v
  | .unpack n => unpad n v

def One.expand (x : Term) : One → Term
  | .cast t => tidyTerm t x
  | .boolNot => .single .complement x
  | .inv t => tidyTerm t (notWord x)
  | .pack n => .pair true .shl x (.lit (padding n))
  | .unpack n => .pair true .shr x (.lit (padding n))

theorem cleanOne (a : Input) (f : One) (x : Term) :
    (f.expand x).eval a = (x.eval a).map (fun v => f.run v) := by
   cases f with
   | cast t => exact tidyLower t x a
   | boolNot => rw [One.expand,Term.eval];cases x.eval a <;> rfl
   | inv t =>
     rw [One.expand,tidyLower,notWord,Term.eval]
     cases x.eval a <;> rfl
   | pack n =>
     change (Shift.left.code x (.lit (padding n))).eval a = _
     rw [asShift,Term.eval]
     simp only [capped]
     cases x.eval a <;> rfl
   | unpack n =>
     change (Shift.logical.code x (.lit (padding n))).eval a = _
     rw [asShift,Term.eval]
     simp only [capped]
     cases x.eval a <;> rfl

inductive TwoOp where
   | uint (n : Size) (wrap : Bool) (op : Math)
   | sint (n : Size) (wrap : Bool) (op : Math)
   | shift (t : ScalarType) (op : Shift)
   | ordered (equal : Bool)
   | word (op : UIntOp)
   deriving Repr

def TwoOp.run (u v : Word) : TwoOp → Scalar
  | .uint n w k => k.unsigned n w u.toNat v.toNat
  | .sint n w k => k.integer n w u.toInt v.toInt
  | .shift t s => .ok (tidy t (s.run u v))
  | .ordered eq => .ok (flagWord (if eq then u.toInt ≤ v.toInt else u.toInt < v.toInt))
  | .word k => UIntOp.apply true k u v

def TwoOp.expand (x y : Term) : TwoOp → Term
  | .uint n w k => k.unsignedCode n w x y
  | .sint n w k => k.signedCode n w x y
  | .shift t s => tidyTerm t (s.code x y)
  | .ordered eq => signedLess eq x y
  | .word k => .pair true k x y

theorem cleanTwo (a : Input) (f : TwoOp) (x y : Term) :
    (f.expand x y).eval a = lift2 (fun u v => f.run u v) (x.eval a) (y.eval a) := by
   cases f with
   | uint n wrap op => exact unsignedLaw a op n wrap x y
   | sint n wrap op => exact signedLaw a op n wrap x y
   | shift t op => exact shiftLaw t op a x y
   | ordered eq => exact compare a x y eq
   | word k => rw [TwoOp.expand,Term.eval];rfl

inductive Expr where
   | ref (k : Nat)
   | lit (v : Word)
   | unary (f : One) (x : Expr)
   | binary (f : TwoOp) (x y : Expr)
   | test (c t e : Expr)
   deriving Repr

def Expr.run (s : Input) : Expr → Scalar
   | .ref k => .ok (s k)
   | .lit v => .ok v
   | .unary k x => (x.run s).map (fun v => k.run v)
   | .binary k x y => lift2 (fun u v => k.run u v) (x.run s) (y.run s)
   | .test c t e => do
       let v ← c.run s
       if v=0 then e.run s else t.run s

def Expr.emit : Expr → Term
   | .ref k => .var k
   | .lit v => .lit v
   | .unary k x => k.expand x.emit
   | .binary k x y => k.expand x.emit y.emit
   | .test c t e => .choose c.emit t.emit e.emit

theorem lower (a : Input) (x : Expr) : x.emit.eval a = x.run a := by
   induction x <;> simp only [Expr.run,Expr.emit,Term.eval,cleanOne,cleanTwo, *]

theorem compiled (x : Expr) (s : Symbols) (a : Input) :
    (x.emit.lower s).atCall a = x.run (instantiate a s) := by
    rw [Term.correct,lower]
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
open WordVM

/-! The denotation executes the typed tree before sign/magnitude
    splitting, masks, or panic checks are inserted. Write protection
    belongs to the assignment, not the RHS expression. -/

def columns (s : Input) : List Expr → Reply
   | [] => .ok []
   | x::xs => pushAnswer (x.run s) (fun _ => columns s xs)

theorem replies (s : Input) (es : List Expr) :
    collect s (es.map Expr.emit) = columns s es := by
   induction es <;> simp only [collect,columns,List.map_cons,List.map_nil,lower, *]

inductive Block where
   | skip
   | put (i : Nat) (e : Expr)
   | check (e : Expr)
   | give (xs : List Expr)
   | seq (p q : Block)
   | branch (guard : Expr) (yes no : Block)
   deriving Repr

def Block.emit : Block → WordVM.Reader.Stmt
   | .skip => .skip
   | .put i e => .store i e.emit
   | .check e => .assertThat e.emit
   | .give xs => .leave (xs.map Expr.emit)
   | .seq p q => .seq p.emit q.emit
   | .branch e yes no => .cond e.emit yes.emit no.emit

def Block.run (d : LedgerVM.Source.Scope) :
     Block → LedgerVM.Source.Proceed → LedgerVM.Source.Proceed
   | .skip,next => next
   | .put i e,next => fun s state => LedgerVM.Source.use (e.run s) fun v =>
        LedgerVM.Source.assign d i v next s state
   | .check e,next => fun s state => LedgerVM.Source.use (e.run s) fun v =>
        if v=0 then .failure (report 1) else next s state
   | .give es,_ => fun s state => LedgerVM.Source.reply state (columns s es)
   | .seq p q,next => p.run d (q.run d next)
   | .branch cond t f,next => fun s state => LedgerVM.Source.use (cond.run s) fun v =>
        if v=0 then f.run d next s state else t.run d next s state

theorem blocks (d : LedgerVM.Source.Scope) (q : Block) (next : LedgerVM.Source.Proceed) :
    LedgerVM.Source.execute d q.emit next = q.run d next := by
   induction q generalizing next <;>
     simp only [Block.emit,LedgerVM.Source.execute,Block.run,lower,replies, *]

structure Method where
    name : WordVM.Reader.Text
    args : List ScalarType
    payable : Bool
    returns : List Nat
    body : Block

def Method.core (p : Method) : Entry :=
   ⟨⟨p.name,p.args.length,p.returns.map (fun i => ⟨[],i,.uint⟩),p.body.emit⟩,p.args,p.payable⟩

def Method.call (l : Layout) (p : Method) (e : Env) (state : Store Word) : Behavior :=
    if (e.value = 0 ∨ p.payable = true) ∧ 4+32*p.args.length ≤ e.input.length then
       let args := Tape.args e.input
       if accepts args 0 p.args then
          let ctx := LedgerVM.Source.Scope.mk l p.args.length e.isStatic
          let locals := LedgerVM.Source.slots l p.args.length args state
          p.body.run ctx
             (fun s w => LedgerVM.Source.reply w (columns s (p.returns.map Expr.ref))) locals state
       else .failure []
    else .failure []

theorem calls (l : Layout) (p : Method) (e : Env) (s : Store Word) :
     interact l p.core e s = p.call l e s := by
   simp only [interact,Method.core,Method.call,LedgerVM.Source.method,blocks,
      LedgerVM.Source.fall,WordVM.Reader.finish,LedgerVM.Source.circuit,List.map_map]
   have agree (a : Input) :
        columns a (p.returns.map Expr.ref) = collect a (p.returns.map Term.var) := by
       rw [←replies,List.map_map]
       rfl
   simp only [agree]
   rfl
def Method.action (l : Layout) (p : Method) (ro : Bool) (args : Input)
    (state : Store Word) : Behavior :=
   let ctx := LedgerVM.Source.Scope.mk l p.args.length ro
   let locals := LedgerVM.Source.slots l p.args.length args state
   p.body.run ctx (fun s w =>
        LedgerVM.Source.reply w (columns s (p.returns.map Expr.ref))) locals state

def Method.label (p : Method) : Twin.Tag :=
   Two.tag (WordVM.Reader.raw p.name ++ [40] ++
       List.intercalate [44] (p.args.map (fun x => WordVM.Reader.raw (WordVM.Reader.word (abiName x)))) ++ [41])

def Method.port (l : Layout) (p : Method) : Port :=
   ⟨p.label,fun xs => xs.length = p.args.length ∧ accepts (values xs) 0 p.args = true,
      p.action l⟩

theorem ports (l : Layout) (p : Method) : p.core.port l = p.port l := by
   have agree (a : Input) :
        columns a (p.returns.map Expr.ref) = collect a (p.returns.map Term.var) := by
       rw [←replies,List.map_map];rfl
   have act : LedgerVM.Source.method l p.core.decl = p.action l := by
      funext ro a s
      simp only [Method.action,LedgerVM.Source.method,Method.core,blocks,
         LedgerVM.Source.fall,WordVM.Reader.finish,LedgerVM.Source.circuit,List.map_map,agree]
      rfl
   rw [Entry.port,act];rfl

structure Contract where
   layout : Layout
   methods : List Method

def Contract.core (p : Contract) : File :=
   ⟨p.layout,p.methods.map Method.core⟩

def search (l : Layout) (e : Env) (s : Store Word) : List Method → Behavior
   | [] => .failure []
   | p::ps => if e.input.take 4 = p.label.bytes
      then p.call l e s else search l e s ps

def Contract.model (p : Contract) : Model :=
   ⟨p.layout,p.methods.map (Method.port p.layout), fun e s =>
       if e.input.length < 4 then .failure [] else search p.layout e s p.methods⟩

theorem erasedCalls (l : Layout) (ps : List Method) (e : Env) (s : Store Word) :
   look l e s (ps.map Method.core) = search l e s ps := by
   induction ps with
   | nil => rfl
   | cons p ps ih =>
      rw [List.map_cons,look,search,calls,ih];rfl

theorem erase (p : Contract) : describe p.core.layout p.core.entries = p.model := by
   simp only [Contract.core,Contract.model,describe,List.map_map,Function.comp_def,ports]
   congr 1
   funext e s
   rw [mean,erasedCalls]
/-- An independently specified contract may also use the preceding
    word grammar. No optimizer proposal participates in that decision. -/
inductive Program where
   | typed (p : Contract)
   | base (p : File)

def Program.model : Program → Model
    | .typed p => p.model
    | .base p => describe p.layout p.entries

def Program.core : Program → File
    | .typed p => p.core
    | .base p => p

theorem commutes (p : Program) : describe p.core.layout p.core.entries = p.model := by
    cases p with
    | typed c => exact erase c
    | base => rfl

abbrev Parser := Bytes → Option Program
def source (parse : Parser) : Front Program := ⟨parse,Program.model⟩
def lowered (parse : Parser) (s : Bytes) := (parse s).map Program.core

theorem reads (parse : Parser) :
   (language (lowered parse)).read = (source parse).read := by
   funext s
   simp only [Front.read,source,lowered,language,Option.map_map,Function.comp_def,commutes]

def build (parse : Parser) : Circuit (source parse) where
   tree p := plan p.core
   admissible p := eligible p.core.layout p.core.entries
   proof p good := by
      have h := (fast (lowered parse)).proof p.core good
      simp only [source]
      simp only [language,commutes] at h
      exact h

theorem compiler (parse : Parser) : Guarantee (build parse) := every _

theorem checkImage (parse : Parser) (m : Image) (n j : Nat)
    (ok : assess (lowered parse) m n j = true) :
    Preserves (source parse).read m := by
   rw [←reads]
   exact correctOffer ok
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

/-! Delayed integer literals. A literal stays mathematical until the
    typed peer or the destination fixes the operation's width. Do not
    give an integer expression the width of its *return* type. -/

structure Slot where
   name : Text
   index : Nat
   ty : ScalarType
   deriving Repr

abbrev Locals := List Slot

def named (s : Locals) (x : Text) : Option Slot :=
   s.find? fun v => v.name == x && !x.isEmpty

def bindOne (s : Locals) (p : Param) : Option Locals := do
   guard (p.name.isEmpty || (identifier p.name && (scalar p.name).isNone && (named s p.name).isNone))
   return ⟨p.name,s.length,p.ty⟩::s

def start (s : Locals) (ps : List Param) : Option Locals :=
    ps.foldlM bindOne s

inductive Value where
   | literal (k : Int) (hexDigits : Nat := 0)
   | term (label : ScalarType) (tree : Expr)
   deriving Repr

def bound (t : ScalarType) (k : Int) (len : Nat) : Option Word := do
   match t with
   | .uint n =>
      guard (0 ≤ k && k < (modulus n:Int))
      return Series.w k.toNat
   | .sint n =>
      guard (fitsInt n k)
      return BitVec.ofInt 256 k
   | .bytes n =>
      guard (k = 0 || (len == 2*(n.val+1) && 0 < k && k < (modulus n:Int)))
      return leftBytes n (Series.w k.toNat)
   | .addr =>
      guard (0 ≤ k && k < (2:Int)^160)
      return Series.w k.toNat
   | .bit => none

def wider (left right : ScalarType) : Bool :=
   match left,right with
   | .uint i,.sint j => i < j
   | _,_ => decide (widens left right)

theorem unsignedPromotion (i j : Size) (lt : i < j) (v : Word)
     (valid : canonical (.uint i) v) : canonical (.sint j) v := by
    have h : bits i ≤ bits j - 1 := by
      change i.val < j.val at lt
      unfold bits;omega
    exact Or.inl (Nat.lt_of_lt_of_le valid (Nat.pow_le_pow_right (by decide) h))

theorem promotion {i j : ScalarType} {v : Word} (ok : wider i j = true)
     (valid : canonical i v) : canonical j v := by
   unfold wider at ok
   split at ok
   next n m => exact unsignedPromotion _ _ (of_decide_eq_true ok) _ valid
   exact preservesEncoding (of_decide_eq_true ok) valid

def fit (to : ScalarType) : Value → Option Expr
   | .literal k len => do
      if to == .addr then none else return .lit (← bound to k len)
   | .term t x => if wider t to then some x else none

def literal (n : Nat) (token : Text) : Value :=
   .literal n (if starts [48,120] token then token.length-2 else 0)

def atomOf (s : Locals) (tok : Text) : Option Value := do
    if tok == word "true" then return .term .bit (.lit 1)
    if tok == word "false" then return .term .bit (.lit 0)
    if let some n := nat? tok then return literal n tok
    let p ← named s tok
    return .term p.ty (.ref p.index)

def resolve (x y : Value) : Option (ScalarType × Expr × Expr) := do
   match x,y with
   | .term i l,.term j r =>
       if wider i j then return (j,l,r)
       if wider j i then return (i,l,r)
       none
   | .term i l,_ => return (i,l,← fit i y)
   | _,.term j r => return (j,← fit j x,r)
   | _,_ => none

def limitOf (t : ScalarType) (high : Bool) : Option Word :=
    match t with
    | .uint n => some (if high then lowMask (bits n) else 0)
    | .sint n => some (if high then Series.w (half n - 1) else -(Series.w (half n)))
    | _ => none

theorem extremes :
   limitOf (.sint 0) false = some (-128) ∧ limitOf (.sint 0) true = some 127 ∧
   (bound (.sint 0) (-128) 0).isSome ∧ (bound (.sint 0) 128 0).isNone ∧
   (bound (.uint 0) 256 0).isNone ∧ (bound (.uint 0) 255 0).isSome ∧
   (bound (.bytes 1) 3 4).isSome ∧ (bound (.bytes 1) 3 2).isNone := by
   decide +kernel
theorem castSmall (t : ScalarType) (k : Int) (len : Nat) (v : Word)
    (ok : bound t k len = some v) : canonical t v := by
   cases t <;> simp only [bound,guard,Option.bind_eq_bind,Option.pure_def] at ok
   all_goals try contradiction
   all_goals split at ok
   all_goals try contradiction
   all_goals
     simp only [Option.bind_some] at ok
     cases ok
   · rename_i n h
     simp only [Bool.and_eq_true,decide_eq_true_eq] at h
     have := fits n
     change (Series.w k.toNat).toNat < modulus n
     rw [natWord _ (by omega)];omega
   · rename_i n h
     rw [canonical,signedRange,exactWord n k h]
     exact h
   · rename_i n h
     rw [canonical,leftBytes,padValue,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.sub_le _ _)),Nat.mul_mod_left]
   · rename_i h
     simp only [Bool.and_eq_true,decide_eq_true_eq] at h
     rw [canonical,natWord _ (by omega)];omega
def explicit (to : ScalarType) : Value → Option Value
   | .literal k len => do return .term to (.lit (← bound to k len))
   | .term t x => do
       let change : Option Expr := match t,to with
         | .uint _, .uint _ | .sint _,.sint _ | .bytes _,.bytes _ => some (.unary (.cast to) x)
         | .uint i,.sint j | .sint i,.uint j =>
            if i == j then some (.unary (.cast to) x) else none
         | .uint i,.bytes j | .sint i,.bytes j =>
            if i == j then some (.unary (.pack i) x) else none
         | .bytes i,.uint j | .bytes i,.sint j =>
            if i == j then some (.unary (.cast to) (.unary (.unpack i) x)) else none
         | .uint i,.addr | .addr,.uint i =>
            if i == 19 then some (Expr.unary (.cast to) x) else none
         | .bytes i,.addr => if i == 19 then some (.unary (.unpack i) x) else none
         | .addr,.bytes i => if i == 19 then some (.unary (.pack i) x) else none
         | .bit,.bit | .addr,.addr => some x
         | _,_ => none
       return .term to (← change)

theorem castHigh :
  explicit (.sint 1) (.term (.uint 0) (.ref 0)) = none ∧
  explicit (.uint 0) (.literal 256) = none ∧
  explicit (.addr) (.term (.bytes 18) (.ref 0)) = none ∧
  (explicit (.bytes 19) (.term .addr (.ref 1))).isSome ∧
  (explicit (.sint 1) (.term (.uint 1) (.ref 0))).isSome := by
   decide +kernel
end Width
end Language
end LedgerVM

end
