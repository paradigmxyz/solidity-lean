import VerifiedCompiler.Codegen.Limits

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Symbolic evaluation of effects versus a short-circuiting source
    semantics. All error paths actually return, with the same code. -/
open Signal

structure Checked where
  flag : Signal
  val : Signal

inductive Single where
  | inv | complement | truth | bit (mask : Word)
  deriving Repr

namespace Single
def apply (x : Word) : Single → Word
  | .inv => ~~~x
  | .complement => flagWord (x=0)
  | .truth => flagWord (x≠0)
  | .bit mask => x &&& mask

def build (s : Signal) : Single → Signal
  | .inv => unary .inv s
  | .complement => no s
  | .truth => yes s
  | .bit mask => binary .band s (literal mask)

theorem correct (a : Input) (s : Signal) (k : Single) :
    (k.build s).eval a = k.apply (s.eval a) := by
  cases k with
  | complement => exact negative a _
  | truth => exact positive a _
  | _ => rfl
end Single

def runMod (op : Triple) (x y n : Word) : Scalar :=
  if n = 0 then .error 0x12 else
  .ok (Series.w (match op with
      | .addmod => (x.toNat+y.toNat)%n.toNat
      | .mulmod => (x.toNat*y.toNat)%n.toNat))

namespace Checked
variable (a : Input) (x y z : Checked)
def pureVal (x : Signal) : Checked := ⟨zero,x⟩
def atCall : Scalar := decode (x.flag.eval a) (x.val.eval a)
def map (op : Single) : Checked := ⟨x.flag,op.build x.val⟩
def join (wrap : Bool) (op : UIntOp) : Checked :=
  ⟨first x.flag (first y.flag (op.trap wrap x.val y.val)),op.lower x.val y.val⟩
def test : Checked :=
  ⟨first x.flag (select x.val y.flag z.flag),select x.val y.val z.val⟩
def modal (op : Triple) : Checked :=
  ⟨first x.flag (first y.flag (first z.flag (withFlag (no z.val) 0x12))),triple op x.val y.val z.val⟩

@[simp] theorem pureLaw (u : Signal) : (pureVal u).atCall a = .ok (u.eval a) := rfl

theorem mapLaw (op : Single) :
    (x.map op).atCall a = (do pure (op.apply (← x.atCall a))) := by
  simp only [atCall,map,Single.correct,decode]
  split <;> rfl

theorem joinLaw (w : Bool) (op : UIntOp) :
    (x.join y w op).atCall a = (do op.apply w (← x.atCall a) (← y.atCall a)) := by
  simp only [atCall,join,prefer,UIntOp.checked,UIntOp.lowered]
  by_cases h : x.flag.eval a = 0
  · rw [ite_eq_left h]
    by_cases k : y.flag.eval a = 0
    · rw [ite_eq_left k,h,k];rfl
    · simp only [decode,ite_eq_right k,h,ite_true];rfl
  · simp only [decode,ite_eq_right h];rfl

theorem testLaw :
    (x.test y z).atCall a = (do
      let c ← x.atCall a
      if c = 0 then z.atCall a else y.atCall a) := by
  simp only [atCall,test,prefer,selects]
  by_cases h : x.flag.eval a = 0
  · rw [h];simp only [ite_true]
    change _ = if x.val.eval a = 0 then _ else _
    split <;> rfl
  · simp only [decode,ite_eq_right h];rfl

theorem modLaw (op : Triple) :
    (x.modal y z op).atCall a = (do runMod op (← x.atCall a) (← y.atCall a) (← z.atCall a)) := by
  have v : (withFlag (no z.val) 0x12).eval a =
      if z.val.eval a = 0 then 0x12 else 0 := timesCode (negative a _) _
  simp only [atCall,modal,prefer,v]
  by_cases h : x.flag.eval a = 0
  · rw [ite_eq_left h,h]
    by_cases i : y.flag.eval a = 0
    · rw [ite_eq_left i,i]
      by_cases j : z.flag.eval a = 0
      · rw [ite_eq_left j,j]
        change decode _ _ = runMod op (x.val.eval a) (y.val.eval a) (z.val.eval a)
        unfold runMod
        split
        · rfl
        · rename_i nz
          have ok : ((triple op x.val y.val z.val).eval a).toNat =
             match op with
             | .addmod => ((x.val.eval a).toNat + (y.val.eval a).toNat) % (z.val.eval a).toNat
             | .mulmod => ((x.val.eval a).toNat * (y.val.eval a).toNat) % (z.val.eval a).toNat := by
            cases op with
            | addmod => exact ternarySum _ _ _ nz
            | mulmod => exact ternaryProd _ _ _ nz
          rw [←ok];simp [decode,Series.w]
      · simp only [decode,ite_eq_right j,ite_true];rfl
    · simp only [decode,ite_eq_right i,ite_true];rfl
  · simp only [decode,ite_eq_right h];rfl

end Checked
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Sequential Solidity source core, after lexical resolution.
    An expression has no side effects except that it may fail.
    Branches are lazy, in contrast to the eventual machine arithmetic.
    Evaluation order for simultaneously failing operands: left to right. -/

inductive Term where
  | lit (v : Word)
  | var (v : Nat)
  | single (op : Single) (x : Term)
  | pair (wrap : Bool) (op : UIntOp) (x y : Term)
  | ternary (op : Triple) (x y n : Term)
  | choose (c yes no : Term)

abbrev Symbols := Nat → Signal
def instantiate (a : Input) (s : Symbols) : Input := fun i => (s i).eval a
def record (s : Nat → α) (k : Nat) (x : α) := fun i => if k=i then x else s i

theorem insert (a : Input) (s : Symbols) (k : Nat) (x : Signal) :
    instantiate a (record s k x) = record (instantiate a s) k (x.eval a) := by
  funext i; unfold instantiate record
  split <;> rfl

namespace Term
def eval (s : Input) : Term → Scalar
  | .lit v => .ok v
  | .var k => .ok (s k)
  | .single op x => do pure (op.apply (← x.eval s))
  | .pair w op x y => do op.apply w (← x.eval s) (← y.eval s)
  | .ternary op x y n => do runMod op (← x.eval s) (← y.eval s) (← n.eval s)
  | .choose c t e => do
    let v ← c.eval s
    if v = 0 then e.eval s else t.eval s

def lower (s : Symbols) : Term → Checked
  | .lit v => .pureVal (.literal v)
  | .var i => .pureVal (s i)
  | .single op x => (x.lower s).map op
  | .pair w op x y => (x.lower s).join (y.lower s) w op
  | .ternary op x y n => (x.lower s).modal (y.lower s) (n.lower s) op
  | .choose c t e => (c.lower s).test (t.lower s) (e.lower s)

theorem correct (a : Input) (s : Symbols) (e : Term) :
    (e.lower s).atCall a = e.eval (instantiate a s) := by
  induction e <;>
    simp only [lower,eval,Checked.mapLaw,Checked.joinLaw,Checked.modLaw,Checked.testLaw,
       Checked.pureLaw,Signal.eval,instantiate, *]

/-- Both boolean connectives short-circuit even when the unused side
    would have caused a panic. Type checking requires boolean operands. -/
def andThen (x y : Term) := choose x y (.lit 0)
def orElse (x y : Term) := choose x (.lit 1) y

theorem skipAnd {a : Input} {s : Symbols} (x y : Term)
    (h : x.eval (instantiate a s) = .ok 0) :
    ((andThen x y).lower s).atCall a = .ok 0 := by
  rw [correct,andThen,eval,h];rfl

theorem skipOr {a : Input} {s : Symbols} (x y : Term)
    (h : x.eval (instantiate a s) = .ok 1) :
    ((orElse x y).lower s).atCall a = .ok 1 := by
  rw [correct,orElse,eval,h];rfl

end Term

def pushAnswer (head : Scalar) (tail : Unit → Reply) : Reply := do
  let v ← head
  return v :: (← tail ())

def collect (s : Input) : List Term → Reply
 | [] => .ok []
 | e::es => pushAnswer (e.eval s) (fun _ => collect s es)

def capture (s : Symbols) : List Term → Clause
 | [] => ⟨Signal.zero,[]⟩
 | e::es =>
   let u := e.lower s
   let rest := capture s es
   ⟨Signal.first u.flag rest.reason, u.val::rest.values⟩

theorem tuple (a : Input) (s : Symbols) (es : List Term) :
    (capture s es).denote a = collect (instantiate a s) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [collect,←Term.correct,←ih,capture]
    simp only [Clause.denote,Signal.prefer,Checked.atCall,decode]
    by_cases h : (e.lower s).flag.eval a = 0
    · simp only [h,ite_true]
      split <;> rfl
    · simp only [h,ite_false];rfl

@[simp] theorem captureSize (s : Symbols) (es : List Term) :
    (capture s es).values.length = es.length := by
  induction es <;> simp [capture, *]

end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Merge two result blocks without evaluating unselected source arms.
    Shape is checked for every return path, including a reverting one. -/
open Signal
namespace Clause
def after (x : Checked) (b : Clause) : Clause :=
  ⟨Signal.first x.flag b.reason,b.values⟩

def pick (k : Signal) (t e : Clause) : Clause :=
  ⟨select k t.reason e.reason,List.zipWith (select k) t.values e.values⟩

theorem pickValues (a : Input) (k : Signal) (x y : List Signal)
    (h : x.length = y.length) :
    outputs a (List.zipWith (select k) x y) =
      if k.eval a = 0 then outputs a y else outputs a x := by
  induction x generalizing y with
  | nil =>
    obtain rfl : y = [] := List.eq_nil_of_length_eq_zero h.symm
    simp [outputs]
  | cons b bs ih =>
    cases y with
    | nil => simp at h
    | cons c cs =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at h
      have tail := ih cs h
      simp only [outputs,List.zipWith_cons_cons,List.map_cons,selects] at tail ⊢
      rw [tail]
      split <;> rfl

theorem picked (a : Input) (k : Signal) (t e : Clause)
    (h : t.values.length = e.values.length) :
    (pick k t e).denote a = if k.eval a = 0 then e.denote a else t.denote a := by
  simp only [denote,pick,selects,pickValues a k _ _ h]
  split <;> rfl

theorem priority (a : Input) (x : Checked) (b : Clause) :
    (after x b).denote a = (do
       let _ ← x.atCall a
       b.denote a) := by
  simp only [denote,after,prefer,Checked.atCall,decode]
  by_cases h : x.flag.eval a = 0 <;> simp only [h,↓reduceIte] <;> rfl

theorem selected (a : Input) (x : Checked) (t e : Clause)
    (h : t.values.length = e.values.length) :
    (after x (pick x.val t e)).denote a = (do
        let v ← x.atCall a
        if v = 0 then e.denote a else t.denote a) := by
  simp only [priority,picked a _ _ _ h,Checked.atCall,decode]
  split <;> rfl
end Clause

/-- A body is a tree of statements with early returns. A binding
    associates the l-value with the result of a checked expression,
    never merely its raw bits. The discarded case includes assertions. -/
inductive Body where
  | give (es : List Term)
  | write (i : Nat) (e : Term) (tail : Body)
  | check (e : Term) (tail : Body)
  | branch (e : Term) (yes no : Body)

namespace Body
def eval (s : Input) : Body → Reply
  | .give es => collect s es
  | .write i e tail => do
    let v ← e.eval s
    tail.eval (record s i v)
  | .check e tail => do
    let v ← e.eval s
    if v = 0 then .error 1 else tail.eval s
  | .branch e t f => do
    let v ← e.eval s
    if v = 0 then f.eval s else t.eval s

def lower (s : Symbols) : Body → Clause
  | .give es => capture s es
  | .write i e tail =>
    let u := e.lower s
    Clause.after u (tail.lower (record s i u.val))
  | .check e tail =>
    let u := e.lower s
    Clause.after u (Clause.after ⟨no u.val,zero⟩ (tail.lower s))
  | .branch e t f =>
    let u := e.lower s
    Clause.after u (Clause.pick u.val (t.lower s) (f.lower s))

def shape (n : Nat) : Body → Bool
 | .give es => es.length == n
 | .write _ _ tail | .check _ tail => tail.shape n
 | .branch _ t f => t.shape n && f.shape n

theorem arity (s : Symbols) {b : Body} {n : Nat} (h : b.shape n = true) :
    (b.lower s).values.length = n := by
  induction b generalizing s with
  | give es => simpa [shape,lower] using h
  | write i e tail ih => exact ih _ h
  | check e tail ih => exact ih _ h
  | branch e t f it ip =>
    simp only [shape,Bool.and_eq_true] at h
    simp only [lower,Clause.after,Clause.pick,List.length_zipWith,it s h.1,ip s h.2,Nat.min_self]

theorem simulation (a : Input) (s : Symbols) {b : Body} {n : Nat} (h : b.shape n = true) :
    (b.lower s).denote a = b.eval (instantiate a s) := by
  induction b generalizing s with
  | give es => exact tuple _ _ _
  | write i e tail ih =>
    simp only [lower,eval,Clause.priority,ih _ h,insert,←Term.correct]
    unfold Checked.atCall decode
    split <;> rfl
  | check e tail ih =>
    simp only [lower,eval,Clause.priority,ih s h,←Term.correct]
    simp only [Checked.atCall,decode,negative,flagWord]
    by_cases k : (e.lower s).flag.eval a = 0
    · simp only [k,ite_true]
      by_cases test : (e.lower s).val.eval a = 0
      · rw [test];rfl
      · simp only [test,↓reduceIte,Bind.bind,Except.bind]
    · simp only [k,ite_false];rfl
  | branch e t f it ip =>
    simp only [shape,Bool.and_eq_true] at h
    simp only [lower,eval,Clause.selected a _ _ _ ((arity s h.1).trans (arity s h.2).symm),
      Term.correct,it s h.1,ip s h.2]

end Body
end WordVM

end
