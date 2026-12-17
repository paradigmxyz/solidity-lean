import VerifiedCompiler.Source.Tokens

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 5600000
set_option maxRecDepth 17000

open Compact

open Source (ascii)
namespace Reader

/-! A precedence-climbing parser. Left association is visible in trap
    order as well as in results. The conditional is right associative. -/
def eat (tok : Text) : Tokens → Option Tokens
  | x::xs => if x == tok then some xs else none
  | _ => none

def cast (ty : Ty) (x : Typed) : Option Typed := do
  guard (assignable ty x.ty)
  return ⟨x.term,ty⟩

def boundOf (name field : Text) : Option Typed := do
  guard (typename name == some .uint)
  if field == word "max" then return ⟨.lit full,.uint⟩
  if field == word "min" then return ⟨.lit 0,.uint⟩
  none

mutual
def expr (s : Scope) (wrap : Bool) : Nat → Nat → Tokens → Option (Typed × Tokens)
  | 0,_,_ => none
  | n+1,level,xs => do
    let (x,rest) ← primary s wrap n xs
    more s wrap n level x rest

def primary (s : Scope) (wrap : Bool) : Nat → Tokens → Option (Typed × Tokens)
  | 0,_ => none
  | _+1,[] => none
  | n+1,[40]::xs => do
    let (v,rest) ← expr s wrap n 1 xs
    return (v,← eat [41] rest)
  | n+1,x::[40]::xs => do
    if x == [33] || x == [126] then
      let (v,rest) ← primary s wrap n ([40]::xs)
      return (← prefixOp x v,rest)
    if x == word "type" then
      let y::[41]::[46]::field::rest := xs | none
      return (← boundOf y field,rest)
    let (v,rest) ← expr s wrap n 1 xs
    if x == word "addmod" || x == word "mulmod" then
      let (b,t) ← expr s wrap n 1 (← eat [44] rest)
      let (m,h) ← expr s wrap n 1 (← eat [44] t)
      let op := if x == word "addmod" then Triple.addmod else Triple.mulmod
      return (← modular op v b m,← eat [41] h)
    let ty ← typename x
    return (← cast ty v,← eat [41] rest)
  | n+1,x::xs => do
    if x == [33] || x == [126] then
      let (v,rest) ← primary s wrap n xs
      return (← prefixOp x v,rest)
    return (← atom s x,xs)

def more (s : Scope) (wrap : Bool) : Nat → Nat → Typed → Tokens → Option (Typed × Tokens)
  | 0,_,_,_ => none
  | _+1,_,v,[] => some (v,[])
  | n+1,level,v,op::xs => do
    let p := precedence op
    if p < level then return (v,op::xs)
    if op == [63] then
      let (b,t) ← expr s wrap n 1 xs
      let (c,u) ← expr s wrap n 1 (← eat [58] t)
      return (← cond v b c, u)
    let (rhs,rest) ← expr s wrap n (p+1) xs
    more s wrap n level (← infixOp wrap v rhs op) rest
end

def expression (s : Scope) (wrap : Bool) (ts : Tokens) := expr s wrap (4*ts.length+16) 1 ts

def term? (s : Scope) (wrap : Bool) (file : List Byte) : Option Term := do
  let (v,[]) ← expression s wrap (← lex file) | none
  return v.term

def closed (file : List Byte) : Option (Option Word) := do
  let v ← term? [] false file
  match v.eval (fun _ => 0) with
  | .ok x => return some x
  | .error _ => return none

theorem precedenceTests :
    closed (ascii "uint(3)*4+5<<1") = some (some 34) ∧
    closed (ascii "uint(7)-2-3") = some (some 2) ∧
    closed (ascii "uint(1) < uint(2) ? uint(3) : uint(2)/0") = some (some 3) ∧
    closed (ascii "type(uint256).max + 1") = some none ∧
    closed (ascii "3/2*2") = none ∧
    closed (ascii "uint(0x80) >> 2 ** 3") = none ∧
    closed (ascii "false && uint(1)/0 == 3") = some (some 0) ∧
    closed (ascii "!(uint(2)==4)") = some (some 1) ∧
    closed (ascii "uint(12) trailing") = none ∧
    closed (ascii "mulmod(type(uint).max, uint(2), uint(7))") =
      some (some (Series.w ((full.toNat * 2)%7))) := by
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

/-! The reader keeps sequential commands, lexical scopes, early returns
    and bounded iteration separate from the continuation tree used for
    compilation. A return never falls through to a later check or write. -/
inductive Stmt where
  | skip
  | store (i : Nat) (e : Term)
  | assertThat (e : Term)
  | leave (values : List Term)
  | seq (a b : Stmt)
  | cond (e : Term) (t f : Stmt)

namespace Stmt

/-- A continuation receives the new store only on fallthrough. -/
def run : Stmt → (Input → Reply) → Input → Reply
  | .skip,k,s => k s
  | .store i e,k,s => do k (record s i (← e.eval s))
  | .assertThat e,k,s => do
      let x ← e.eval s
      if x = 0 then .error 1 else k s
  | .leave es,_,s => collect s es
  | .seq a b,k,s => a.run (b.run k) s
  | .cond e t f,k,s => do
      let x ← e.eval s
      if x = 0 then f.run k s else t.run k s

def lower : Stmt → Body → Body
  | .skip,k => k
  | .store i v,k => .write i v k
  | .assertThat e,k => .check e k
  | .leave es,_ => .give es
  | .seq a b,k => a.lower (b.lower k)
  | .cond e t f,k => .branch e (t.lower k) (f.lower k)

theorem correct (b : Stmt) (rest : Body) (s : Input) :
    (b.lower rest).eval s = b.run (fun z => rest.eval z) s := by
  induction b generalizing rest s with
  | seq a b ih it =>
    rw [lower,run,ih]
    have next : (fun z => (b.lower rest).eval z) = b.run (fun z => rest.eval z) :=
      funext (it rest)
    rw [next]
  | cond e t f it ie => simp only [lower,run,Body.eval,it,ie]
  | _ => rfl

def writes (k : Nat) : Stmt → Bool
 | .store i _ => k == i
 | .seq a b | .cond _ a b => a.writes k || b.writes k
 | _ => false

def iteration (i : Nat) (b : Stmt) : Stmt :=
  seq b (.store i (.pair false .add (.var i) (.lit 1)))

def times (b : Stmt) : Nat → Stmt
 | 0 => skip
 | n+1 => .seq b (times b n)

def forCount (i count : Nat) (b : Stmt) : Stmt :=
  .seq (.store i (.lit 0)) (times (iteration i b) count)

def repeatRun (b : Stmt) (k : Input → Reply) : Nat → Input → Reply
 | 0,s => k s
 | n+1,s => b.run (repeatRun b k n) s

theorem repeated (b : Stmt) (k : Input → Reply) (n : Nat) :
    (times b n).run k = repeatRun b k n := by
  induction n with
  | zero => rfl
  | succ n ih => funext s;rw [times,run,ih,repeatRun]

theorem stable {i : Nat} {b : Stmt} (h : b.writes i = false)
    (k : Input → Reply) (s : Input) :
    b.run k s = b.run (fun z => if z i = s i then k z else .error 0) s := by
  induction b generalizing s k with
  | skip => simp [run]
  | leave => rfl
  | store j e =>
    simp only [writes,beq_eq_false_iff_ne] at h
    simp [run,record,Ne.symm h]
  | assertThat e => simp [run]
  | cond e b c ib ic =>
    simp only [writes,Bool.or_eq_false_iff] at h
    rw [run,run]
    rw [←ib h.1 k s,←ic h.2 k s]
  | seq b c ib ic =>
    simp only [writes,Bool.or_eq_false_iff] at h
    rw [run,run,ib h.1 (c.run k) s,ib h.1 (c.run _) s]
    apply congrArg (fun z => b.run z s)
    funext a
    by_cases same : a i = s i
    · rw [ite_eq_left same,ite_eq_left same,ic h.2 k a]
      simp only [same]
    simp [same]

/-- Explicit for-loop execution, checking the guard even at the
    final iteration. Exhausting the semantic bound while the guard
    still holds produces an error. This case cannot occur for a
    statically bounded loop with a protected index. -/
def drive (i count : Nat) (b : Stmt) (k : Input → Reply) : Nat → Input → Reply
  | 0,s => if (s i).toNat < count then .error 0 else k s
  | n+1,s =>
    if (s i).toNat < count then b.run (fun q => do
      let j ← UIntOp.apply false .add (q i) 1
      drive i count b k n (record q i j)) s
    else k s

theorem inc (x : Word) (safe : x.toNat+1 < limit) :
    UIntOp.apply false .add x 1 = .ok (x+1) ∧ (x+1).toNat = x.toNat+1 := by
  have lt : ¬carryAdd x 1 := Nat.not_le.mpr safe
  refine ⟨?_,sumExact x 1 lt⟩
  simp only [UIntOp.apply,UIntOp.issue,lt,↓reduceIte]
  rfl

theorem loopCount (i count : Nat) (b : Stmt) (k : Input → Reply)
    (fresh : b.writes i = false) (small : count < limit) (s : Input) (n : Nat)
    (balance : (s i).toNat+n = count) :
    repeatRun (iteration i b) k n s = drive i count b k n s := by
  induction n generalizing s with
  | zero =>
    rw [repeatRun,drive,ite_eq_right (by omega)]
  | succ n ih =>
    rw [repeatRun,drive,ite_eq_left (by omega),iteration,run]
    conv => lhs; rw [stable fresh _ s]
    conv => rhs; rw [stable fresh _ s]
    apply congrArg (fun tail => b.run tail s)
    funext q
    by_cases same : q i = s i
    · rw [ite_eq_left same,ite_eq_left same]
      obtain ⟨safe,j⟩ := inc (q i) (by rw [same];omega)
      simp only [run,Term.eval,Bind.bind,Except.bind,safe]
      apply ih
      simp only [record,ite_true]
      rw [j,same]
      omega
    simp [same]

theorem counted (i count : Nat) (b : Stmt) (k : Input → Reply)
    (fresh : b.writes i = false) (small : count < limit) (s : Input) :
    (forCount i count b).run k s = drive i count b k count (record s i 0) := by
  rw [forCount,run,repeated]
  exact loopCount i count b k fresh small (record s i 0) count (by simp [record])

end Stmt
end Reader
end WordVM

end
