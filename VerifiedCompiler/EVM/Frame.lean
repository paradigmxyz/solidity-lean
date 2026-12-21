import VerifiedCompiler.EVM.Calls

set_option Elab.async false

section

/-! A symbolic stack interpreter indexed by the actual bytes, not by
compiler value IDs. A trace can only contain straight-line, public-cost
opcodes. Addresses are checked, and stores must fill the result in order.
Memory content and expansion are proved separately. -/
namespace Tape
open SolarTV SolarTV.EVM.State StepVC EvmRules
set_option maxRecDepth 18000
set_option maxHeartbeats 2700000

inductive Cmd where
  | push (x : Word)
  | load (arg : Nat)
  | calc (k : Bin)
  | left
  | dup (index : Fin 16)
  | swap (index : Fin 16)
  | drop
  | save
  deriving Repr

def octet : Bin → Byte
 | .add => 0x01
 | .mul => 0x02
 | .sub => 0x03
 | .bor => 0x17
 | .shr => 0x1c

def Cmd.emit : Cmd → List Byte
 | .push x => Compact.emit x
 | .load _ => [0x35]
 | .calc op => [octet op]
 | .left => [0x1b]
 | .dup n => [BitVec.ofNat 8 (128+n.val)]
 | .swap n => [BitVec.ofNat 8 (144+n.val)]
 | .drop => [0x50]
 | .save => [0x52]

structure State where
  stack : List Exp
  out : List Exp
  deriving Repr

def imm (x : Word) := Exp.fixed (.const x)
def initial (key : Word) : State := ⟨[imm key],[]⟩
def fee (base written : Nat) : Cmd → Nat
 | .save => 3 + (memoryCost (base+written+1) -
      memoryCost (if written = 0 then 0 else base+written))
 | .push x => Compact.pushedPrice x
 | .calc .mul => 5
 | .drop => 2
 | _ => 3

def term (k : Bin) (top next : Exp) : Exp :=
  match k with
  | .shr => .bin .shr next top
  | _ => .bin k top next

def parameter (i : Nat) := 4+32*i
def literal? : Exp → Option Word
 | .fixed (.const x) => some x
 | _ => none

def advance (n base : Nat) (s : State) (c : Cmd) : Option State := do
  guard (s.stack.length < 1024)
  match c,s.stack with
  | .push x,t => return ⟨imm x::t,s.out⟩
  | .load i,x::t =>
    guard (i ≤ n ∧ parameter i < 2^256)
    guard (literal? x = some (Series.w (parameter i)))
    return ⟨.fixed (.arg i)::t,s.out⟩
  | .calc k,x::y::t => return ⟨term k x y::t,s.out⟩
  | .left,x::y::t =>
    let k ← literal? x
    guard (k.toNat < 256)
    return ⟨.bin .mul y (imm (BitVec.twoPow 256 k.toNat))::t,s.out⟩
  | .dup i,t => return ⟨(← t[i.val]?)::t,s.out⟩
  | .swap i,h::t => return ⟨(← t[i.val]?)::t.set i.val h,s.out⟩
  | .drop,_::t => return ⟨t,s.out⟩
  | .save,x::y::t =>
    guard (base + s.out.length < 2048)
    guard (literal? x = some (Series.w (32*(base+s.out.length))))
    return ⟨t,s.out++[y]⟩
  | _,_ => none

def stream (ops : List Cmd) := ops.flatMap Cmd.emit

structure Scan where
  finalState : State
  cost : Nat

def execute (n base : Nat) : List Cmd → State → Option Scan
 | [],s => some ⟨s,0⟩
 | c::cs,s => do
    let t ← advance n base s c
    let q ← execute n base cs t
    return ⟨q.finalState,fee base s.out.length c+q.cost⟩

def args (xs : List Byte) : Store := fun i => readWord xs (parameter i)
def expose (a : Store) (ts : List Exp) : List Word := ts.map (Exp.eval a a)
def result (a : Store) (ts : List Exp) := (expose a ts).flatMap wordBytes
def reserved (base : Nat) := List.replicate (32*base) (0 : Byte)
def memory (a : Store) (base : Nat) (ts : List Exp) : List Byte :=
  if ts.isEmpty then [] else reserved base ++ result a ts

end Tape

end

section

namespace Tape
open EvmRules SolarTV SolarTV.EVM.State StepVC
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable (a : Store) (base : Nat) (ys : List Exp)
def filled := reserved base ++ result a ys

def active (b n : Nat) := if n = 0 then 0 else b+n

@[simp] theorem resultLength : (result a ys).length = 32 * ys.length := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    change (wordBytes (x.eval a a) ++ result a xs).length = _
    rw [List.length_append,Execution.wordBytes_length,ih,List.length_cons]
    omega

theorem filledLength : (filled a base ys).length = 32*(base+ys.length) := by
  simp [filled,reserved,Nat.mul_add]

theorem memoryLength : (memory a base ys).length = 32*active base ys.length := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    rw [active,ite_eq_right (by simp)]
    exact filledLength _ _ _

theorem words : memoryWords (memory a base ys) = active base ys.length := by
  rw [memoryWords,memoryLength]
  omega

theorem required :
    requiredWords (memory a base ys) (32*(base+ys.length)) 32 = base+ys.length+1 := by
  rw [requiredWords,ite_eq_right (by decide),words]
  unfold active
  split <;> omega

theorem grow (ok : base+ys.length < 2048) :
    expand (memory a base ys) (32*(base+ys.length)) 32 =
    .ok (filled a base ys ++ List.replicate 32 0) := by
  rw [expand,required]
  simp only [show ¬32*(base+ys.length+1)>65536 by omega, ↓reduceIte]
  cases ys with
  | nil =>
    change Except.ok ([] ++ List.replicate (32*(base+0+1)-0) (0 : Byte)) = _
    simp only [filled,result,expose,List.map_nil,List.flatMap_nil,List.append_nil,List.nil_append,
      reserved,Nat.add_zero,Nat.sub_zero,List.replicate_append_replicate,Nat.mul_add,Nat.mul_one]
  | cons y ys =>
    rw [memoryLength,active,ite_eq_right (by simp)]
    rw [show 32*(base+(y::ys).length+1)-32*(base+(y::ys).length) = 32 by omega]
    rfl

theorem store (x : Exp) :
    writeBytes (filled a base ys ++ List.replicate 32 0) (32*(base+ys.length))
      (wordBytes (x.eval a a)) = memory a base (ys++[x]) := by
  have h := Series.tailCopy (filled a base ys) (List.replicate 32 0) (wordBytes (x.eval a a)) (by simp)
  rw [filledLength] at h
  rw [h]
  simp [memory,filled,result,expose,List.append_assoc]

theorem readFinal :
    readBytes (filled a base ys) (32*base) (32*ys.length) = result a ys := by
  apply List.ext_getElem
  · simp [readBytes]
  intro i hi hj
  have large : (reserved base).length ≤ 32*base+i := by simp [reserved]
  have index : (filled a base ys)[32*base+i]? = some ((result a ys)[i]) := by
    unfold filled
    rw [List.getElem?_append_right large]
    rw [show 32*base+i-(reserved base).length=i by simp [reserved]]
    exact List.getElem?_eq_getElem hj
  simp only [readBytes,List.getElem_map,List.getElem_range,index,Option.getD_some]

end Tape

end
