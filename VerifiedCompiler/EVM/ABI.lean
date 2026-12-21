import VerifiedCompiler.EVM.Stack

set_option Elab.async false

section

namespace Fibers.File
open EvmRules SolarTV SolarTV.EVM.State StepVC
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

abbrev Values := List Word

end Fibers.File

end

section

namespace Tape
open EvmRules SolarTV SolarTV.EVM.State StepVC
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

theorem sizeWords (xs : List Word) :
    (xs.flatMap wordBytes).length = 32*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,Execution.wordBytes_length,ih,List.length_cons]
    omega

theorem readMissing (xs : List Byte) (i : Nat) (hi : xs.length ≤ i) : readWord xs i = 0 := by
  have eq : readBytes xs i 32 = wordBytes 0 := by
    have zeros : wordBytes 0 = List.replicate 32 0 := by decide +kernel
    rw [zeros]
    refine List.ext_getElem (by simp [readBytes]) ?_
    intro k _ _
    simp only [Execution.readBytes,List.getElem_map,List.getElem_range,
      List.getElem?_eq_none (show xs.length ≤ i+k by omega),Option.getD_none,List.getElem_replicate]
  rw [Execution.readWord,eq,←BitVec.flattenList_eq_flattenListFast]
  exact Execution.flatten_wordBytes 0

theorem readOne (xs : List Word) (pre : List Byte) (i : Nat) :
   readWord (pre++xs.flatMap wordBytes) (pre.length+32*i) = xs[i]?.getD 0 := by
  induction xs generalizing pre i with
  | nil =>
     rw [List.flatMap_nil,List.append_nil,readMissing _ _ (by omega)]
     simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => exact Flex.afterPrefix pre x _ _ (by omega)
    | succ i =>
      rw [← List.append_assoc,List.getElem?_cons_succ,← ih (pre ++ wordBytes x) i]
      congr 1
      rw [List.length_append,Execution.wordBytes_length]
      omega

end Tape

end

section

namespace Grid
open StepVC EvmRules Fibers.File

open SolarTV SolarTV.EVM.State

theorem words_unique (x y : Values) (e : x.flatMap wordBytes = y.flatMap wordBytes) : x = y := by
  have l : 32*x.length = 32*y.length := by rw [←Tape.sizeWords,←Tape.sizeWords,e]
  apply List.ext_getElem (by omega)
  intro i hi hj
  have r := congrArg (fun d => Execution.readWord ([]++d) (([] : List Byte).length+32*i)) e
  rw [Tape.readOne,Tape.readOne,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at r
  exact r

end Grid

end

section

namespace LiteralData
open SolarTV SolarTV.EVM.State EvmRules Compact Tape
set_option maxHeartbeats 4200000
set_option maxRecDepth 35000

/-! Lossless framing of the input bytes, not a digest or a second
    parser. The byte count is explicit: final zero bytes survive. -/
abbrev Bytes := List Byte

structure Captured where
  n : Nat
  raw : Nat

def read : Nat → Nat → Bytes
  | 0,_ => []
  | n+1,w => BitVec.ofNat 8 w :: read n (w/256)

def number : Bytes → Nat
  | [] => 0
  | b::bs => b.toNat + 256 * number bs

def frame (bs : Bytes) : Captured := ⟨bs.length,number bs⟩
def Captured.bytes (c : Captured) : Bytes := read c.n c.raw

theorem recover (bs : Bytes) : (frame bs).bytes = bs := by
  change read bs.length (number bs) = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have short : b.toNat < 256 := b.isLt
    simp only [List.length_cons,number,read,List.cons.injEq]
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      change (b.toNat + 256*number bs) % 256 = _
      omega
    · rw [show (b.toNat + 256*number bs)/256 = number bs by omega,ih]

theorem unique (x y : Bytes) (eq : frame x = frame y) : x = y := by
  rw [←recover x,eq,recover]

end LiteralData

end

section

namespace Native
open SolarTV SolarTV.EVM.State EvmRules Compact StepVC
set_option maxHeartbeats 6900000
set_option maxRecDepth 35000

/-! The table only assumes the fees of actually executable instructions.
    Verify this extension on a concrete Osaka configuration. -/
open Gate

structure Tariff (c : Config) : Prop extends Tape.Tariff c where
  gt : available c 0x11 = opInfo 3 2 1
  isZero : available c 0x15 = opInfo 3 1 1

def price (n : Nat) : Opcode :=
   if n = 0x11 then opInfo 3 2 1
   else if n = 0x15 then opInfo 3 1 1
   else if 128 ≤ n ∧ n < 144 then opInfo 3 (n-128+1) (n-128+2)
   else if 144 ≤ n ∧ n < 160 then opInfo 3 (n-144+2) (n-144+2)
   else if n = 80 then opInfo 2 1 0
   else Series.price n

def osaka (root : Address) : Config :=
  {fork:=.osaka,root,opcodes:=(List.range 256).map price}

theorem priceAt (root : Address) (n : Nat) (hi : n < 256) :
    available (osaka root) n = price n := by
  simp [osaka,available,hi]

theorem inherited (root : Address) : Series.Tariff (osaka root) := by
  have active : ∀ n, 1 ≤ n → n ≤ 32 → available (osaka root) (0x5f+n) = opInfo 3 0 1 := by
    intro n lo hi
    rw [priceAt _ _ (by omega)]
    have h : ∀ i : Fin 32, price (0x5f+(i.val+1))=opInfo 3 0 1 := by decide +kernel
    simpa [Nat.sub_add_cancel lo] using h ⟨n-1,by omega⟩
  have book : Book (osaka root) := by
    refine ⟨rfl,?_,active,?_,?_,?_,?_,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  have tab : Deposit.Table (osaka root) := by
    refine ⟨book,?_⟩
    intro t
    cases t with
    | false => exact ⟨5000,priceAt root 0x55 (by decide)⟩
    | true => exact ⟨100,priceAt root 0x5d (by decide)⟩
  have plus : Plus (osaka root) := ⟨tab,priceAt root 0x80 (by decide)⟩
  have gets : ∀ t, ∃ cost, available (osaka root) (Gate.load t).toNat = opInfo cost 1 1 := by
    intro t
    cases t with
    | false => exact ⟨2100,priceAt root 0x54 (by decide)⟩
    | true => exact ⟨100,priceAt root 0x5c (by decide)⟩
  have gate : Prices (osaka root) := by
    refine ⟨plus,?_,?_,?_,?_,?_,?_,?_,?_,gets,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  have more : Fused.Table (osaka root) := by
    refine ⟨gate,?_,?_,?_,?_,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  refine ⟨more,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt _ _ (by decide)];rfl

theorem original (root : Address) : Tape.Tariff (osaka root) := by
  refine ⟨inherited root,?_,?_,?_⟩
  · intro n
    rw [priceAt root _ (by omega)]
    rw [price,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show 128+n.val-128=n.val by omega]
  · intro n
    rw [priceAt root _ (by omega)]
    rw [price,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show 144+n.val-144=n.val by omega]
  · exact priceAt root 80 (by decide)

theorem prices (root : Address) : Tariff (osaka root) :=
  ⟨original root,priceAt root 0x11 (by decide),priceAt root 0x15 (by decide)⟩

end Native

end

section

namespace CursorVM
open SolarTV SolarTV.EVM.State EvmRules Compact StepVC
set_option maxHeartbeats 3500000
set_option maxRecDepth 35000

open Native (Tariff)

variable {cfg : Config} (t : Tariff cfg) (j : Journal) (f : Frame)
include t

theorem straightJump (pre post : List Byte) (s : List Word) (d : Word)
   (g : Nat) (room : s.length+1 ≤ 1024)
   (jump : validJump (pre++0x56::post) d = true) :
    instruction cfg j (place f pre (0x56::post) (d::s) (g+8)) =
       .ok (.next j {f with code:=pre++0x56::post,pc:=d.toNat,stack:=s,gas:=g}) := by
  rw [headStep t.toBook _ _ _ _ _ _ 0x56 _ _ _ t.go (by simp) (by simp;omega)]
  let input := place f pre (0x56::post) (d::s) (g+8)
  change (if g+8 < 8 then stepExhausted j else
    if !validJump input.code d then stepFailed j else
    .ok (.next j {input with stack:=s,pc:=d.toNat,gas:=g+8-8})) = _
  rw [ite_eq_right (by omega)]
  have valid : validJump input.code d = true := jump
  rw [valid]
  simp [input,place]

end CursorVM

end
