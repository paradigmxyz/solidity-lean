import VerifiedCompiler.EVM.Frame

set_option Elab.async false

section

/-! Osaka price witness, only for the instructions touched by this proof. -/
namespace Tape
open SolarTV SolarTV.EVM.State EvmRules Compact Gate
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

structure Tariff (cfg : Config) : Prop extends toSeries : Series.Tariff cfg where
  allDup : ∀ n : Fin 16, available cfg (128+n.val) = opInfo 3 (n.val+1) (n.val+2)
  allSwap : ∀ n : Fin 16, available cfg (144+n.val) = opInfo 3 (n.val+2) (n.val+2)
  discard : available cfg 80 = opInfo 2 1 0

def price (n : Nat) : Opcode :=
   if 128 ≤ n ∧ n < 144 then opInfo 3 (n-128+1) (n-128+2)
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

theorem prices (root : Address) : Tariff (osaka root) := by
  refine ⟨inherited root,?_,?_,?_⟩
  · intro n
    rw [priceAt root _ (by omega)]
    rw [price,ite_eq_left (by omega),show 128+n.val-128=n.val by omega]
  · intro n
    rw [priceAt root _ (by omega)]
    rw [price,ite_eq_right (by omega),ite_eq_left (by omega),show 144+n.val-144=n.val by omega]
  · exact priceAt root 80 (by decide)
end Tape

end

section

namespace Tape
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxHeartbeats 4400000
set_option maxRecDepth 19000

theorem notPure (n : Nat) (lo : 128 ≤ n) (hi : n < 160) : pureOp n = none := by
  have all : ∀ i : Fin 32, (pureOp (128+i.val)).isNone = true := by decide +kernel
  have h : (pureOp n).isNone = true := by
    simpa only [show 128+(n-128) = n by omega] using all ⟨n-128,by omega⟩
  cases e : pureOp n with
  | none => rfl
  | some x => rw [e] at h; contradiction

def shuffler (n : Nat) (lo : 128 ≤ n) (hi : n < 160) : EVM.Op :=
   if n < 144 then .dup ⟨n-128, by omega⟩ else .swap ⟨n-144, by omega⟩

variable {cfg : Config} (t : Tariff cfg)
include t

theorem shuffle (n : Nat) (lo : 128 ≤ n) (hi : n < 160) (a b : Nat)
    (table : available cfg n = opInfo 3 a b) (s r : List Word)
    (room : a ≤ s.length) (fit : s.length-a+b ≤ 1024)
    (ev : EVM.step ⟨0,0⟩ (shuffler n lo hi) s = some r) :
    Acts cfg [BitVec.ofNat 8 n] 3 1 s r := by
  intro j f pre suf gas
  refine .cons ?_ .nil
  change instruction cfg j (place f pre (BitVec.ofNat 8 n::suf) s (gas+3)) = _
  have number : (BitVec.ofNat 8 n).toNat=n := Nat.mod_eq_of_lt (by omega)
  have charge : available cfg (BitVec.ofNat 8 n).toNat = opInfo 3 a b := by rw [number,table]
  rw [headStep t.toBook _ _ _ _ _ _ _ _ _ _ charge room fit]
  have opening : ¬(96 ≤ n ∧ n ≤ 127) := by omega
  have ready : 128 ≤ n ∧ n ≤ 159 := by omega
  unfold shuffler at ev
  simp only [decodeHead,number,notPure n lo hi,opening,↓reduceIte,other,ready,place,opInfo,
    show ¬gas+3<3 by omega,ev, Nat.add_sub_cancel,SolarTV.EVM.State.next]
  simp

theorem duplicate (i : Fin 16) (s : List Word) (x : Word) (fit : s.length < 1024)
    (found : s[i.val]? = some x) :
    Acts cfg [BitVec.ofNat 8 (128+i.val)] 3 1 s (x::s) := by
  have h : i.val < s.length := by
    apply Nat.lt_of_not_ge;intro e
    rw [List.getElem?_eq_none e] at found
    contradiction
  apply shuffle t _ (by omega) (by omega) _ _ (t.allDup i) _ _ (by omega) (by omega)
  have e : shuffler (128+i.val) (by omega) (by omega) = .dup ⟨i.val, by omega⟩ := by
    rw [shuffler,ite_eq_left (by omega)]
    congr 1
    exact Fin.ext (show 128+i.val-128=i.val by omega)
  rw [e]
  change (s[i.val]?).map (fun w => w::s) = _
  rw [found]; rfl

theorem exchange (i : Fin 16) (a x : Word) (s : List Word) (fit : s.length+1 < 1024)
    (found : s[i.val]? = some x) :
    Acts cfg [BitVec.ofNat 8 (144+i.val)] 3 1 (a::s) (x::s.set i.val a) := by
  have h : i.val < s.length := by
    apply Nat.lt_of_not_ge;intro e
    rw [List.getElem?_eq_none e] at found
    contradiction
  apply shuffle t _ (by omega) (by omega) _ _ (t.allSwap i) _ _
    (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
  have e : shuffler (144+i.val) (by omega) (by omega) = .swap ⟨i.val, by omega⟩ := by
    rw [shuffler,ite_eq_right (by omega)]
    congr 1
    exact Fin.ext (show 144+i.val-144=i.val by omega)
  rw [e]
  change (s[i.val]?).map (fun w => w::s.set i.val a) = _
  rw [found]; rfl

end Tape

end

section

namespace Tape
open EvmRules StepVC SolarTV SolarTV.EVM.State Compact
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

variable {cfg : Config} (t : Tariff cfg)
include t

theorem discard (x : Word) (s : List Word) (room : (x::s).length < 1024) :
    Acts cfg [0x50] 2 1 (x::s) s := by
  intro j f pre post g
  refine .cons ?_ .nil
  change instruction cfg j (place f pre (0x50::post) (x::s) (g+2)) = _
  rw [headStep t.toBook _ _ _ _ _ _ 0x50 _ _ _ t.discard (by simp) (by omega)]
  let input := place f pre (0x50::post) (x::s) (g+2)
  change (if g+2 < 2 then stepExhausted j else
    SolarTV.EVM.State.next j {input with gas:=g+2-2} s) = _
  rw [ite_eq_right (by omega)]
  simp [input,place,SolarTV.EVM.State.next]

theorem read (j : Journal) (f : Frame) (pre post : List Byte) (g : Nat)
    (i : Nat) (s : List Word) (ok : parameter i < 2^256)
    (fits : (Series.w (parameter i)::s).length < 1024) :
    instruction cfg j (place f pre (0x35::post) (Series.w (parameter i)::s) (g+3)) =
      .ok (.next j (place f (pre++[0x35]) post (args f.environment.input i :: s) g)) := by
  let word := Series.w (parameter i)
  rw [headStep t.toBook _ _ _ _ _ _ 0x35 _ _ _ t.cd (by simp) (by omega)]
  let input := place f pre (0x35::post) (word::s) (g+3)
  change (if g+3 < 3 then stepExhausted j else
    SolarTV.EVM.State.next j {input with gas:=g+3-3} (readWord f.environment.input word.toNat::s)) = _
  rw [ite_eq_right (by omega)]
  have low : word.toNat = parameter i := Nat.mod_eq_of_lt ok
  simp [input,place,SolarTV.EVM.State.next,low,args]

end Tape

end

section

namespace Tape
open SolarTV SolarTV.EVM.State EvmRules StepVC Compact
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def writeAt (base written : Nat) := 32*(base+written)

variable (a : Store) (base : Nat) (ys : List Exp)

theorem charged :
   3 + memoryCharge (memory a base ys) (writeAt base ys.length) 32 =
     fee base ys.length .save := by
  rw [memoryCharge,writeAt,required,words]
  rfl

theorem put {cfg : Config} (prices : Tariff cfg) (j : Journal) (f : Frame)
    (pre post : List Byte) (g : Nat) (x : Exp) (s : List Word)
    (ok : base+ys.length < 2048) (fit : s.length + 2 < 1024) :
    instruction cfg j (place {f with memory := memory a base ys} pre (0x52::post)
      (Series.w (writeAt base ys.length)::x.eval a a::s) (g+fee base ys.length .save)) =
    .ok (.next j (place {f with memory := memory a base (ys++[x])} (pre++[0x52]) post s g)) := by
  have small : (Series.w (writeAt base ys.length)).toNat = writeAt base ys.length :=
    Nat.mod_eq_of_lt (by unfold writeAt;omega)
  rw [headStep prices.toBook _ _ _ _ _ _ 0x52 _ _ _ prices.ms
      (by simp) (by simp only [List.length_cons];omega)]
  let off := writeAt base ys.length
  let charge := fee base ys.length .save
  let state := place {f with memory := memory a base ys} pre (0x52::post)
      (Series.w off::x.eval a a::s) (g+charge)
  change (withMemory j state 3 (Series.w off).toNat 32 fun q =>
    SolarTV.EVM.State.next j
      {q with memory := writeBytes q.memory (Series.w off).toNat (wordBytes (x.eval a a))} s) = _
  have cost : 3 + memoryCharge state.memory off 32 = charge := charged a base ys
  have out : expand state.memory off 32 = .ok (filled a base ys ++ List.replicate 32 0) :=
    grow a base ys ok
  have room : ¬ state.gas < charge := Nat.not_lt.mpr (Nat.le_add_left _ _)
  change (Series.w off).toNat = off at small
  rw [small]
  simp only [withMemory,cost,room,↓reduceIte,out,Bind.bind,Except.bind]
  simp only [off,writeAt,store,place,state,SolarTV.EVM.State.next,Nat.add_sub_cancel]
  simp
end Tape

end
