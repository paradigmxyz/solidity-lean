import VerifiedCompiler.EVM.Jump

set_option Elab.async false

section

namespace Gate
open SolarTV SolarTV.EVM.State EvmRules
set_option maxRecDepth 10000
set_option maxHeartbeats 4200000

def bytes4 (bs : List Byte) : Word :=
  (BitVec.flattenListFast (readBytes bs 0 4)).setWidth 256

theorem nthInput (bs : List Byte) (n i : Nat) (h : i < n) :
    (readBytes bs 0 n)[i]? = some (bs[i]?.getD 0) := by
  simp [readBytes,List.getElem?_map,List.getElem?_eq_getElem (show i < (List.range n).length by simpa)]

/-- On any input, including truncated and extended inputs, the full-word
load/shift instruction sequence is exactly a big-endian, zero-extended
read of the four-byte prefix. -/
theorem firstFour (bs : List Byte) : selector bs = bytes4 bs := by
  have shift : selector bs = readWord bs 0 >>> (224:Nat) := by rfl
  have a : (readBytes bs 0 32).length = 32 := by simp [readBytes]
  have b : (readBytes bs 0 4).length = 4 := by simp [readBytes]
  rw [shift,bytes4,readWord,← BitVec.flattenList_eq_flattenListFast]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_flattenList,
    a,b,hi,decide_true,Bool.true_and]
  by_cases h : i < 32
  · have hi : 224+i < 256 := by omega
    have l : 32-1-(224+i)/8=4-1-i/8 := by omega
    have k : (224+i)%8=i%8 := by omega
    rw [l,k,nthInput bs 32 _ (by omega),nthInput bs 4 _ (by omega)]
    simp [hi,h]
  · have hi : ¬ 224+i < 256 := by omega
    simp [hi,h]

theorem getExample : bytes4 [0x3f,0xa4,0xf2,0x45] = peek := by decide +kernel
theorem setExample : bytes4 [0xb8,0xe0,0x10,0xde] = poke := by decide +kernel

end Gate

end

section

namespace Gate
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 17000
set_option maxHeartbeats 4100000

def readCost (w : Journal) (owner : Address) (t : Bool) (k : Word) : Nat :=
  if t then 100 else Storage.readPrice .osaka (w.warmSlots.contains (owner,k))

def readSlot (w : Journal) (owner : Address) (t : Bool) (k : Word) : Word :=
  let acc := account w owner
  slotsRead (if t then acc.transient else acc.storage) k

def readLog (w : Journal) (owner : Address) (t : Bool) (k : Word) : Journal :=
  if t then w else warmSlot w owner k

theorem costBound (w : Journal) (owner : Address) (t : Bool) (k : Word) :
    readCost w owner t k ≤ 2100 := by
  unfold readCost
  cases t <;> cases w.warmSlots.contains (owner,k) <;> decide

variable {cfg : Config} (p : Prices cfg) (w : Journal) (f : Frame)
    (a b : List Byte) (s : List Word) (g : Nat)
include p

theorem loadStep (t : Bool) (k : Word) (fit : s.length < 1024) :
    instruction cfg w
      (place f a (load t::b) (k::s) (g + readCost w f.environment.address t k)) =
    .ok (.next (readLog w f.environment.address t k)
      (place f (a++[load t]) b (readSlot w f.environment.address t k::s) g)) := by
  obtain ⟨price,accounted⟩ := p.loads t
  rw [headStep p.toBook _ _ _ _ _ _ _ _ _ _ accounted (by simp) (by simp;omega)]
  let charge := readCost w f.environment.address t k
  let fr := place f a (load t::b) (k::s) (g + charge)
  have charged : ¬ g + charge < charge := Nat.not_lt_of_ge (Nat.le_add_left _ _)
  let val := readSlot w f.environment.address t k
  have h : decodeHead cfg w fr (load t) (opInfo price 1 1) =
      if g+charge<charge then stepExhausted w else
        next (readLog w f.environment.address t k) {fr with gas:=g+charge-charge} (val::s) := by
    cases t
    · change (if g + charge < Storage.readPrice cfg.fork
          (w.warmSlots.contains (f.environment.address,k)) then stepExhausted w else
          next (warmSlot w f.environment.address k)
            {fr with gas:=g+charge-Storage.readPrice cfg.fork (w.warmSlots.contains (f.environment.address,k))}
            (val::s)) = _
      rw [p.fork]
      rfl
    · rfl
  rw [h,ite_eq_right charged,Nat.add_sub_cancel]
  simp [fr,next,place,val]
end Gate

end

section

namespace Gate
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 17000
set_option maxHeartbeats 3800000

def scratch (x : Word) : List Byte :=
  writeBytes (List.replicate 32 0) 0 (wordBytes x)

theorem scratchLen (x : Word) : (scratch x).length = 32 := by
  simp [scratch]

theorem scratchRead (x : Word) : readBytes (scratch x) 0 32 = wordBytes x := by
  have h := Execution.readBytes_writeBytes_same (List.replicate 32 0) (wordBytes x) 0 (by simp)
  rw [Execution.wordBytes_length] at h
  exact h

variable {cfg : Config} (p : Prices cfg) (w : Journal) (f : Frame)
    (a b : List Byte) (s : List Word) (g : Nat)
include p

theorem remember (x : Word) (empty : f.memory = []) (room : s.length ≤ 1024) :
    instruction cfg w (place f a (0x52::b) (0::x::s) (g+6)) =
      .ok (.next w (place {f with memory:=scratch x} (a++[0x52]) b s g)) := by
  rw [headStep p.toBook _ _ _ _ _ _ 0x52 _ _ _ p.ms (by simp) (by simp;omega)]
  let st := place f a (0x52::b) (0::x::s) (g+6)
  change (withMemory w st 3 0 32 fun q => next w
    {q with memory:=writeBytes q.memory 0 (wordBytes x)} s) = _
  have total : 3+memoryCharge st.memory 0 32 = 6 := by
    change 3+memoryCharge f.memory 0 32 = 6
    rw [empty]
    rfl
  have ok : expand st.memory 0 32 = .ok (List.replicate 32 0) := by
    change expand f.memory 0 32 = _
    rw [empty]
    rfl
  simp only [withMemory,total,show ¬ st.gas < 6 by change ¬g+6<6; omega,↓reduceIte,ok,
    Bind.bind,Except.bind]
  simp [scratch,place,st,next]

theorem giveBack (n : Nat) (stored : f.memory.length ≥ n)
    (aligned : f.memory.length % 32 = 0) (small : f.memory.length ≤ 65536)
    (room : s.length ≤ 1024) (word : n < 2^256) :
    instruction cfg w (place f a (0xf3::b) (0::BitVec.ofNat 256 n::s) g) =
      .ok (.done ⟨.success,readBytes f.memory 0 n,w,g,0⟩) := by
  rw [headStep p.toBook _ _ _ _ _ _ 0xf3 _ _ _ p.rt (by simp) (by simp;omega)]
  let st := place f a (0xf3::b) (0::BitVec.ofNat 256 n::s) g
  change (withMemory w st 0 0 (BitVec.ofNat 256 n).toNat fun q =>
    .ok (.done ⟨.success,readBytes q.memory 0 (BitVec.ofNat 256 n).toNat,w,q.gas,0⟩)) = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt word]
  have same : requiredWords st.memory 0 n = memoryWords st.memory := by
    simp only [requiredWords,memoryWords,st,place]
    split
    · rfl
    omega
  have total : 0+memoryCharge st.memory 0 n = 0 := by
    rw [memoryCharge,same,Nat.sub_self]
  have bytes : 32*requiredWords st.memory 0 n = st.memory.length := by
    rw [same,memoryWords]
    change 32*(f.memory.length/32)=f.memory.length
    omega
  have ok : expand st.memory 0 n = .ok st.memory := by
    simp only [expand,bytes,Nat.sub_self,List.replicate_zero,List.append_nil]
    rw [ite_eq_right (show ¬st.memory.length > 65536 from Nat.not_lt.mpr small)]
  simp only [withMemory,total,Nat.not_lt_zero,↓reduceIte,ok,Bind.bind,Except.bind,Nat.sub_zero]
  rfl

theorem cancel (room : s.length ≤ 1024) (empty : f.memory = []) :
    instruction cfg w (place f a (0xfd::b) (0::0::s) g) =
    .ok (.done ⟨.reverted,[],w,g,0⟩) := by
  rw [headStep p.toBook _ _ _ _ _ _ 0xfd _ _ _ p.rv (by simp) (by simp;omega)]
  let st := place f a (0xfd::b) (0::0::s) g
  change (withMemory w st 0 0 0 fun q =>
    .ok (.done ⟨.reverted,readBytes q.memory 0 0,w,q.gas,0⟩)) = _
  have no : 0+memoryCharge st.memory 0 0 = 0 := by
    simp [memoryCharge,requiredWords]
  have ok : expand st.memory 0 0 = .ok [] := by
    change expand f.memory 0 0 = _
    rw [empty]
    rfl
  simp only [withMemory,no,Nat.not_lt_zero,↓reduceIte,ok,Bind.bind,Except.bind,Nat.sub_zero]
  rfl

end Gate

end

section

namespace Gate
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 16000
set_option maxHeartbeats 990000

variable {cfg : Config} (p : Prices cfg) (w : Journal) (f : Frame)
    (pre rest : List Byte) (g fuel : Nat)
include p

theorem fails (s : List Word) (room : s.length+2 ≤ 1024) (empty : f.memory = []) :
    run (fuel+4) cfg w (place f pre (fail++rest) s (g+5)) =
      .ok ⟨.reverted,[],w,g,4⟩ := by
  have endp := run_done fuel (cancel p w f (pre++[0x5b,0x5f,0x5f]) rest s g (by omega) empty)
  have walk : Path cfg w 3 (place f pre (fail++rest) s (g+5))
      (place f (pre++[0x5b,0x5f,0x5f]) (0xfd::rest) (0::0::s) g) := by
    refine .cons (label p w f pre (0x5f::0x5f::0xfd::rest) (g+4) s (by omega)) ?_
    refine .cons (zeroStep p.toBook w f (pre++[0x5b]) (0x5f::0xfd::rest) s (g+2) (by omega)) ?_
    refine .cons (zeroStep p.toBook w f (pre++[0x5b]++[0x5f]) (0xfd::rest) (0::s) g (by simp;omega)) ?_
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact .nil
  exact walk.continueRun (fuel+1) endp

end Gate

end

section

/-! Non-vacuity: a concrete table with Osaka prices for every opcode used.
The remaining entries are deliberately disabled, never trusted by the proofs. -/
namespace Gate
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 16000
set_option maxHeartbeats 2300000

def chargeAt (n : Nat) : Opcode :=
  if n = 0x80 then opInfo 3 1 2
  else if n = 0x34 then opInfo 2 0 1
  else if n = 0x35 then opInfo 3 1 1
  else if n = 0x14 then opInfo 3 2 1
  else if n = 0x57 then opInfo 10 2 0
  else if n = 0x5b then opInfo 1 0 0
  else if n = 0xf3 ∨ n = 0xfd then opInfo 0 2 0
  else if n = 0x52 then opInfo 3 2 0
  else if n = 0x54 then opInfo 2100 1 1
  else if n = 0x5c then opInfo 100 1 1
  else if n = 0x39 then ⟨true,3,3,3,0⟩
  else Deposit.partialSchedule n

def osaka (root : Address) : Config :=
  {fork:=.osaka,root,opcodes:=(List.range 256).map chargeAt}

theorem costAt (root : Address) (n : Nat) (hi : n < 256) :
    available (osaka root) n = chargeAt n := by
  simp [osaka,available,hi]

theorem validPrices (root : Address) : Prices (osaka root) := by
  have active : ∀ n, 1 ≤ n → n ≤ 32 → available (osaka root) (0x5f+n) = opInfo 3 0 1 := by
    intro n lo hi
    rw [costAt _ _ (by omega)]
    have h : ∀ i : Fin 32, chargeAt (0x5f+(i.val+1))=opInfo 3 0 1 := by decide +kernel
    simpa [Nat.sub_add_cancel lo] using h ⟨n-1,by omega⟩
  have book : Book (osaka root) := by
    refine ⟨rfl,?_,active,?_,?_,?_,?_,?_⟩
    all_goals rw [costAt _ _ (by decide)];rfl
  have tab : Deposit.Table (osaka root) := by
    refine ⟨book,?_⟩
    intro t
    cases t with
    | false => exact ⟨5000,costAt root 0x55 (by decide)⟩
    | true => exact ⟨100,costAt root 0x5d (by decide)⟩
  have plus : Plus (osaka root) := ⟨tab,costAt root 0x80 (by decide)⟩
  have gets : ∀ t, ∃ price, available (osaka root) (load t).toNat = opInfo price 1 1 := by
    intro t
    cases t with
    | false => exact ⟨2100,costAt root 0x54 (by decide)⟩
    | true => exact ⟨100,costAt root 0x5c (by decide)⟩
  refine ⟨plus,?_,?_,?_,?_,?_,?_,?_,?_,gets,?_⟩
  all_goals rw [costAt _ _ (by decide)];rfl
end Gate

end
