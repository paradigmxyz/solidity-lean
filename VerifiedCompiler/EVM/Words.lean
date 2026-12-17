import VerifiedCompiler.EVM.Deployment

set_option Elab.async false

section

namespace Source
open SolarTV SolarTV.Execution EvmRules
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def ascii (s : String) : List Byte := s.toList.map fun c => BitVec.ofNat 8 c.toNat

end Source

end

section

namespace Series
open EvmRules
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

abbrev w := BitVec.ofNat 256

end Series

end

section

/-! Verification conditions for i256 SSA slices. An equality test is intentionally
incomplete. Only sound rewrites are available to the checker. Registers refer to
producer ids, arguments to the initial environment and header phis to a snapshot. -/
namespace StepVC
open EvmRules
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

abbrev Store := Nat → Word

inductive Base where
  | arg (name : Nat)
  | const (w : Word)
  deriving DecidableEq, Repr

def Base.read (a : Store) : Base → Word
  | .arg n => a n
  | .const w => w

inductive Bin where
  | add | sub | mul | shr | bor
  deriving DecidableEq, Repr

/-- MIR spells a shift as value, distance; EVM spells it distance, value. -/
def Bin.act (op : Bin) (a b : Word) : Word :=
  match op with
  | .add => Evm.add a b
  | .sub => Evm.sub a b
  | .mul => Evm.mul a b
  | .shr => Evm.shr b a
  | .bor => Evm.or a b

def Bin.comm : Bin → Bool
  | .add | .mul | .bor => true
  | _ => false

theorem Bin.sym (op : Bin) (h : op.comm = true) (u v : Word) :
    op.act u v = op.act v u := by
  cases op <;> try contradiction
  · exact BitVec.add_comm _ _
  · exact BitVec.mul_comm _ _
  · exact BitVec.or_comm _ _

inductive Exp where
  | fixed (b : Base)
  | phi (idx : Nat)
  | bin (op : Bin) (l r : Exp)
  deriving Repr

def Exp.eval (a h : Store) : Exp → Word
  | .fixed b => b.read a
  | .phi k => h k
  | .bin op x y => op.act (x.eval a h) (y.eval a h)

/-- No subtraction or shift symmetry. No associativity across a shift. -/
def Exp.matchesVC : Exp → Exp → Bool
  | .fixed u, .fixed v => decide (u = v)
  | .phi i, .phi j => decide (i = j)
  | .bin op x y, .bin other u v =>
     decide (op = other) && (x.matchesVC u && y.matchesVC v ||
       op.comm && x.matchesVC v && y.matchesVC u)
  | _, _ => false

theorem Exp.equal (a h : Store) (x y : Exp) (valid : x.matchesVC y = true) :
    x.eval a h = y.eval a h := by
  induction x generalizing y with
  | fixed u | phi u =>
    cases y <;> simp [matchesVC] at valid
    all_goals subst_vars; rfl
  | bin op l r ihl ihr =>
    cases y with
    | fixed | phi => contradiction
    | bin other u v =>
      simp only [matchesVC,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at valid
      rcases valid with ⟨rfl,⟨p,q⟩ | ⟨⟨hc,p⟩,q⟩⟩
      · rw [eval,eval,ihl _ p,ihr _ q]
      · rw [eval,eval,ihl _ p,ihr _ q,Bin.sym _ hc]

end StepVC

end

section

/-!
Justify the short-calldata check used by dispatch materialization.
Selector keys are independently supplied 32-bit values, compared as EVM words.
No assumption of fixed entry names, no bound on the cardinality of the table.
-/
namespace Select
open SolarTV SolarTV.Execution EvmRules
set_option maxHeartbeats 2000000

def low (k : Word) := k.setWidth 8

theorem last (bs : List Byte) : low (Gate.bytes4 bs) = bs[3]?.getD 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have b : (readBytes bs 0 4).length = 4 := by simp [readBytes]
  rw [low,Gate.bytes4,← BitVec.flattenList_eq_flattenListFast]
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_flattenList,b,hi,decide_true,Bool.true_and]
  have w : i < 256 := by omega
  have d : 4-1-i/8 = 3 := by omega
  have u : i%8 = i := by omega
  simp [w,show i < 32 by omega,d,u,Gate.nthInput bs 4 3 (by decide)]

theorem padded (bs : List Byte) (short : bs.length < 4) : low (Gate.selector bs) = 0 := by
  rw [Gate.firstFour,last,List.getElem?_eq_none (by omega)]
  rfl

theorem mask (k : Word) : (k &&& 255) = 0 ↔ low k = 0 := by
  have eql : k &&& 255 = (low k).setWidth 256 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have maskEq : (255:Word) = (BitVec.allOnes 8).setWidth 256 := by decide
    rw [maskEq]
    simp only [low,BitVec.getLsbD_and,BitVec.getLsbD_setWidth,hi,decide_true,Bool.true_and]
    simp only [BitVec.getLsbD_allOnes, Bool.and_comm]
  rw [eql]
  constructor
  · intro h
    have e := congrArg (fun x : Word => x.setWidth 8) h
    simpa using e
  · intro h
    rw [h]
    rfl

end Select

end

section

namespace Fused
open SolarTV SolarTV.EVM.State EvmRules Compact Gate
set_option maxHeartbeats 3900000
set_option maxRecDepth 14000

structure Table (c : Config) : Prop extends Gate.Prices c where
  cds : available c 0x36 = opInfo 2 0 1
  lt : available c 0x10 = opInfo 3 2 1
  orCost : available c 0x17 = opInfo 3 2 1
  sub : available c 0x03 = opInfo 3 2 1
  go : available c 0x56 = opInfo 8 1 0

def price (n : Nat) : Opcode :=
  if n = 0x36 then opInfo 2 0 1
  else if n = 0x10 || n = 0x17 || n = 0x03 then opInfo 3 2 1
  else if n = 0x56 then opInfo 8 1 0
  else Gate.chargeAt n

def osaka (root : Address) : Config :=
  {fork:=.osaka,root,opcodes:=(List.range 256).map price}

theorem priceAt (root : Address) (n : Nat) (hi : n < 256) :
    available (osaka root) n = price n := by
  simp [osaka,available,hi]

theorem table (root : Address) : Table (osaka root) := by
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
  refine ⟨gate,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt _ _ (by decide)];rfl
end Fused

end

section

/-! Extend the existing Osaka prices for the concrete stack opcodes used
by arithmetic schedules. Inactive entries cannot authorize a path. -/
namespace Series
open SolarTV SolarTV.EVM.State EvmRules Compact Gate
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

structure Tariff (c : Config) : Prop extends toFused : Fused.Table c where
  addW : available c 1 = opInfo 3 2 1
  dup2 : available c 0x81 = opInfo 3 2 3
  dup4 : available c 0x83 = opInfo 3 4 5
  sw1 : available c 0x90 = opInfo 3 2 2
  sw2 : available c 0x91 = opInfo 3 3 3
  sw3 : available c 0x92 = opInfo 3 4 4

def price (n : Nat) : Opcode :=
  if n = 1 then opInfo 3 2 1
  else if n = 0x81 then opInfo 3 2 3
  else if n = 0x83 then opInfo 3 4 5
  else if n = 0x90 then opInfo 3 2 2
  else if n = 0x91 then opInfo 3 3 3
  else if n = 0x92 then opInfo 3 4 4
  else Fused.price n

def osaka (root : Address) : Config :=
  {fork:=.osaka,root,opcodes:=(List.range 256).map price}

theorem priceAt (root : Address) (n : Nat) (hi : n < 256) :
    available (osaka root) n = price n := by
  simp [osaka,available,hi]

theorem table (root : Address) : Tariff (osaka root) := by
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
end Series

end

section

namespace Series
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

theorem fullRead (bs : List Byte) (n : Nat) (h : bs.length=n) :
    readBytes bs 0 n = bs := by
  subst n
  apply List.ext_getElem
  · simp [readBytes]
  intro i hi hj
  simp [readBytes,List.getElem?_eq_getElem hj]

theorem tailCopy (a z b : List Byte) (same : z.length = b.length) :
    writeBytes (a++z) a.length b = a++b := by
  apply List.ext_getElem
  · simp [same]
  intro i hi hj
  simp only [Execution.writeBytes,List.getElem_mapIdx]
  by_cases lt : i < a.length
  · simp [lt,Nat.not_le.mpr lt,List.getElem_append_left]
  · have le : a.length ≤ i := by omega
    have endAt : i < a.length+b.length := by simpa using hj
    have idx : i-a.length < b.length := by omega
    simp [le,endAt,List.getElem_append_right,List.getElem?_eq_getElem idx]

theorem firstWord (x : Word) : Gate.scratch x = wordBytes x :=
  (fullRead (Gate.scratch x) 32 (Gate.scratchLen x)).symm.trans (Gate.scratchRead x)

def pair (x y : Word) := wordBytes x ++ wordBytes y

theorem pairSize (x y : Word) : (pair x y).length = 64 := by
  simp [pair]

theorem storePair (x y : Word) :
    writeBytes (Gate.scratch x ++ List.replicate 32 0) 32 (wordBytes y) = pair x y := by
  rw [firstWord]
  have h := tailCopy (wordBytes x) (List.replicate 32 0) (wordBytes y) (by simp)
  rw [Execution.wordBytes_length] at h
  exact h

end Series

end

section

namespace Fused
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 21000
set_option maxHeartbeats 5500000
variable {cfg : Config} (p : Table cfg) (w : Journal) (f : Frame)
  (pre post : List Byte) (g : Nat) (s : List Word)

def len (f : Frame) : Word := BitVec.ofNat 256 f.environment.input.length

include p
theorem cdSize (room : s.length < 1024) :
    instruction cfg w (place f pre (0x36::post) s (g+2)) =
      .ok (.next w (place f (pre++[0x36]) post (len f::s) g)) := by
  rw [headStep p.toBook _ _ _ _ _ _ 0x36 _ _ _ p.cds (by omega) (by omega)]
  let input := place f pre (0x36::post) s (g+2)
  change (if g+2 < 2 then stepExhausted w else
    next w {input with gas:=g+2-2} (len f::s)) = _
  rw [ite_eq_right (by omega)]
  simp [input,place,next]

theorem lt (x y : Word) (room : s.length < 1024) :
    Acts cfg [0x10] 3 1 (x::y::s) (Evm.lt x y::s) := by
  exact arithmetic p.toBook 0x10 .lt 3 2 p.lt rfl (by decide) (by simp) (by simp;omega) (fun _ => rfl)
theorem disjoin (x y : Word) (room : s.length < 1024) :
    Acts cfg [0x17] 3 1 (x::y::s) ((x ||| y)::s) := by
  exact arithmetic p.toBook 0x17 .or 3 2 p.orCost rfl (by decide) (by simp) (by simp;omega) (fun _ => rfl)

omit p in
theorem short (f : Frame) (bound : Word) (clean : f.environment.input.length < 2^256) :
    Evm.lt (len f) bound =
      (if f.environment.input.length < bound.toNat then (1 : Word) else 0) := by
  unfold Evm.lt len
  simp [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt clean]

def code (bound destination : Word) : List Byte :=
  Compact.emit bound ++ [0x36,0x10,0x34,0x17] ++ Compact.emit destination

def condition (f : Frame) (bound : Word) : Word :=
  f.environment.value ||| Evm.lt (len f) bound

omit p in
theorem passes (f : Frame) (bound : Word)
    (clean : f.environment.input.length < 2^256) :
    condition f bound = 0 ↔ f.environment.value = 0 ∧ bound.toNat ≤ f.environment.input.length := by
  unfold condition
  rw [short f bound clean]
  simp

end Fused

end
