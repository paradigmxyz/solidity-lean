import VerifiedCompiler.Arithmetic.Check

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
open WordVM Width
namespace Packing

/-! A packed location is a byte interval in one storage cell.
The ownership theorem does not assume that unallocated bytes, or
the high bits of a prior write, were zero. -/

def unitSize : ScalarType → Size
    | .uint n | .sint n | .bytes n => n
    | .addr => 19
    | .bit => 0

structure Span where
    ty : ScalarType
    offset : Fin 32
    deriving Repr

def Span.lo (f : Span) : Nat := 8 * f.offset.val
def Span.count (f : Span) : Nat := bits (unitSize f.ty)
def Span.hi (f : Span) : Nat := f.lo + f.count
def Span.Safe (f : Span) := f.hi ≤ 256

theorem baseBound (f : Span) : f.lo < 256 := by unfold Span.lo;omega

def Span.raw (f : Span) (w : Word) : Word :=
    clipped (unitSize f.ty) (w >>> f.lo)

def Span.store (f : Span) (v w : Word) : Word :=
    (w &&& ~~~(lowMask f.count <<< f.lo)) |||
      (clipped (unitSize f.ty) v <<< f.lo)

theorem maskBit (f : Span) (i : Nat) :
    (lowMask f.count).getLsbD i = decide (i < f.count) := by
  rw [Span.count,←BitVec.testBit_toNat,maskWidth (bitsFit (unitSize f.ty)).1,Nat.testBit_two_pow_sub_one]

theorem clippedBit (n : Size) (x : Word) (i : Nat) (bounded : i < 256) :
    (clipped n x).getLsbD i = (decide (i < bits n) && x.getLsbD i) := by
   rw [Path.castBack,BitVec.getLsbD_setWidth,BitVec.getLsbD_setWidth,
     decide_eq_true bounded,Bool.true_and]

theorem changed (f : Span) (v w : Word) (i : Nat) (bounded : i < 256) :
   (f.store v w).getLsbD i =
       if f.lo ≤ i ∧ i < f.hi then v.getLsbD (i-f.lo) else w.getLsbD i := by
   simp only [Span.store,BitVec.getLsbD_or,BitVec.getLsbD_and,
      BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,maskBit,
      clippedBit _ _ (i-f.lo) (by omega),decide_eq_true bounded,Bool.true_and]
   change ((_ && !(!decide (i < f.lo) && decide (i-f.lo < f.count))) ||
           !decide (i < f.lo) && (decide (i-f.lo < f.count) && _)) = _
   unfold Span.hi
   by_cases left : i < f.lo
   · simp [left,Nat.not_le.mpr left]
   have exactIndex : i-f.lo < f.count ↔ i < f.lo+f.count := by omega
   by_cases right : i < f.lo+f.count <;>
       simp [left,exactIndex,right,Nat.le_of_not_lt left]

theorem readBit (f : Span) (w : Word) {i : Nat} (h : i < 256) :
    (f.raw w).getLsbD i = (decide (i < f.count) && w.getLsbD (f.lo+i)) := by
   unfold Span.raw
   rw [clippedBit _ _ _ h,BitVec.getLsbD_ushiftRight]
   rfl

theorem putThenRead (f : Span) (ok : f.Safe) (v w : Word) :
    f.raw (f.store v w) = clipped (unitSize f.ty) v := by
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   rw [readBit f _ hi,clippedBit _ _ _ hi]
   change _ = (decide (i < f.count) && v.getLsbD i)
   by_cases little : i < f.count
   · unfold Span.Safe Span.hi at ok
     rw [changed _ _ _ _ (by omega),ite_eq_left (by unfold Span.hi;omega),Nat.add_sub_cancel_left]
   simp only [decide_eq_false little,Bool.false_and]

def Apart (f g : Span) := f.hi ≤ g.lo ∨ g.hi ≤ f.lo

theorem neighbors {f g : Span} (safe : f.Safe) (diff : Apart f g) (v w : Word) :
    f.raw (g.store v w) = f.raw w := by
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   rw [readBit f _ hi,readBit f _ hi]
   by_cases little : i < f.count
   · unfold Span.Safe Span.hi at safe
     unfold Apart Span.hi at diff
     rw [changed _ _ _ _ (by omega),ite_eq_right (by unfold Span.hi;omega)]
   simp only [decide_eq_false little,Bool.false_and]

theorem writeBack (f : Span) (w : Word) : f.store (f.raw w) w = w := by
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   rw [changed _ _ _ _ hi]
   split
   next h =>
      unfold Span.hi at h
      rw [readBit _ _ (by omega),decide_eq_true (by omega),Bool.true_and,
          Nat.add_sub_of_le h.1]
   rfl
def boolWord (v : Word) : Word := flagWord (v ≠ 0)

def unpackValue : ScalarType → Word → Word
   | .sint n,v => castInt n v
   | .bytes n,v => leftBytes n v
   | .bit,v => boolWord v
   | _,v => v

def packValue : ScalarType → Word → Word
   | .bytes n,v => unpad n v
   | .bit,v => boolWord v
   | _,v => v

def Span.read (f : Span) (w : Word) := unpackValue f.ty (f.raw w)

def Span.write (f : Span) (v w : Word) := f.store (packValue f.ty v) w

theorem valueBit {x : Word} (h : canonical .bit x) : boolWord x = x := by
    unfold boolWord flagWord
    split
    next nz =>
       apply BitVec.eq_of_toNat_eq
       have test : x.toNat ≠ 0 := fun eq =>
          nz (BitVec.eq_of_toNat_eq (show x.toNat = (0:Word).toNat from eq))
       change x.toNat < 2 at h
       change 1 = x.toNat
       omega
    next z => exact (Classical.not_not.mp z).symm

theorem unitBound (n : Size) (x : Word) : (unpad n x).toNat < modulus n := by
   rw [unpad,padValue,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
     Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),factorization]
   exact x.isLt

theorem ownValue (f : Span) (safe : f.Safe) (v w : Word) (ok : canonical f.ty v) :
   f.read (f.write v w) = v := by
    rw [Span.read,Span.write,putThenRead _ safe]
    cases kind : f.ty <;> rw [kind] at ok
    case uint => exact noDirt _ _ ok
    case addr => exact noDirt 19 _ ok
    case sint n =>
       change Evm.signextend _ (clipped n v) = v
       rw [←clipEval,signAfterMask,signedCanonical]
       exact ok
    case bytes n =>
       change leftBytes n (clipped n (unpad n v)) = v
       rw [noDirt n _ (unitBound _ _),bytesTrip n v ok]
    case bit =>
       change boolWord (clipped 0 (boolWord v)) = v
       rw [valueBit ok,noDirt _ _ (by change v.toNat < 256;exact Nat.lt_trans ok (by decide)),valueBit ok]

theorem otherValue {f g : Span} (safe : f.Safe) (diff : Apart f g) (v w : Word) :
   f.read (g.write v w) = f.read w := by simp only [Span.read,Span.write,neighbors safe diff]

theorem normalized (f : Span) (w : Word) : canonical f.ty (f.read w) := by
    unfold Span.read Span.raw
    cases f.ty
    case uint n => exact canonicalResult (.uint n) _ (by simp)
    case addr => exact canonicalResult .addr _ (by simp)
    case sint n => exact canonicalResult (.sint n) _ (by simp)
    case bit =>
      simp only [unpackValue,boolWord,flagWord]
      split <;> decide
    case bytes n =>
      rw [canonical,unpackValue,leftBytes,padValue,BitVec.toNat_shiftLeft,
         Nat.shiftLeft_eq,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)
end Packing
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
open WordVM Width
namespace Packing

/-! Encoding a typed storage lens in the arithmetic IR. Read an
isolated interval; assign by evaluating the right operand once before
the write-protection test. A panic is not a successful write. -/

def cleanBool (e : Expr) : Expr := .unary .boolNot (.unary .boolNot e)

theorem boolBits (v : Word) :
    flagWord (flagWord (v = 0) = 0) = boolWord v := by
   by_cases h : v = 0 <;> simp only [boolWord,Ne,flagWord,h,ite_true,ite_false,
     not_true,not_false_eq_true]; decide

def forField (v : Expr) : ScalarType → Expr
   | .bytes n => .unary (.unpack n) v
   | .bit => cleanBool v
   | _ => v

theorem forFieldLaw (t : ScalarType) (v : Expr) (s : Input) :
    (forField v t).run s = (v.run s).map (packValue t) := by
   cases t <;> simp only [forField,cleanBool,Expr.run]
   all_goals cases v.run s <;> try rfl
   change Except.ok (flagWord (flagWord (_ = 0) = 0)) = _
   rw [boolBits];rfl

def fromField (v : Expr) : ScalarType → Expr
   | .sint n => .unary (.cast (.sint n)) v
   | .bytes n => .unary (.pack n) v
   | .bit => cleanBool v
   | _ => v

theorem fromFieldLaw (t : ScalarType) (v : Expr) (s : Input) :
    (fromField v t).run s = (v.run s).map (unpackValue t) := by
   cases t <;> simp only [fromField,cleanBool,Expr.run]
   all_goals cases v.run s <;> try rfl
   change Except.ok (flagWord (flagWord (_ = 0) = 0)) = _
   rw [boolBits];rfl

def Span.get (f : Span) (slot : Nat) :=
   fromField (.unary (.cast (.uint (unitSize f.ty)))
     (.binary (.word .shr) (.ref slot) (.lit (Series.w f.lo)))) f.ty

theorem lowerRead (f : Span) (slot : Nat) (s : Input) :
    (f.get slot).run s = .ok (f.read (s slot)) := by
   have low := baseBound f
   have eq : (Series.w f.lo).toNat = f.lo := natWord _ (by omega)
   rw [Span.get,fromFieldLaw]
   change Except.ok (unpackValue f.ty (clipped (unitSize f.ty)
       (if (Series.w f.lo).toNat < 256 then s slot >>> (Series.w f.lo).toNat else 0))) = _
   rw [eq,ite_eq_left low];rfl

def Span.merge (f : Span) (slot : Nat) (x : Expr) : Expr :=
  let other := Expr.binary (.word .band) (.ref slot) (.lit (~~~(lowMask f.count <<< f.lo)))
  let mask := Expr.unary (.cast (.uint (unitSize f.ty))) (forField x f.ty)
  let incoming := Expr.binary (.word .shl) mask (.lit (Series.w f.lo))
  .binary (.word .bor) other incoming

theorem lowerWrite (f : Span) (slot : Nat) (x : Expr) (s : Input) :
    (f.merge slot x).run s = (x.run s).map (fun v => f.write v (s slot)) := by
   have low := baseBound f
   have eq : (Series.w f.lo).toNat = f.lo := natWord _ (by omega)
   simp only [Span.merge,Expr.run,forFieldLaw]
   cases h : x.run s
   · rfl
   next v =>
     change Except.ok (_ ||| (if (Series.w f.lo).toNat < 256 then _ else _)) = _
     rw [eq,ite_eq_left low];rfl

/-! Field indices belong to the surface language. Slots are allocated
independently for persistent and transient variables; two fields can
share one slot but must not share a bit. -/
structure Field where
    key : Loc
    part : Span
    deriving Repr

abbrev Fields := List Field

def disjoint (x y : Field) := x.key ≠ y.key ∨ Apart x.part y.part

def Clean (fs : Fields) :=
    (∀ f ∈ fs, f.part.Safe) ∧ fs.Pairwise disjoint

instance (x y : Field) : Decidable (disjoint x y) := by
    unfold disjoint Apart; infer_instance
instance (x : Span) : Decidable x.Safe := by unfold Span.Safe;infer_instance
instance (xs : Fields) : Decidable (Clean xs) := by unfold Clean; infer_instance

/-- The encoding orders the journal's physical keys by last use.
The allocation in the Solidity declaration is already included in
each key and is unaffected by the order of this internal table. -/
def table : Fields → Layout
   | [] => []
   | f::fs =>
      let rest := table fs
      if f.key ∈ rest then rest else f.key::rest

theorem tableSize (fs : Fields) : (table fs).length ≤ fs.length := by
   induction fs with
   | nil => exact (Nat.le_refl _)
   | cons x xs ih =>
      rw [table,List.length_cons]
      split
      · omega
      simpa using Nat.succ_le_succ ih

theorem tableDistinct (fs : Fields) : (table fs).Nodup := by
    induction fs with
    | nil => exact List.nodup_nil
    | cons f fs ih =>
       rw [table];split
       · exact ih
       next h => exact List.nodup_cons.mpr ⟨h,ih⟩

theorem member {f : Field} {fs : Fields} (h : f ∈ fs) :
    f.key ∈ table fs := by
    induction fs with
    | nil => cases h
    | cons a xs ih =>
        rw [table]
        rcases List.mem_cons.mp h with rfl|tail
        · split <;> simp_all
        split
        · exact ih tail
        exact List.mem_cons_of_mem _ (ih tail)

end Packing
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
open WordVM Width
namespace Packing

/-! Logical variables and physical storage words have different
indices. A witness relates every live slot to the corresponding
persistent or transient key, and all other indices to local variables. -/

structure World where
    fields : Fields
    arity : Nat
    readonly : Bool
namespace World
variable (d : World)

def env : LedgerVM.Source.Scope := ⟨table d.fields,d.arity,d.readonly⟩

def entry (i : Nat) : Option Field :=
   if i < d.arity then none else d.fields[i-d.arity]?

def index (k : Loc) := d.arity + (table d.fields).idxOf k

def locals (ys : Input) : Input := fun i => if i < d.arity then ys i else 0

def visible (v : Input) (post : Store Word) : Input := fun i =>
   match d.entry i with
   | some f => f.part.read (post f.key)
   | none => v i

structure Represents (v : Input) (post : Store Word) (raw : Input) : Prop where
   localMatch : ∀ i, d.entry i = none → raw i = v i
   stored : ∀ k ∈ table d.fields, raw (d.index k) = post k

theorem absentAt {i : Nat} (h : d.entry i = none) :
    LedgerVM.Source.locate d.env.fields d.arity i = none := by
   simp only [entry] at h
   unfold LedgerVM.Source.locate
   split
   · rfl
   next hi =>
      rw [ite_eq_right hi,List.getElem?_eq_none_iff] at h
      exact List.getElem?_eq_none (Nat.le_trans (tableSize d.fields) h)

theorem fieldMember {i f} (h : d.entry i = some f) :
    f.key ∈ table d.fields := by
   unfold entry at h;split at h
   · contradiction
   exact member (List.mem_of_getElem? h)

theorem accessSlot {k : Loc} (h : k ∈ table d.fields) :
   LedgerVM.Source.locate d.env.fields d.arity (d.index k) = some k := by
   have b := List.idxOf_lt_length_iff.mpr h
   simp only [LedgerVM.Source.locate,index,env,show ¬ d.arity + (table d.fields).idxOf k < d.arity by omega,ite_false,
     Nat.add_sub_cancel_left]
   exact List.getElem?_eq_some_iff.mpr ⟨b,List.getElem_idxOf b⟩

theorem notLocal {i k} (h : d.entry i = none) (mem : k ∈ table d.fields) :
    i ≠ d.index k := by
   intro eq;subst i
   cases (d.absentAt h).symm.trans (d.accessSlot mem)

theorem start (ys : Input) (state : Store Word) :
    Represents d (d.locals ys) state
       (LedgerVM.Source.slots (table d.fields) d.arity ys state) := by
    constructor
    · intro i h
      rw [locals,LedgerVM.Source.slots]
      by_cases t : i < d.arity
      · simp only [t,ite_true]
      have missing := d.absentAt h
      simp only [LedgerVM.Source.locate,t,ite_false,env] at missing
      rw [ite_eq_right t,ite_eq_right t,missing];rfl
    · intro k h
      have there := d.accessSlot h
      have notLt : ¬ d.index k < d.arity := by unfold index;omega
      simp only [LedgerVM.Source.locate,notLt,ite_false,env] at there
      rw [LedgerVM.Source.slots,ite_eq_right notLt,there];rfl

theorem recordLocal {s p u i} (ok : d.Represents s p u) (none : d.entry i = .none)
    (v : Word) : d.Represents (record s i v) p (record u i v) := by
   constructor
   · intro j f; rw [record,record,ok.localMatch j f]
   intro k h; rw [record,ite_eq_right (d.notLocal none h),ok.stored k h]

theorem recordSlot {s p u k} (ok : d.Represents s p u) (mem : k ∈ table d.fields)
   (v : Word) : d.Represents s (put p k v) (record u (d.index k) v) := by
    constructor
    · intro i h;rw [record,ite_eq_right (Ne.symm (d.notLocal h mem)),ok.localMatch i h]
    intro j m; rw [record,put,ok.stored j m]
    by_cases eq : j = k
    · subst j;rw [ite_eq_left rfl,ite_eq_left rfl]
    have ne : d.index k ≠ d.index j := by
       intro clash
       have yes := d.accessSlot mem
       rw [clash,d.accessSlot m] at yes
       exact eq (Option.some.inj yes)
    rw [ite_eq_right ne,ite_eq_right eq]

def reference (i : Nat) : Expr :=
   match d.entry i with
   | none => .ref i
   | some f => f.part.get (d.index f.key)

theorem referenceLaw {v w u} (ok : d.Represents v w u) (i : Nat) :
    (d.reference i).run u = .ok (d.visible v w i) := by
   rw [reference,visible]
   cases h : d.entry i with
   | none => exact congrArg Except.ok (ok.localMatch i h)
   | some f => simp only [lowerRead,ok.stored _ (d.fieldMember h)]

def code : Expr → Expr
   | .ref i => d.reference i
   | .lit v => .lit v
   | .unary k x => .unary k (code x)
   | .binary k x y => .binary k (code x) (code y)
   | .test c l r => .test (code c) (code l) (code r)

theorem expression {v w u} (ok : d.Represents v w u) (e : Expr) :
    (d.code e).run u = e.run (d.visible v w) := by
    induction e
    case ref i => exact d.referenceLaw ok i
    all_goals simp only [code,Expr.run, *]

theorem resultList {v w u} (ok : d.Represents v w u) (es : List Expr) :
    Width.columns u (es.map d.code) = Width.columns (d.visible v w) es := by
    induction es with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,Width.columns,Width.columns,d.expression ok,ih]

end World
end Packing
end Language
end LedgerVM

end
