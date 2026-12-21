import VerifiedCompiler.Arithmetic.Masks

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM FromSource
namespace Path

/-! Normalize independent implementations of the calldata length
guard. A three-byte prefix may hit a selector ending in zero; the
absence of the final byte does not imply a selector mismatch. -/

def short : Signal := .binary .lt width (.literal 4)

def lengthCut : Signal → Option Nat
   | .binary .lt x (.literal k)
   | .binary .gt (.literal k) x => if x = width then some k.toNat else none
   | _ => none

theorem widthValue (a : Input) {c : Signal} {n : Nat}
   (hit : lengthCut c = some n) :
    c.eval a = flagWord ((width.eval a).toNat < n) := by
   unfold lengthCut at hit
   split at hit <;> try contradiction
   all_goals
     split at hit <;> try contradiction
     next h =>
       cases hit
       subst_vars
       exact ltTest _ _

def knownLength (tiny : Bool) (c : Signal) : Bool :=
  match lengthCut c with
  | none => false
  | some k => if tiny then decide (4 ≤ k) else decide (k ≤ 4)

def Narrow (a : Input) (tiny : Bool) :=
    if tiny then (width.eval a).toNat < 4 else 4 ≤ (width.eval a).toNat

theorem implied (a : Input) (t : Bool) (h : Narrow a t) {c : Signal}
    (k : knownLength t c = true) :
    if t then c.eval a ≠ 0 else c.eval a = 0 := by
   unfold knownLength at k
   split at k <;> try contradiction
   next m hit =>
     rw [widthValue a hit]
     cases t
     · have ge : 4 ≤ (width.eval a).toNat := h
       have small : m ≤ 4 := of_decide_eq_true k
       exact ite_eq_right (by omega)
     · have lt : (width.eval a).toNat < 4 := h
       have large : 4 ≤ m := of_decide_eq_true k
       change flagWord _ ≠ 0
       rw [flagWord,ite_eq_left (Nat.lt_of_lt_of_le lt large)]
       decide
def prune (t : Bool) : Tree → Tree
  | .halt h => .halt h
  | .ask c l r =>
      if knownLength t c then
        if t then prune t l else prune t r
      else .ask c (prune t l) (prune t r)

theorem pruned (a : Input) (t : Bool) (h : Narrow a t) (tr : Tree) :
    (prune t tr).eval a = tr.eval a := by
   induction tr with
   | halt => rfl
   | ask c l r il ir =>
      rw [prune];split
      next k =>
         have flag := implied a t h k
         cases t
         · change c.eval a = 0 at flag
           simpa only [Bool.false_eq_true,ite_false,Tree.eval,flag,ite_true] using ir
         · change c.eval a ≠ 0 at flag
           simpa only [Tree.eval,flag,ite_false,ite_true] using il
      rw [Tree.eval,Tree.eval,il,ir]

def splitLength (tr : Tree) := Tree.ask short (prune true tr) (prune false tr)

theorem shortPreserved (a : Input) (tr : Tree) : (splitLength tr).eval a = tr.eval a := by
   rw [splitLength,Tree.eval,widthValue (n:=4) a (c:=short) (by decide),flagWord]
   by_cases h : (width.eval a).toNat < 4
   · rw [ite_eq_left h,ite_eq_right (by decide)]
     exact pruned a true h tr
   rw [ite_eq_right h,ite_eq_left rfl]
   exact pruned a false (Nat.le_of_not_lt h) tr

def separate : Rewrite := ⟨splitLength,shortPreserved⟩
/-! Routes are untrusted hints. A certificate cannot provide its own
tree, choice of equivalence relation or source description. -/
inductive Method where
   | basic (r : Route)
   | projected (mask before reorder : Bool)
   | split (numericOnly mask : Bool)

def Method.decoder : Method → Selection
   | .basic r => r.pick
   | .projected b _ _ => allWidths b
   | .split reduced b => if reduced then numeric b else allWidths b

def polished : Rewrite := ⟨simplify,fun _ _ => by rw [simplify,Marks.preserved,Polish.same]⟩

def prepare := (projectMask.thenDo sortedRewrite).thenDo (polished.thenDo separate)
def normalizeWidth (hints : List Shape) := (projectMask.thenDo (preprocess hints)).thenDo prepare

def Method.accepts (hints : List Shape) (depth : Nat) (x y : Tree) : Method → Bool
   | .basic .plain => compatible hints depth x y
   | .basic .sliced => relation hints depth x y
   | .basic (.ordered _) => established hints depth x y
   | .projected _ before sort => projectedBoth before sort hints depth x y
   | .split _ _ => agrees depth (prepare.transform x) ((normalizeWidth hints).transform y)

theorem validate (m : Image) {l steps depth hints x y} (r : Method)
    (front : sourceTree (target r.decoder) m.source l = some x)
    (code : nativeTree m l steps = some y)
    (same : Method.accepts hints depth x y r = true) :
    Preserves sourceModel m := by
    cases r with
    | basic r =>
      cases r
      · exact approveTrace (numeric false) (hints:=hints) (depth:=depth) front code same
      · exact matchesCode (numeric true) (hints:=hints) (depth:=depth) front code same
      next mask => exact orderCert (routes mask) (hints:=hints) (depth:=depth) front code same
    | projected mask before reorder =>
      exact lifted (p:=allWidths mask) (hints:=hints) (j:=depth)
        (before:=before) (sort:=reorder) front code same
    | split h b =>
       exact joined (target (Method.split h b).decoder) prepare (normalizeWidth hints)
          (j:=depth) front code same
structure Variant where
   method : Method
   slots : Layout
   hints : List Shape
   fuel : Nat
   depth : Nat

def verifies (p : Variant) (m : Image) : Bool :=
   match sourceTree (target p.method.decoder) m.source p.slots,nativeTree m p.slots p.fuel with
   | some a, some b => Method.accepts p.hints p.depth a b p.method
   | _,_ => false

theorem checked {p : Variant} {m : Image} (yes : verifies p m = true) :
    Preserves sourceModel m := by
   unfold verifies at yes
   split at yes
   next a b parsed followed =>
      exact validate m (hints:=p.hints) (depth:=p.depth) p.method parsed followed yes
   contradiction

def exactObject (p : Variant) (wanted offered : Image) :=
   Sealed.identical wanted offered && verifies p offered

theorem exactClaim {p want offered} (ok : exactObject p want offered = true) :
    want = offered ∧ Preserves sourceModel want := by
   obtain ⟨pins,covered⟩ := (Bool.and_eq_true _ _).mp ok
   cases Sealed.exactBytes.mp pins
   exact ⟨rfl,checked covered⟩

theorem excluded {m e x y} (loss : Loss sourceModel m e x y)
    (p : Variant) (other : Image) (file : m.source = other.source)
    (runtime : m.target.code = other.target.code) :
    verifies p other = false := by
   cases how : verifies p other with
   | false => rfl
   | true => exact (disjoint loss file (checked how) runtime).elim
end Path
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
open WordVM FromSource
namespace Path

/-! Check compact rows as actual data. A failed check has no
positive meaning, including when another compiler can emit a good result. -/

def alternative (pad : Bool) (n : Size) (x y : Signal) :=
   Instruction.trap (Harvest.Quotient.exceeds x y) 17
     (smallCheck pad n (.binary .mul x y))

theorem alternateOK (pad : Bool) (n : Size) (x y : Signal) (a : Input) :
   (alternative pad n x y).run a =
     Math.unsigned n false (x.eval a).toNat (y.eval a).toNat .mul := by
    rw [←unsignedWide pad n x y a,alternative,multiplyChecked]
    have same : (Harvest.Quotient.exceeds x y).eval a = (lostHigh x y).eval a := by
       rw [needsHigh]
       refine (mulOverflow (x.eval a) (y.eval a)).trans ?_
       apply flagCongr
       exact Nat.not_lt.symm
    rw [Instruction.run,Instruction.run,same]

def viaQuotient (pad : Bool) : Selection where
   attempt _ op x y := match op with
     | .uint n false .mul => some (alternative pad n x y)
     | _ => none
   law a _ _ op x y p h := by
      cases op <;> try contradiction
      case uint n wrap k =>
        cases k <;> cases wrap <;> try contradiction
        cases h;exact alternateOK pad n x y a

def changeBasis (pad : Bool) : Selection := (viaQuotient pad).orElse (allWidths pad)

def validateWide (pad lengthTest : Bool) (p : Variant) (m : Image) : Bool :=
   match sourceTree (target (changeBasis pad)) m.source p.slots,
         nativeTree m p.slots p.fuel with
   | some a,some b =>
      if lengthTest then agrees p.depth (prepare.transform a) ((normalizeWidth p.hints).transform b)
      else projectedBoth true true p.hints p.depth a b
   | _,_ => false

theorem coveredWide {pad lengthTest : Bool} {p : Variant} {m : Image}
   (h : validateWide pad lengthTest p m = true) : Preserves sourceModel m := by
   unfold validateWide at h
   split at h
   next a b parsed code =>
      split at h
      · exact joined (target (changeBasis pad)) prepare (normalizeWidth p.hints)
          (j:=p.depth) parsed code h
      exact lifted (hints:=p.hints) (j:=p.depth) (before:=true) (sort:=true)
         parsed code h
   contradiction

inductive Hint where
   | one (mode : Method)
   | widened (pad lengthTest : Bool)

def Hint.run (slots : Layout) (hs : List Shape) (n j : Nat) (m : Image) : Hint → Bool
    | .one mode => verifies ⟨mode,slots,hs,n,j⟩ m
    | .widened pad separate => validateWide pad separate ⟨.basic .plain,slots,hs,n,j⟩ m

theorem snap {slots hs n j m h} (ok : Hint.run slots hs n j m h = true) :
    Preserves sourceModel m := by
    cases h with
    | one mode => exact checked (p:=⟨mode,slots,hs,n,j⟩) ok
    | widened pad test =>
      exact coveredWide (pad:=pad) (lengthTest:=test) (p:=⟨.basic .plain,slots,hs,n,j⟩) ok
/-! All paths end in the same observation relation. Keep the
actual target in the row, so no theorem over an interpreter-generated
answer can substitute for a theorem over the claimed output. -/
structure Payload where
    creation : Bytes
    runtime : Bytes
    gas : Nat
    work : Nat

def Payload.image (s : Bytes) (p : Payload) : Image :=
    ⟨s,⟨p.creation,p.runtime⟩,⟨p.gas,p.work⟩⟩

structure Record where
   src : Bytes
   slots : Layout
   hints : List Shape
   steps : Nat
   depth : Nat
   direct : Payload
   plain : Hint × Payload
   gas : Hint × Payload
   size : Hint × Payload

namespace Record
def checkTarget (q : Record) (t : Hint × Payload) :=
    Hint.run q.slots q.hints q.steps q.depth (t.2.image q.src) t.1

def verify (q : Record) : Bool :=
    exactEmission (q.direct.image q.src) &&
    q.checkTarget q.plain && q.checkTarget q.gas && q.checkTarget q.size

def out (q : Record) : Outputs :=
   ⟨q.direct.image q.src,q.plain.2.image q.src,q.gas.2.image q.src,q.size.2.image q.src⟩

def Claim (q : Record) :=
    Emitted q.out.emitted ∧ SameInput q.out ∧
    Preserves sourceModel q.out.plain ∧ Preserves sourceModel q.out.gas ∧
    Preserves sourceModel q.out.size ∧ Common q.out

theorem accepted (q : Record) (h : q.verify = true) : q.Claim := by
   simp only [verify,Bool.and_eq_true,checkTarget] at h
   obtain ⟨⟨⟨a,x⟩,y⟩,z⟩ := h
   have direct := emittedHere a
   have plain := snap x
   have gas := snap y
   have size := snap z
   refine ⟨direct,⟨rfl,rfl,rfl⟩,plain,gas,size,?_⟩
   obtain ⟨d,read,protocol,_⟩ := direct.2.2.1 (profile 55555) (realized _)
   refine ⟨d,read,protocol,?_⟩
   intro m mem
   simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl|rfl|rfl|rfl
   · exact sameBehavior read rfl direct.2.2.1
   · exact sameBehavior read rfl plain
   · exact sameBehavior read rfl gas
   exact sameBehavior read rfl size
end Record

def CertifiedRows (rows : List Record) := ∀ q ∈ rows, q.Claim

theorem batchLaw {rows : List Record} (valid : rows.all Record.verify = true) :
    CertifiedRows rows :=
    fun q member => q.accepted (List.all_eq_true.mp valid q member)
end Path
end Width
end Language
end LedgerVM

end
