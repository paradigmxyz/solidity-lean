import VerifiedCompiler.Arithmetic.Normalize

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

def route (kit : Strategy) (l : Layout) (paid : Bool) (p : Method) : Tree :=
   if paid && !p.payable then rejectCall else
     let t := gates (entry (kit.rules p.args) l p) 0 p.args
     if p.args.length == 0 && Select.low p.label.key != 0 then t
     else .ask (.binary .lt width (.literal (Series.w p.core.decl.lower.handler.minBytes))) rejectCall t

def branchTable (kit : Strategy) (l : Layout) (paid : Bool) : List Method → Tree
  | [] => rejectCall
  | p::ps =>
    .ask (.binary .eq (.literal p.label.key) headKey) (route kit l paid p)
         (branchTable kit l paid ps)

def router (kit : Strategy) (c : Contract) :=
   contractTests (.ask coin
      (if c.methods.any Method.payable then branchTable kit c.layout true c.methods else rejectCall)
      (branchTable kit c.layout false c.methods))

theorem sameRoute (kit : Strategy) {l : Layout} (ok : l.Valid) (paid : Bool) (p : Method)
    (sized : p.core.sized = true) (w : Journal) (e : Env) :
    (route kit l paid p).eval (atEntry l w e) =
      (compactRoute l paid p.core).eval (atEntry l w e) := by
   have fit : p.args.length ≤ bottom := (of_decide_eq_true sized).2
   have em (take : accepts (Tape.args e.input) 0 p.args = true) : (entry (kit.rules p.args) l p).eval (atEntry l w e) =
       (Symbolic.method l p.core.decl).eval (atEntry l w e) := by
      rw [executed ok (kit.rules p.args) _ fit _ _ (kit.justifies l w e p.args fit take),Symbolic.body ok p.core.decl fit]
      have rel : LedgerVM.Source.method l p.core.decl = p.action l := congrArg Port.body (ports l p)
      rw [rel]
   have gate : (gates (entry (kit.rules p.args) l p) 0 p.args).eval (atEntry l w e) =
        (gates (Symbolic.method l p.core.decl) 0 p.args).eval (atEntry l w e) := by
        rw [screened _ _ _ _ _ _ (by omega),screened _ _ _ _ _ _ (by omega)]
        split
        next valid => exact em valid
        rfl
   unfold route compactRoute
   change (if paid && !p.payable then rejectCall else
       if p.args.length == 0 && Select.low p.label.key != 0 then gates (entry (kit.rules p.args) l p) 0 p.args
       else Tree.ask (.binary .lt width (.literal (Series.w p.core.decl.lower.handler.minBytes))) rejectCall
         (gates (entry (kit.rules p.args) l p) 0 p.args)).eval _ =
       (if paid && !p.payable then rejectCall else
       if p.args.length == 0 && Select.low p.label.key != 0 then gates (Symbolic.method l p.core.decl) 0 p.args
       else Tree.ask (.binary .lt width (.literal (Series.w p.core.decl.lower.handler.minBytes))) rejectCall
         (gates (Symbolic.method l p.core.decl) 0 p.args)).eval _
   cases h : paid && !p.payable
   · simp only [Bool.false_eq_true,ite_false]
     split
     · exact gate
     rw [Tree.eval,Tree.eval,gate]
   rfl

theorem sameTable (kit : Strategy) {l : Layout} (ok : l.Valid) (paid : Bool) (ps : List Method)
    (sized : (ps.map Method.core).all Entry.sized = true) (w : Journal) (e : Env) :
    (branchTable kit l paid ps).eval (atEntry l w e) =
       (compactTable l paid (ps.map Method.core)).eval (atEntry l w e) := by
   induction ps with
   | nil => rfl
   | cons p ps ih =>
      obtain ⟨valid,tail⟩ := (Bool.and_eq_true _ _).mp sized
      rw [branchTable,List.map_cons,compactTable,Tree.eval,Tree.eval,sameRoute kit ok paid p valid,ih tail]
      rfl

theorem routed (kit : Strategy) (p : Contract)
    (good : eligible p.layout (p.methods.map Method.core) = true)
    (w : Journal) (e : Env) :
   (router kit p).eval (atEntry p.layout w e) =
      (plan p.core).eval (atEntry p.layout w e) := by
   have valid : p.layout.Valid := (interface good).1
   have all : (p.methods.map Method.core).all Entry.sized = true :=
     ((Bool.and_eq_true _ _).mp good).2
   rw [router,plan,reduced,reduced,Contract.core,compactDispatch,Tree.eval,Tree.eval]
   simp only [List.any_map,Function.comp_def,show (fun p : Method => p.core.payable) = Method.payable from rfl]
   split
   · exact sameTable kit valid _ _ all w e
   split
   · exact sameTable kit valid _ _ all w e
   rfl

def foldProgram (kit : Strategy) : Program → Tree
   | .typed c => router kit c
   | .base p => plan p

def fused (kit : Strategy) (parse : Parser) : Circuit (source parse) where
   tree := foldProgram kit
   admissible p := eligible p.core.layout p.core.entries
   proof p ok := by
      obtain ⟨prot,sem⟩ := (build parse).proof p ok
      refine ⟨prot,?_⟩
      intro e w size
      have old := sem e w size
      simp only [build,source] at old ⊢
      cases p with
      | base => exact old
      | typed c =>
          rw [foldProgram]
          change (router kit c).eval (atEntry c.layout w e) = _
          rw [routed kit c ok]
          exact old

theorem complete (kit : Strategy) (parse : Parser) : Guarantee (fused kit parse) :=
    every _

def shapesOf : Nat → List ScalarType → List Shape
   | _,[] => []
   | i,t::ts => ⟨t,readIndex i⟩::shapesOf (i+1) ts

theorem abiFacts (l : Layout) (e : Env) (w : Journal) (i : Nat)
   (ts : List ScalarType) (fit : i+ts.length ≤ bottom)
   (ok : accepts (Tape.args e.input) i ts = true) :
     Admitted (atEntry l w e) (shapesOf i ts) := by
   induction ts generalizing i with
   | nil => intro y mem;cases mem
   | cons t ts ih =>
     intro y mem
     rw [shapesOf] at mem
     rw [List.length_cons] at fit
     rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
     rcases List.mem_cons.mp mem with rfl|tail
     · simp only [readIndexValue _ _ _ _ (show i < bottom by omega),ok.1]
     exact ih _ (by omega) ok.2 y tail

def known (hs : List Shape) (t : ScalarType) (x : Signal) : Bool :=
    hs.any fun h => decide (t = h.ty ∧ x = h.x)

theorem verified {a : Input} {hs : List Shape} {t : ScalarType} {x : Signal}
    (valid : Admitted a hs) (yes : known hs t x = true) : canonical t (x.eval a) := by
   obtain ⟨h,mem,pr⟩ := List.any_eq_true.mp yes
   obtain ⟨rfl,rfl⟩ := of_decide_eq_true pr
   exact valid h mem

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

/-! An optimization may only *remove* an arithmetic check using
    established facts. Different panics have to be tested in order.
    Several conditions can lead to the same panic without introducing
    a machine-level expression for the error code. -/

inductive Instruction where
   | done (v : Signal)
   | trap (test : Signal) (why : Word) (next : Instruction)

def Instruction.go (k : Continuation) : Instruction → Tree
   | .done x => k x
   | .trap t w z => .ask t (.halt (.panic (.literal w))) (z.go k)

def Instruction.run (a : Input) : Instruction → Scalar
   | .done x => .ok (x.eval a)
   | .trap t w z => if t.eval a = 0 then z.run a else .error w

theorem emitted (p : Instruction) (a : Input) {k j} (ok : Rel a k j) :
   (p.go k).eval a = applyVal j (p.run a) := by
   induction p with
   | done => exact ok _
   | trap t why rest ih =>
      rw [Instruction.go,Tree.eval,Instruction.run,ih]
      split <;> rfl

theorem trapCase {a : Input} {t : Signal} {p : Prop} [Decidable p]
    (hit : t.eval a = flagWord p) (w : Word) (z : Instruction) :
    (Instruction.trap t w z).run a = if p then .error w else z.run a := by
   rw [Instruction.run,hit,flagWord]
   split
   · rw [ite_eq_right (by decide)]
   rw [ite_eq_left rfl]

abbrev Tactic := List Shape → TwoOp → Signal → Signal → Option Instruction

structure Selection where
   attempt : Tactic
   law : ∀ a hs, Admitted a hs → ∀ op x y p,
      attempt hs op x y = some p →
        p.run a = op.run (x.eval a) (y.eval a)

def Selection.orElse (first second : Selection) : Selection where
   attempt hs op x y := first.attempt hs op x y <|> second.attempt hs op x y
   law a hs ok op x y p hit := by
      cases h : first.attempt hs op x y with
      | none =>
         simp only [h] at hit
         exact second.law a hs ok op x y p hit
      | some z =>
         rw [h] at hit
         exact first.law a hs ok op x y p (h.trans hit)

def generate (p : Selection) (backup : Kit) (hs : List Shape) : Rule where
   step op x y k :=
     match p.attempt hs op x y with
     | none => (reference backup).step op x y k
     | some s => s.go k
   valid a := Admitted a hs
   exactStep a ok op x y k j rel := by
      cases u : p.attempt hs op x y with
      | none => exact standard a backup op x y rel
      | some s => rw [emitted _ _ rel,p.law a hs ok op x y s u]

def strategy (p : Selection) (backup : Kit := small) : Strategy where
   rules types := generate p backup (shapesOf 0 types)
   justifies _ _ _ _ n ready := abiFacts _ _ _ _ _ (by omega) ready

def target (p : Selection) := Path.fused (strategy p) file

theorem correctness (p : Selection) : Guarantee (target p) :=
    Path.complete _ _

theorem approveTrace (p : Selection) {m : Image} {slots : Layout} {steps depth : Nat}
    {hints : List Shape} {x y : Tree}
    (src : sourceTree (target p) m.source slots = some x)
    (trace : nativeTree m slots steps = some y)
    (equal : compatible hints depth x y = true) :
    Preserves sourceModel m := bothWays _ _ src trace equal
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

/-! For unsigned values, emit payload and direct overflow control flow.
    No producer supplied bound enters these inequalities. -/

theorem fitsPlus (n : Size) (h : n.val < 31) {x y : Word}
    (u : canonical (.uint n) x) (v : canonical (.uint n) y) :
    x.toNat + y.toNat < 2^256 := by
   have width : bits n ≤ 255 := by unfold bits;omega
   have upper : 2^bits n ≤ (2^255:Nat) := Nat.pow_le_pow_right (by decide) width
   rw [canonical] at u v
   omega

theorem fitsTimes (n : Size) (h : n.val < 16) {x y : Word}
    (u : canonical (.uint n) x) (v : canonical (.uint n) y) :
    x.toNat * y.toNat < 2^256 := by
   rw [canonical] at u v
   have b := Nat.mul_lt_mul_of_pos_left v (Nat.two_pow_pos (bits n))
   have le := Nat.mul_le_mul_right y.toNat (Nat.le_of_lt u)
   apply Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt le b)
   rw [←Nat.pow_add]
   exact Nat.pow_le_pow_right (by decide) (by unfold bits;omega)

def retain (maskResult : Bool) (n : Size) (x : Signal) :=
   if maskResult then cleaned (.uint n) x else x

def smallCheck (maskResult : Bool) (n : Size) (x : Signal) : Instruction :=
   .trap (.binary .lt (.literal (lowMask (bits n))) x) 17 (.done (retain maskResult n x))

theorem cropped (a : Input) (v : Signal) (n : Size) (maskResult : Bool)
    (fit : (v.eval a).toNat < modulus n) :
    (retain maskResult n v).eval a = v.eval a := by
   unfold retain; split
   · rw [narrowedSignal,tidy,noDirt _ _ fit]
   rfl

theorem smallCheckLaw (a : Input) (v : Signal) (m : Nat)
   (n : Size) (maskResult : Bool) (value : v.eval a = Series.w m)
   (fit : m < 2^256) :
   (smallCheck maskResult n v).run a = finish n false m := by
   rw [smallCheck,Instruction.run]
   change (if Evm.lt (lowMask (bits n)) (v.eval a) = 0 then _ else _) = _
   have law := above (bitsFit n).1 (v.eval a)
   have h := natWord m fit
   by_cases small : m < modulus n
   · have eq : (v.eval a).toNat < modulus n := by rw [value,h];exact small
     rw [ite_eq_left (law.mpr eq),Instruction.run,cropped _ _ _ _ eq,value,finish,
         ite_eq_left (by simp only [small,decide_true,Bool.or_true]),Nat.mod_eq_of_lt small]
   have bad : Evm.lt (lowMask (bits n)) (v.eval a) ≠ 0 :=
      fun zero => small (by have pr := law.mp zero; rw [value,h] at pr; exact pr)
   rw [ite_eq_right bad,finish,ite_eq_right (by simp [small])]

theorem sameTop (wrap : Bool) (r : Scalar) : down 31 wrap r = r := by
   cases r with
   | error => rfl
   | ok v =>
       have ok : v.toNat < modulus 31 := v.isLt
       cases wrap <;> simp only [down,ite_true,Bool.false_eq_true,ite_false,noDirt _ _ ok,ok]

def asUInt : Math → UIntOp
    | .add => .add
    | .sub => .sub
    | .mul => .mul
    | .div => .div
    | .mod => .mod

theorem wordAnswer (k : Math) (wrap : Bool) (x y : Word) :
   UIntOp.apply wrap (asUInt k) x y = k.unsigned 31 wrap x.toNat y.toNat := by
   cases k
   · exact (sameTop wrap _).symm.trans (sumLaw 31 wrap x y)
   · exact (sameTop wrap _).symm.trans (differenceLaw 31 wrap x y)
   · exact (sameTop wrap _).symm.trans (productLaw 31 wrap x y)
   all_goals
     have eq : y.toNat = 0 ↔ y = 0 := BitVec.toNat_inj (x:=y) (y:=(0:Word))
     simp only [asUInt,UIntOp.apply,UIntOp.issue,UIntOp.result,WordVM.decode,Math.unsigned,eq]
     split <;> rfl

def quotient (rem : Bool) (x y : Signal) :=
    Instruction.trap y.no 18 (.done (.binary (if rem then .mod else .div) x y))

def subChecked (maskResult : Bool) (n : Size) (x y : Signal) :=
    Instruction.trap (.binary .lt x y) 17 (.done (retain maskResult n (.binary .sub x y)))

def whole (wrap : Bool) (x y : Signal) : Math → Instruction
   | .add =>
      let z := Signal.binary .add x y
      if wrap then .done z else .trap (.binary .lt z x) 17 (.done z)
   | .sub => if wrap then .done (.binary .sub x y) else subChecked false 31 x y
   | .mul =>
      let z := Signal.binary .mul x y
      if wrap then .done z else
        .trap (.binary .mul y.yes (.binary .gt x (.binary .div (.literal full) y))) 17 (.done z)
   | .div => quotient false x y
   | .mod => quotient true x y

theorem quotientLaw (a : Input) (x y : Signal) (rem : Bool) (n : Size) (w : Bool) :
    (quotient rem x y).run a =
       (if rem then Math.mod else Math.div).unsigned n w (x.eval a).toNat (y.eval a).toNat := by
   have test : (y.eval a).toNat = 0 ↔ y.eval a = 0 := BitVec.toNat_inj (x:=y.eval a) (y:=(0:Word))
   rw [quotient,trapCase (Signal.negative a y)]
   by_cases zero : y.eval a = 0
   · cases rem <;> simp only [zero,ite_true,Bool.false_eq_true,ite_false,Math.unsigned] <;> rfl
   rw [ite_eq_right zero,Instruction.run]
   cases rem
   · simp only [Bool.false_eq_true,ite_false,Math.unsigned,mt test.mp zero]
     exact congrArg Except.ok (UIntOp.lowered a .div x y)
   simp only [ite_true,Math.unsigned,mt test.mp zero]
   have law := UIntOp.lowered a .mod x y
   rw [UIntOp.result,ite_eq_right zero] at law
   exact congrArg Except.ok law
theorem wholeLaw (a : Input) (x y : Signal) (k : Math) (w : Bool) :
    (whole w x y k).run a = k.unsigned 31 w (x.eval a).toNat (y.eval a).toNat := by
   cases k
   case div => exact quotientLaw a x y false 31 w
   case mod => exact quotientLaw a x y true 31 w
   all_goals rw [←wordAnswer];cases w
   all_goals try rfl
   · have flag : (Signal.binary .lt (.binary .add x y) x).eval a =
          flagWord (carryAdd (x.eval a) (y.eval a)) := addOverflow _ _
     simp only [whole,Bool.false_eq_true,ite_false,trapCase flag,asUInt,UIntOp.apply,UIntOp.issue]
     split <;> rfl
   · have flag : (Signal.binary .lt x y).eval a =
          flagWord ((x.eval a).toNat < (y.eval a).toNat) := ltTest _ _
     simp only [whole,Bool.false_eq_true,ite_false,subChecked,trapCase flag,asUInt,
          UIntOp.apply,UIntOp.issue]
     split <;> rfl
   · have flag : (Signal.binary .mul y.yes (.binary .gt x (.binary .div (.literal full) y))).eval a =
          flagWord (carryMul (x.eval a) (y.eval a)) := mulOverflow _ _
     simp only [whole,Bool.false_eq_true,ite_false,trapCase flag,asUInt,UIntOp.apply,UIntOp.issue]
     split <;> rfl

theorem subLawChecked (a : Input) (x y : Signal) (n : Size) (maskResult : Bool)
    (good : canonical (.uint n) (x.eval a)) :
    (subChecked maskResult n x y).run a =
       Math.unsigned n false (x.eval a).toNat (y.eval a).toNat .sub := by
   have flag : (Signal.binary .lt x y).eval a =
          flagWord ((x.eval a).toNat < (y.eval a).toNat) := ltTest _ _
   simp only [subChecked,trapCase flag,Math.unsigned,delta,Bool.false_eq_true,ite_false]
   split
   · rfl
   next safe =>
      let z := Signal.binary .sub x y
      have v : z.eval a = x.eval a - y.eval a := rfl
      have val := difference (x.eval a) (y.eval a) (Nat.le_of_not_gt safe)
      have fit : (x.eval a).toNat - (y.eval a).toNat < modulus n :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) good
      have small : (z.eval a).toNat < modulus n := by rw [v,val];exact fit
      rw [Instruction.run,cropped a z _ _ small,finish,ite_eq_left (by simp [fit]),
         Nat.mod_eq_of_lt fit,←val,v,Series.w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
def wrapUInt (n : Size) (op : UIntOp) (x y : Signal) :=
   Instruction.done (cleaned (.uint n) (op.lower x y))

theorem unsignedWrap (n : Size) (op : UIntOp) (x y : Signal) (a : Input)
    (ok : op = .add ∨ op = .sub ∨ op = .mul) :
    (wrapUInt n op x y).run a =
       down n true (op.apply true (x.eval a) (y.eval a)) := by
   rw [wrapUInt,Instruction.run,narrowedSignal,UIntOp.lowered]
   rcases ok with rfl|rfl|rfl <;> rfl

def uint (pad : Bool) (hs : List Shape) (n : Size) (w : Bool)
    (k : Math) (x y : Signal) : Option Instruction :=
   if n = 31 then some (whole w x y k) else
   match k with
   | .div => some (quotient false x y)
   | .mod => some (quotient true x y)
   | .add =>
      if w then some (wrapUInt n .add x y)
      else if known hs (.uint n) x && known hs (.uint n) y then
         some (smallCheck pad n (.binary .add x y)) else none
   | .sub =>
      if w then some (wrapUInt n .sub x y)
      else if known hs (.uint n) x then some (subChecked pad n x y) else none
   | .mul =>
      if w then some (wrapUInt n .mul x y)
      else if n.val < 16 && known hs (.uint n) x && known hs (.uint n) y then
        some (smallCheck pad n (.binary .mul x y)) else none

theorem uintLaw (pad : Bool) {hs : List Shape} {a : Input} (safe : Admitted a hs)
    (n : Size) (w : Bool) (k : Math) (x y : Signal) (p : Instruction)
    (ok : uint pad hs n w k x y = some p) :
    p.run a = k.unsigned n w (x.eval a).toNat (y.eval a).toNat := by
   unfold uint at ok
   split at ok
   next fullSize =>
      subst n
      cases ok
      exact wholeLaw a x y k w
   next smaller =>
     cases k <;> dsimp only at ok
     case div => cases ok;exact quotientLaw _ _ _ false _ _
     case mod => cases ok;exact quotientLaw _ _ _ true _ _
     all_goals cases w <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ok
     case add.true =>
        cases ok
        exact (unsignedWrap n .add x y a (Or.inl rfl)).trans (sumLaw n true _ _)
     case sub.true =>
        cases ok
        exact (unsignedWrap n .sub x y a (Or.inr (Or.inl rfl))).trans (differenceLaw n true _ _)
     case mul.true =>
        cases ok
        exact (unsignedWrap n .mul x y a (Or.inr (Or.inr rfl))).trans (productLaw n true _ _)
     all_goals split at ok <;> try contradiction
     all_goals cases ok
     · rename_i inputs
       obtain ⟨u,v⟩ := (Bool.and_eq_true _ _).mp inputs
       have short : n.val < 31 := by
          have : n.val ≠ 31 := fun eq => smaller (Fin.ext eq)
          omega
       exact smallCheckLaw a _ _ n pad
           (wordSum (x.eval a) (y.eval a)).symm
           (fitsPlus n short (verified safe u) (verified safe v))
     · rename_i u
       exact subLawChecked a x y n pad (verified safe u)
     · rename_i inputs
       simp only [Bool.and_eq_true,decide_eq_true_eq] at inputs
       exact smallCheckLaw a _ _ n pad
          (wordProduct (x.eval a) (y.eval a)).symm
          (fitsTimes n inputs.1.1 (verified safe inputs.1.2) (verified safe inputs.2))

def selectUint (pad : Bool) : Selection where
   attempt hs op x y := match op with
     | .uint n w k => uint pad hs n w k x y
     | _ => none
   law a hs ok op x y p hit := by
      cases op <;> try contradiction
      exact uintLaw pad ok _ _ _ _ _ p hit

end Path
end Width
end Language
end LedgerVM

end
