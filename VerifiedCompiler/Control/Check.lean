import VerifiedCompiler.Control.Loop

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Flow
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

/-! A concrete negative requires a true runtime exit. A timeout,
incompletely modeled opcode, or changed module cannot satisfy it.
Literal source and target trees are untrusted cuts checked separately. -/
def difference (slots : Layout) (x y : Tree) (e : Env) (want got : Observation) : Bool :=
   decide (e.address = Found.sampleAddress ∧ e.input.length < 2^256) &&
   !compareReply want got &&
   compareReply (x.eval (atEntry slots Found.initial e)) want &&
   compareReply (y.eval (atEntry slots Found.initial e)) got

theorem negative {α} {f : Front α} (engine : Circuit f) {m : Image}
    {slots x y n e want got}
    (front : sourceTree engine m.source slots = some x)
    (traced : nativeTree m slots n = some y)
    (proof : difference slots x y e want got = true) :
    Loss f.read m e want got := by
   simp only [sourceTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at front
   obtain ⟨p,src,_,ready,_,layout,tree⟩ := front
   have good : engine.admissible p = true := by split at ready <;> first | assumption | contradiction
   have form : (f.semantics p).layout = slots := by split at layout <;> first | assumption | contradiction
   cases tree
   subst slots
   obtain ⟨protocol,correct⟩ := engine.proof p good
   have start : f.read m.source = some (f.semantics p) := by rw [Front.read,src];rfl
   simp only [nativeTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at traced
   obtain ⟨_,init,z,path,_,cost,ty⟩ := traced
   cases ty
   have opening : priceSafe m = true := by split at init <;> first | assumption | contradiction
   have enough : z.bound.Fits m.reserve := by
     split at cost
     next budget => exact budget
     contradiction
   simp only [priceSafe,Bool.and_eq_true,decide_eq_true_eq] at opening
   simp only [difference,Bool.and_eq_true,decide_eq_true_eq] at proof
   obtain ⟨⟨⟨⟨addr,len⟩,ne⟩,before⟩,after⟩ := proof
   have blank : field Found.initial e.address = Fault.state0 := by
      funext i; rcases i with ⟨_|_,slot⟩ <;> rfl
   have left := sameReply.mp before
   rw [correct e Found.initial len,blank] at left
   have clash : want ≠ got := by
      intro eq
      rw [sameReply.mpr eq] at ne
      contradiction
   refine ⟨clash,?_⟩
   intro c fees
   have loss := fact fees addr len opening.1 start protocol left path enough (sameReply.mp after)
   exact ⟨loss,excluded clash loss⟩

/-! Equality on real input registers. Calldata shorter than four bytes
has a zero final selector byte, not another unconstrained input. -/

theorem transferred {l code n z x b c} (k : Fees c)
    (valid : Layout.Valid l) (proof : scanBytes n l code = some z)
    (room : z.bound.Fits b) (congruent : ∀ (w : Journal) (e : Env), e.input.length < 2^256 →
        Tree.eval (atEntry l w e) x = z.tree.eval (atEntry l w e))
    (src : Env → Store Word → Behavior)
    (read : ∀ (e : Env) w, e.input.length < 2^256 →
       x.eval (atEntry l w e) = encode l (src e (field w e.address))) :
    Models l b code c src := by
  intro w e fuel gas has args
  obtain ⟨len,n0,g0⟩ := args
  obtain ⟨r,h,view,saved,cost⟩ := runsBytes k valid proof w e fuel gas
       (Nat.le_trans room.2 n0) (Nat.le_trans room.1 g0)
  refine ⟨settled w r,?_,settles has ⟨?_,saved,cost.grow room⟩⟩
  · rw [Persistent.invoke,has.1,SolarTV.EVM.State.execute,h]
    rfl
  rw [←read _ _ len,congruent w e len]
  exact view

theorem forEntries {α} {f : Front α} (h : Circuit f) {m : Image} {slots n x y}
   (parsed : sourceTree h m.source slots = some x)
   (followed : nativeTree m slots n = some y)
   (same : ∀ (w : Journal) (e : Env), e.input.length < 2^256 →
       Tree.eval (atEntry slots w e) x = y.eval (atEntry slots w e)) :
   Preserves f.read m := by
  simp only [sourceTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at parsed
  obtain ⟨p,src,_,ready,_,layout,tree⟩ := parsed
  have good : h.admissible p = true := by split at ready <;> first | assumption | contradiction
  have form : (f.semantics p).layout = slots := by split at layout <;> first | assumption | contradiction
  cases tree
  subst slots
  obtain ⟨protocol,correct⟩ := h.proof p good
  have front : f.read m.source = some (f.semantics p) := by rw [Front.read,src];rfl
  simp only [nativeTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at followed
  obtain ⟨_,init,z,path,_,cost,ty⟩ := followed
  cases ty
  have opening : priceSafe m = true := by split at init <;> first | assumption | contradiction
  have enough : z.bound.Fits m.reserve := by
     split at cost
     next budget => exact budget
     contradiction
  simp only [priceSafe,Bool.and_eq_true,decide_eq_true_eq] at opening
  exact assembled front protocol opening.1 opening.2 (fun c k =>
     transferred k protocol.1 path enough same _ correct)

structure Adjustment where
    change : Tree → Tree
    valid : ∀ l w e, e.input.length < 2^256 → ∀ t,
      (change t).eval (atEntry l w e) = t.eval (atEntry l w e)

def absolute (p : Rewrite) : Adjustment := ⟨p.transform, fun _ _ _ _ _ => p.law _ _⟩

def prefixCut (lhs rhs : Rewrite) : Adjustment where
    change t := rhs.transform (completePrefix (lhs.transform t))
    valid l w e small t := by rw [rhs.law,prefixLaw small,lhs.law]

theorem compareAt {α} {f : Front α} (engine : Circuit f) {m : Image}
    {slots x y n depth} {a b : Adjustment}
    (front : sourceTree engine m.source slots = some x)
    (code : nativeTree m slots n = some y)
    (same : agrees depth (a.change x) (b.change y) = true) :
    Preserves f.read m := by
   refine forEntries engine front code ?_
   intro w e size
   have eq := compared same (atEntry slots w e)
   rw [a.valid slots w e size,b.valid slots w e size] at eq
   exact eq

def issued (m : Image) : Bool :=
   match baseline basic m.source with
   | some b => Sealed.identical b m
   | none => false

def Generated (m : Image) :=
    Domain basic m.source ∧ baseline basic m.source = some m ∧
    Preserves semantics m ∧ ∀ n j, Language.compile basic m.source n j [] = some m

theorem issuedHere {m} (h : issued m = true) : Generated m := by
   unfold issued at h
   split at h
   next b t =>
      cases Sealed.exactBytes.mp h
      obtain ⟨ok,_,law⟩ := Language.issued basic t
      exact ⟨ok,t,law,fun n j => by simp [Language.compile,t,prefer]⟩
   contradiction

theorem antiForgery {m e want got}
    (no : Loss semantics m e want got) {n l depth x y} (a b : Adjustment)
    {other : Image} (file : m.source = other.source)
    (sameCode : m.target.code = other.target.code)
    (front : sourceTree basic other.source l = some x)
    (code : nativeTree other l n = some y) :
    agrees depth (a.change x) (b.change y) = false := by
    cases checked : agrees depth (a.change x) (b.change y)
    · rfl
    exact (Language.disjoint no file (compareAt _ front code checked) sameCode).elim

end Flow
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
namespace Flow
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

/-! Algebraic branch forms emitted by strength reduction. In
particular, a checked increment overflows exactly at a zero result. -/
theorem plusOne (x : Word) :
    (1+x).toNat < x.toNat ↔ 1+x = 0 := by
    have fit := x.isLt
    rw [← BitVec.toNat_inj (x:=1+x) (y:=0),BitVec.toNat_add]
    change (1+x.toNat)%2^256 < x.toNat ↔ (1+x.toNat)%2^256 = 0
    by_cases h : 1 + x.toNat = 2^256
    · rw [h,Nat.mod_self];omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem plusOverflow (x : Word) :
    Evm.lt (Evm.add 1 x) x = Evm.iszero (Evm.add 1 x) := by
    rw [ltTest,zeroTest]
    apply flagCongr
    exact plusOne _

theorem twice (x : Word) : Evm.add x x = Evm.shl 1 x := by
   change x + x = x <<< (1:Nat)
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.pow_one,Nat.mul_two]

theorem zeroSum (u v : Word) : Evm.add u v = 0 ↔ -u = v := by
   change u + v = 0 ↔ _
   constructor
   · intro h
     exact (show -u = -u + 0 from (BitVec.add_zero _).symm).trans (by
       conv => lhs;rhs;rw [←h]
       rw [← BitVec.add_assoc,BitVec.add_comm (-u),BitVec.add_neg_eq_sub]
       simp)
   rintro rfl
   simp only [BitVec.add_neg_eq_sub,BitVec.sub_self]; rfl

def compact (op : Binary) (x y : Signal) : Signal :=
   match op,x,y with
   | .lt,.binary .add (.literal k) z,_ =>
      if k = 1 ∧ z = y then .unary .isZero x else .binary op x y
   | .add,_,_ => if x = y then .binary .shl (.literal 1) x else .binary op x y
   | .band,.literal m,.binary .band (.literal n) b =>
       .binary .band (.literal (m &&& n)) b
   | _,_,_ => .binary op x y

theorem compactLaw (op : Binary) (x y : Signal) (a : Input) :
    (compact op x y).eval a = op.apply (x.eval a) (y.eval a) := by
   unfold compact
   split
   next k z =>
      split
      next h =>
         obtain ⟨rfl,rfl⟩ := h
         exact (plusOverflow _).symm
      rfl
   · split
     next e => subst y;exact (twice _).symm
     rfl
   next m n b => exact BitVec.and_assoc m n (b.eval a)
   rfl

def compacted := Path.RewriteBinary.lift ⟨compact,compactLaw⟩

def swapTest (t : Signal) (yes no : Tree) : Tree :=
   match t with
   | .binary .lt (.literal k) x =>
      if k.toNat+1 < 2^256 then .ask (.binary .lt x (.literal (k+1))) no yes
      else .ask t yes no
   | .binary .add (.literal k) x =>
      .ask (.binary .eq (.literal (-k)) x) no yes
   | _ => .ask t yes no

theorem swapLaw (a : Input) (t : Signal) (yes no : Tree) :
    (swapTest t yes no).eval a = (Tree.ask t yes no).eval a := by
   unfold swapTest
   split
   next k x =>
     split
     next h =>
       simp only [Tree.eval,Signal.eval,Binary.apply,ltTest,flagWord]
       have step : (k+1).toNat = k.toNat+1 := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt h
       rw [step]
       by_cases u : (x.eval a).toNat < k.toNat+1
       · simp [u,show ¬ k.toNat < (x.eval a).toNat by omega]
       simp [u,show k.toNat < (x.eval a).toNat by omega]
     rfl
   next k x =>
     simp only [Tree.eval,Signal.eval,Binary.apply,eqTest,zeroSum,flagWord]
     by_cases u : -k = x.eval a <;> simp [u]
   rfl

def swapTests : Tree → Tree
  | .ask t yes no => swapTest t (swapTests yes) (swapTests no)
  | .halt v => .halt v

def guarded : Rewrite where
   transform := swapTests
   law a t := by induction t <;> simp_all only [swapTests,swapLaw,Tree.eval]

/-! Expand only when a guard really bounds the operand. The cutoff
is a complexity limit. It is not a precondition on the arguments. -/
def selectBelow (x : Signal) (yes : Tree) : Nat → Tree
   | 0 => yes
   | n+1 => .ask (.binary .eq (.literal (Series.w n)) x)
        (assumeBit x (Series.w n) yes) (selectBelow x yes n)

theorem selectLaw (a : Input) (x : Signal) (t : Tree) (n : Nat)
    (small : (x.eval a).toNat < n) : (selectBelow x t n).eval a = t.eval a := by
  induction n with
  | zero => contradiction
  | succ n prev =>
      simp only [selectBelow,Tree.eval,Signal.eval,Binary.apply,eqTest,flagWord]
      by_cases eq : Series.w n = x.eval a
      · simp only [ite_eq_left eq]
        exact assumed _ _ _ _ eq.symm
      simp only [ite_eq_right eq]
      apply prev
      have ne : (x.eval a).toNat ≠ n := by
          intro h
          apply eq
          simp only [Series.w,←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      omega

def boundedTest (t : Signal) (yes no : Tree) : Tree :=
   match t with
   | .binary .lt x (.literal k) =>
       .ask t (if k.toNat < 9 then selectBelow x yes k.toNat else yes) no
   | _ => .ask t yes no

theorem boundedLaw (a : Input) (t : Signal) (yes no : Tree) :
    (boundedTest t yes no).eval a = (Tree.ask t yes no).eval a := by
  unfold boundedTest
  split
  next x k =>
     rw [Tree.eval,Tree.eval]
     split
     · rfl
     next nz =>
        split
        · change Evm.lt (x.eval a) k ≠ 0 at nz
          rw [ltTest,flagWord] at nz
          split at nz
          next cond => exact selectLaw _ _ _ _ cond
          contradiction
        rfl
  rfl

def boundTests : Tree → Tree
  | .ask t yes no => boundedTest t (boundTests yes) (boundTests no)
  | .halt v => .halt v

def smallCases : Rewrite where
   transform := boundTests
   law a t := by induction t <;> simp_all only [boundTests,boundedLaw,Tree.eval]

def sharpen (hints : List Shape) (small : Bool) : Adjustment :=
    let post := ((lastPass hints).thenDo compacted).thenDo guarded
    prefixCut (installPass hints)
      (if small then post.thenDo smallCases else post)

end Flow
end Language
end LedgerVM

end
