import VerifiedCompiler.Scalar.Dispatch

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! Relation between ABI canonical signed words and EVM sign extension.
    Prove the numerical bounds, not merely that two guards use the same
    opcode. -/

theorem sextWidth (n : Fin 32) (x : Word) :
   Evm.signextend (Series.w n.val) x =
       (x.setWidth (bits n)).signExtend 256 := by
   obtain ⟨n,h⟩ := n
   iterate 31 (cases n; rfl; rename_i n)
   have : n = 0 := by omega
   subst n
   change x = (x.setWidth 256).signExtend 256
   rw [BitVec.setWidth_eq,BitVec.signExtend_eq]

theorem bitsFit (n : Fin 32) : bits n ≤ 256 ∧ 0 < bits n := by
   unfold bits;omega

theorem signedRange (n : Fin 32) (x : Word) :
    signed n x ↔ - (half n : Int) ≤ x.toInt ∧ x.toInt < (half n : Int) := by
   have h : half n ≤ 2^255 := Nat.pow_le_pow_right (by decide)
       (show bits n - 1 ≤ 255 by have := bitsFit n;omega)
   have bound := x.isLt
   rw [BitVec.toInt_eq_toNat_cond]
   unfold signed limit
   split <;> omega

theorem signedCanonical (n : Fin 32) (x : Word) :
    Evm.signextend (Series.w n.val) x = x ↔ signed n x := by
   rw [sextWidth,signedRange]
   have low := (bitsFit n).1
   have hi := (bitsFit n).2
   constructor
   · intro eq
     have c := congrArg BitVec.toInt eq
     rw [BitVec.toInt_signExtend_of_le low] at c
     have h₁ := BitVec.le_toInt (x.setWidth (bits n))
     have h₂ := BitVec.toInt_le (x:=x.setWidth (bits n))
     unfold half
     rw [Int.natCast_pow,show ((2:Nat):Int) = 2 from rfl]
     omega
   intro h
   apply BitVec.eq_of_toInt_eq
   rw [BitVec.toInt_signExtend_of_le low,BitVec.toInt_setWidth]
   have p : 2^bits n = half n * 2 := by
      unfold half
      conv => lhs; rw [← Nat.sub_add_cancel hi,Nat.pow_succ]
   have short : x.toInt.bmod (2^bits n) = x.toInt := by
      rw [p]
      apply Int.bmod_eq_of_le <;> omega
   conv => rhs;rw [←short,BitVec.toInt_eq_toNat_bmod]
   rw [Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 low)]

def lowMask (n : Nat) := Series.w (2^n-1)

theorem maskWidth {n : Nat} (fit : n ≤ 256) :
    (lowMask n).toNat = 2^n-1 := by
    have h : 2^n ≤ (2^256:Nat) := Nat.pow_le_pow_right (by decide) fit
    exact natWord _ (by omega)

theorem maskedNat {n : Nat} (fit : n ≤ 256) (x : Word) :
    (Evm.and (lowMask n) x).toNat = x.toNat % 2^n := by
  rw [Evm.and,BitVec.toNat_and,maskWidth fit,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod]

theorem masked {n : Nat} (fit : n ≤ 256) (x : Word) (h : x.toNat < 2^n) :
    Evm.and (lowMask n) x = x :=
  BitVec.eq_of_toNat_eq ((maskedNat fit x).trans (Nat.mod_eq_of_lt h))

theorem signAfterMask (n : Fin 32) (x : Word) :
   Evm.signextend (Series.w n.val) (Evm.and (lowMask (bits n)) x) =
     Evm.signextend (Series.w n.val) x := by
   rw [sextWidth,sextWidth]
   congr 1
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,maskedNat (bitsFit n).1,Nat.mod_mod]

theorem highClear {n : Nat} (small : n < 256) (x : Word) :
    Evm.shr (Series.w n) x = 0 ↔ x.toNat < 2^n := by
  have v : (Series.w n).toNat = n := natWord _ (by omega)
  have ok : (Series.w n).ult 256 = true := by
     rw [BitVec.ult_iff_toNat_lt,v];exact small
  rw [Evm.shr,ok,Bool.cond_true,BitVec.ushiftRight_eq',v,←BitVec.toNat_inj,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)

theorem lowClear {n : Nat} (fit : n ≤ 256) (x : Word) :
    Evm.shl (Series.w n) x = 0 ↔ x.toNat % 2^(256-n) = 0 := by
   rcases Nat.eq_or_lt_of_le fit with exactSize|small
   · subst n
     have same : Evm.shl (Series.w 256) x = 0 := rfl
     simp [same,Nat.mod_one]
   rw [Series.w,shlEquation n x small,←BitVec.toNat_inj,BitVec.toNat_shiftLeft,
     Nat.shiftLeft_eq,show (0:Word).toNat = 0 from rfl]
   rw [←Nat.dvd_iff_mod_eq_zero,←Nat.dvd_iff_mod_eq_zero]
   have eq : 2^256 = 2^(256-n) * 2^n := by
     rw [←Nat.pow_add, Nat.sub_add_cancel fit]
   rw [eq]
   exact Nat.mul_dvd_mul_iff_right (Nat.two_pow_pos _)

theorem above {n : Nat} (fit : n ≤ 256) (x : Word) :
    Evm.lt (lowMask n) x = 0 ↔ x.toNat < 2^n := by
   rw [ltTest,maskWidth fit,flagWord]
   have := Nat.two_pow_pos n
   split
   · exact iff_of_false (by decide) (by omega)
   exact iff_of_true rfl (by omega)

def fillByte (t : Fin 32) (x : Signal) := Signal.binary .signextend (.literal (Series.w t.val)) x
def trimByte (n : Nat) (x : Signal) := Signal.binary .band (.literal (lowMask n)) x
def asBool (x : Signal) := Signal.unary .isZero (.unary .isZero x)

theorem signXor (n : Fin 32) (x : Word) :
    Evm.xor x (Evm.signextend (Series.w n.val) x) = 0 ↔ signed n x := by
  rw [←signedCanonical]
  exact BitVec.xor_eq_zero_iff.trans eq_comm

theorem signedWire (n : Fin 32) (x : Word) :
    Evm.iszero (Evm.eq x (Evm.signextend (Series.w n.val) x)) = 0 ↔ signed n x := by
  rw [eqTest,← signedCanonical]
  conv => rhs; rw [eq_comm]
  by_cases ok : x = Evm.signextend (Series.w n.val) x
  · rw [flagWord,ite_eq_left ok]
    exact iff_of_true rfl ok
  rw [flagWord,ite_eq_right ok]
  exact iff_of_false (by decide) ok

structure Shape where
   ty : ScalarType
   x : Signal

def shifted (n : Nat) (x : Signal) := Signal.binary .shr (.literal (Series.w n)) x
def upperMask (n : Nat) (x : Signal) := Signal.binary .lt (.literal (lowMask n)) x

def Shape.rejects (h : Shape) : List Signal :=
   match h.ty with
   | .bit => [upperMask 1 h.x]
   | .addr => [upperMask 160 h.x, shifted 160 h.x]
   | .uint n => upperMask (bits n) h.x ::
       (if bits n < 256 then [shifted (bits n) h.x] else [])
   | .sint n =>
       let v := fillByte n h.x
       [.binary .bxor h.x v, .unary .isZero (.binary .eq h.x v)]
   | .bytes n => [.binary .shl (.literal (Series.w (bits n))) h.x]

theorem falseOnValid (h : Shape) (t : Signal) (mem : t ∈ h.rejects) (a : Input) :
    t.eval a = 0 ↔ canonical h.ty (h.x.eval a) := by
  obtain ⟨ty,x⟩ := h
  cases ty with
  | bit =>
     simp only [Shape.rejects,List.mem_singleton] at mem
     subst t; exact above (n:=1) (by decide) _
  | addr =>
     simp only [Shape.rejects,List.mem_cons,List.not_mem_nil,or_false] at mem
     rcases mem with rfl|rfl
     · exact above (n:=160) (by decide) _
     exact highClear (n:=160) (by decide) _
  | uint n =>
     rw [Shape.rejects,List.mem_cons] at mem
     rcases mem with rfl|pref
     · exact above (bitsFit n).1 _
     split at pref
     next ok =>
        rw [List.mem_singleton] at pref;subst t
        exact highClear ok _
     contradiction
  | sint n =>
     simp only [Shape.rejects,List.mem_cons,List.not_mem_nil,or_false] at mem
     rcases mem with rfl|rfl
     · exact signXor n _
     exact signedWire n _
  | bytes n =>
     simp only [Shape.rejects,List.mem_singleton] at mem
     subst t;exact lowClear (bitsFit n).1 _

def Shape.copies (h : Shape) : List Signal :=
   match h.ty with
   | .bit => [trimByte 1 h.x,asBool h.x,asBool (trimByte 1 h.x)]
   | .addr => [trimByte 160 h.x]
   | .uint n => [trimByte (bits n) h.x]
   | .sint n => [fillByte n h.x,fillByte n (trimByte (bits n) h.x)]
   | .bytes _ => []

theorem normalized (x : Word) (ok : x.toNat < 2) :
    Evm.iszero (Evm.iszero x) = x := by
  have cases : x=0 ∨ x=1 := by
    by_cases z : x.toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq z)
    exact Or.inr (BitVec.eq_of_toNat_eq (by change x.toNat = 1;omega))
  rcases cases with rfl|rfl <;> rfl

theorem equivalent (a : Input) (h : Shape) (valid : canonical h.ty (h.x.eval a))
    (t : Signal) (mem : t ∈ h.copies) :
    t.eval a = h.x.eval a := by
   obtain ⟨ty,x⟩ := h
   cases ty <;> simp only [Shape.copies,List.mem_cons,List.not_mem_nil,or_false] at mem
   case uint n => subst t; exact masked (bitsFit n).1 _ valid
   case sint n =>
     rcases mem with rfl|rfl
     · exact (signedCanonical n _).mpr valid
     exact (signAfterMask n _).trans ((signedCanonical n _).mpr valid)
   case addr => subst t;exact masked (n:=160) (by decide) _ valid
   case bit =>
     have small : (x.eval a).toNat < 2 := valid
     have low := masked (n:=1) (by decide) _ small
     rcases mem with rfl|rfl|rfl
     · exact low
     · exact normalized _ small
     exact (congrArg (fun z => Evm.iszero (Evm.iszero z)) low).trans (normalized _ small)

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

/-! A path-sensitive symbolic simplifier for typed ABI checks. Possible
    type hints need not be trusted. They can only fire after matching
    the exact tested expressions and on edges that imply their range. -/
def Admitted (a : Input) (g : List Shape) :=
   ∀ h ∈ g, canonical h.ty (h.x.eval a)

def recover (x : Signal) : List Shape → Signal
  | [] => x
  | h::hs => if x ∈ h.copies then h.x else recover x hs

theorem recovered {a : Input} {g : List Shape} (ok : Admitted a g) (x : Signal) :
    (recover x g).eval a = x.eval a := by
  induction g with
  | nil => rfl
  | cons h g ih =>
    rw [recover]
    split
    next mem => exact (equivalent a h (ok h List.mem_cons_self) x mem).symm
    next => exact ih (fun y m => ok y (List.mem_cons_of_mem _ m))

def clean (g : List Shape) : Signal → Signal
  | .binary op x y => recover (.binary op (clean g x) (clean g y)) g
  | .unary op x => recover (.unary op (clean g x)) g
  | .triple op x y z => .triple op (clean g x) (clean g y) (clean g z)
  | x => x

theorem cleaned {a : Input} {g : List Shape} (ok : Admitted a g) (x : Signal) :
    (clean g x).eval a = x.eval a := by
  induction x <;> simp_all only [clean,recovered ok,Signal.eval]

def scrub (g : List Shape) : Harvest.Exit → Harvest.Exit
  | .give xs => .give (xs.map (clean g))
  | .panic why => .panic (clean g why)
  | .refuse => .refuse

theorem responseOK {a : Input} {g : List Shape} (ok : Admitted a g) (x : Harvest.Exit) :
    (scrub g x).outcome a = x.outcome a := by
   cases x <;> simp only [scrub,Harvest.Exit.outcome,List.map_map,
      Function.comp_def,cleaned ok]

def splitOr : Signal → Tree → Tree → Tree
  | .binary .bor x y,p,q => splitOr x p (splitOr y p q)
  | t,p,q => .ask t p q

theorem contributes (a : Input) (x : Signal) (p q : Tree) :
   (splitOr x p q).eval a = (Tree.ask x p q).eval a := by
  induction x generalizing p q with
  | binary op x y ih ix =>
     cases op <;> try rfl
     rw [splitOr,ih,Tree.eval,ix,Tree.eval,Tree.eval]
     have gate : (Signal.binary .bor x y).eval a = 0 ↔
        x.eval a = 0 ∧ y.eval a = 0 := BitVec.or_eq_zero_iff
     by_cases u : x.eval a = 0
     · simp only [gate,u,true_and,ite_true]
     rw [ite_eq_right u,ite_eq_right (fun h => u (gate.mp h).1)]
  | _ => rfl

def spread : Tree → Tree
  | .halt endp => .halt endp
  | .ask x l r => splitOr x (spread l) (spread r)

theorem distributed (a : Input) (t : Tree) : (spread t).eval a = t.eval a := by
  induction t <;> simp_all only [spread,contributes,Tree.eval]

def lookupGuard (tag : Signal) : List Shape → Option Shape
 | [] => none
 | h::xs => if tag ∈ h.rejects then some h else lookupGuard tag xs

theorem guardHit {t xs h} (hit : lookupGuard t xs = some h) :
    t ∈ h.rejects := by
   induction xs with
   | nil => contradiction
   | cons x xs ih =>
     rw [lookupGuard] at hit
     split at hit
     next found => cases hit;exact found
     exact ih hit

def reducePaths (hints : List Shape) : Tree → List Shape → Tree
  | .halt e,g => .halt (scrub g e)
  | .ask raw l r,g =>
    let signal := clean g raw
    match lookupGuard signal hints with
    | some h =>
      .ask (test h.ty h.x) (reducePaths hints r (h::g)) (reducePaths hints l g)
    | none => .ask signal (reducePaths hints l g) (reducePaths hints r g)

theorem pathLaw (a : Input) (hints : List Shape) (t : Tree)
   {g} (ok : Admitted a g) :
    (reducePaths hints t g).eval a = t.eval a := by
  induction t generalizing g with
  | halt x => exact responseOK ok x
  | ask x l r il ir =>
    rw [reducePaths]
    cases lookup : lookupGuard (clean g x) hints with
    | none =>
       simp only [Tree.eval,cleaned ok,il ok,ir ok]
    | some h =>
       have selected := falseOnValid h (clean g x) (guardHit lookup) a
       rw [cleaned ok] at selected
       rw [Tree.eval,inspect,Tree.eval,flagWord]
       by_cases pass : x.eval a = 0
       · have active : Admitted a (h::g) := by
            intro p i
            rcases List.mem_cons.mp i with rfl|mem
            · exact selected.mp pass
            exact ok _ mem
         rw [ite_eq_left (selected.mp pass),ite_eq_right (by decide),ite_eq_left pass]
         exact ir active
       rw [ite_eq_right (mt selected.mpr pass),ite_eq_left rfl,ite_eq_right pass]
       exact il ok

def guesses (p : File) : List Shape :=
   p.entries.flatMap fun d => d.types.zipIdx |>.map fun (ty,i) => ⟨ty,readIndex i⟩

def normalize (hints : List Shape) (u : Tree) : Tree :=
   reducePaths hints (spread (simplify u)) []

theorem normalLaw (hints : List Shape) (u : Tree) (a : Input) :
    (normalize hints u).eval a = u.eval a := by
  have empty : Admitted a [] := by intro _ m;contradiction
  rw [normalize,pathLaw _ _ _ empty,distributed,simplify,Marks.preserved,Polish.same]

def paired (n : Nat) (hints : List Shape) (x y : Tree) :=
   agrees n x (normalize hints y)

theorem coincide {n hints x y} (hit : paired n hints x y = true) (a : Input) :
    Tree.eval a x = Tree.eval a y :=
  (compared hit a).trans (normalLaw hints y a)

open Persistent (invoke)
theorem realizesTyped {l code n z x j b c hints} (k : Fees c)
    (valid : Layout.Valid l) (proof : scanBytes n l code = some z) (room : z.bound.Fits b)
    (matchAll : paired j hints x z.tree = true)
    (src : Env → Store Word → Behavior)
    (read : ∀ (e : Env) w, e.input.length < 2^256 →
       x.eval (atEntry l w e) = encode l (src e (field w e.address))) :
    Models l b code c src := by
  intro w e fuel gas has args
  obtain ⟨len,n0,g0⟩ := args
  obtain ⟨r,h,view,saved,cost⟩ := runsBytes k valid proof w e fuel gas
       (Nat.le_trans room.2 n0) (Nat.le_trans room.1 g0)
  refine ⟨settled w r,?_,settles has ⟨?_,saved,cost.grow room⟩⟩
  · rw [invoke,has.1,SolarTV.EVM.State.execute,h]
    rfl
  rw [←read _ _ len,coincide matchAll]
  exact view

variable {α : Type} {f : Front α}

def nativeTree (m : Image) (l : Layout) (n : Nat) : Option Tree := do
  guard (priceSafe m)
  let z ← scanBytes n l m.target.code
  guard (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps)
  return z.tree

def sourceTree (h : Circuit f) (src : Bytes) (l : Layout) : Option Tree := do
   let p ← f.parse src
   guard (h.admissible p)
   guard ((f.semantics p).layout = l)
   return h.tree p

def admitPair (h : Circuit f) (s : Bytes) (m : Image) (slots : Layout)
    (hints : List Shape) (n j : Nat) : Bool :=
   decide (s = m.source) &&
     match sourceTree h s slots,nativeTree m slots n with
      | some x,some y => paired j hints x y
      | _,_ => false

theorem byTrees (h : Circuit f) {m : Image} {slots hints n j x y}
   (parsed : sourceTree h m.source slots = some x)
   (followed : nativeTree m slots n = some y)
   (same : paired j hints x y = true) :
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
     realizesTyped k protocol.1 path enough same _ correct)

theorem genuine (h : Circuit f) {s m slots hints n j}
    (ok : admitPair h s m slots hints n j = true) :
    m.source = s ∧ Preserves f.read m := by
   obtain ⟨eq,cond⟩ := (Bool.and_eq_true _ _).mp ok
   have copy : s = m.source := of_decide_eq_true eq
   subst s
   refine ⟨rfl,?_⟩
   split at cond
   next _ _ parsed followed => exact byTrees h parsed followed cond
   contradiction

end Language
end LedgerVM

end
