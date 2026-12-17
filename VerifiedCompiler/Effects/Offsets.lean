import VerifiedCompiler.Effects.Parse

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Offsets

open EffectTree (Plan Book Query)
open Language Language.Packing
open WordVM

/-! Constant offsets, predecessor tests and repeated reads expressed
    with different placements of subtraction. The laws are for all
    256-bit words, including zero and wraparound. -/
theorem predecessor (x : Word) :
    (x - 1).toNat < x.toNat ↔ x ≠ 0 := by
  have limit := x.isLt
  have eq : x = 0 ↔ x.toNat = 0 := by rw [←BitVec.toNat_inj];rfl
  rw [Ne,eq,BitVec.toNat_sub,show (1:Word).toNat = 1 by rfl]
  omega

theorem offset (x k d : Word) :
   Evm.add k (Evm.sub x d) = Evm.add (Evm.sub k d) x := by
   change k + (x - d) = k - d + x
   rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm (-d)]

def combine (x y : Signal) : Signal :=
   match x,y with
   | .literal k,.binary .sub m (.literal d)
   | .binary .sub m (.literal d),.literal k =>
       .binary .add (.literal (Evm.sub k d)) m
   | _,_ => Signal.binary .add x y

theorem combineLaw (x y : Signal) (a : Input) :
   (combine x y).eval a = Evm.add (x.eval a) (y.eval a) := by
   unfold combine
   split
   next => exact (offset _ _ _).symm
   next m d k =>
     rw [show ∀ i j, Evm.add i j = Evm.add j i from fun i j => BitVec.add_comm i j]
     exact (offset _ _ _).symm
   rfl

theorem zero (x : Word) : Evm.gt 1 x = Evm.iszero x := by
   rw [gtTest,zeroTest,show (1:Word).toNat = 1 by rfl]
   apply flagCongr
   rw [←BitVec.toNat_inj, show (0:Word).toNat = 0 by rfl]
   omega

theorem safe (x : Word) : Evm.lt (Evm.sub x 1) x = Evm.iszero (Evm.iszero x) := by
   rw [ltTest,show Evm.sub x 1 = x-1 by rfl,zeroTest,zeroTest]
   apply flagCongr
   rw [predecessor,flagWord]
   split
   · simp_all
   · simp_all

def grouped (d : Word) (v : Signal) : Signal :=
   match v with
   | .binary .add (.literal k) x
   | .binary .add x (.literal k) => .binary .add (.literal (d+k)) x
   | _ => combine (.literal d) v

theorem groupedLaw (d : Word) (v : Signal) (u : Input) :
    (grouped d v).eval u = d + v.eval u := by
   unfold grouped
   split
   next k x => exact BitVec.add_assoc _ _ _
   next =>
      have flip (u v w : Word) : u+v+w = u+(w+v) := by
        rw [BitVec.add_assoc,BitVec.add_comm v]
      exact flip _ _ _
   exact combineLaw _ _ _

def added (x y : Signal) : Signal :=
   match x,y with
   | .literal k,t | t,.literal k => grouped k t
   | _,_ => .binary .add x y

theorem addedLaw (x y : Signal) (u : Input) :
    (added x y).eval u = Evm.add (x.eval u) (y.eval u) := by
  unfold added
  split
  · exact groupedLaw _ _ _
  next => exact (groupedLaw _ _ u).trans (BitVec.add_comm _ _)
  rfl

def difference (x : Signal) (d : Word) : Signal :=
    if d = 1 then .binary .sub x (.literal d) else grouped (-d) x

theorem differenceLaw (x : Signal) (d : Word) (u : Input) :
    (difference x d).eval u = Evm.sub (x.eval u) d := by
    unfold difference
    split
    · rfl
    rw [groupedLaw]
    change -d+x.eval u = x.eval u-d
    rw [BitVec.sub_eq_add_neg,BitVec.add_comm]

def adjust (op : Binary) (x y : Signal) : Signal :=
   match op,x,y with
   | .add,a,b => added a b
   | .sub,a,.literal d => difference a d
   | .lt,.binary .sub v (.literal k),z =>
      if k = 1 ∧ v = z then .unary .isZero (.unary .isZero z)
      else .binary op x y
   | .gt,.literal k,z =>
      if k = 1 then .unary .isZero z else .binary op x y
   | _,_,_ => .binary op x y

theorem adjustLaw (op : Binary) (x y : Signal) (a : Input) :
    (adjust op x y).eval a = op.apply (x.eval a) (y.eval a) := by
   unfold adjust
   split
   · exact addedLaw _ _ _
   · exact differenceLaw _ _ _
   · split
     next h =>
        obtain ⟨rfl,rfl⟩ := h
        exact (safe _).symm
     rfl
   · split
     next h =>
        cases h
        exact (zero _).symm
     rfl
   rfl

def pass : Width.Path.RewriteBinary := ⟨adjust,adjustLaw⟩

/-! A book is only a proposed list of references to the initial
    state. Fold repeats using proven address identities, not hash
    collision assumptions or type-based disjointness. -/
def norm : Query → Query
   | .peek t k => .peek t (pass.visit k)
   | .crush xs => .crush (xs.map pass.visit)

theorem normLaw (x : Query) (u : Input) (s : Store Word) :
    (norm x).value u s = x.value u s := by
  cases x <;> simp only [norm,Query.value,List.map_map,Function.comp_def,Width.Path.RewriteBinary.visitLaw]

theorem newBook {b : Book} {s u} (h : EffectTree.Real s u b) :
    EffectTree.Real s u (b.map norm) := by
   induction b with
   | nil => trivial
   | cons x xs ih =>
      rw [List.map_cons,EffectTree.Real,List.length_map,normLaw]
      exact ⟨h.1,ih h.2⟩

def prior (all : Book) (i : Nat) : Book → Option Signal
   | [] => none
   | x::xs => if i = bottom+xs.length ∧ xs.length < capacity then
                EffectTree.seek (norm x) all
              else prior all i xs

theorem resolves {b all : Book} {s u i x} (act : EffectTree.Real s u b)
    (ready : EffectTree.Real s u all) (hit : prior all i b = some x) :
    x.eval u = u i := by
   induction b with
   | nil => cases hit
   | cons y ys ih =>
     rw [prior] at hit
     split at hit
     next eq =>
       obtain ⟨rfl,space⟩ := eq
       have value := EffectTree.found ready hit
       rw [normLaw,←act.1,ref,dite_eq_left space] at value
       exact value
     exact ih act.2 hit

def align (b : Book) : Signal → Signal
   | .arg i => (prior (b.map norm) i.val b).getD (.arg i)
   | .literal x => .literal x
   | .unary op x => .unary op (align b x)
   | .binary op x y => .binary op (align b x) (align b y)
   | .triple op x y z => .triple op (align b x) (align b y) (align b z)

variable {s : Store Word} {u : Input} {b : Book}
theorem alignLaw (ok : EffectTree.Real s u b) (v : Signal) : (align b v).eval u = v.eval u := by
    induction v with
    | arg i =>
      rw [align]
      cases h : prior (b.map norm) i.val b with
      | none => rfl
      | some x => exact resolves ok (newBook ok) h
    | literal => rfl
    | unary op x ih => rw [align,Signal.eval,ih];rfl
    | binary k x y ix iy => rw [align,Signal.eval,ix,iy];rfl
    | triple k x y z ix iy iz => rw [align,Signal.eval,ix,iy,iz];rfl

def finish (b : Book) : Exit → Exit
    | .give xs => .give (xs.map (align b))
    | .panic x => .panic (align b x)
    | .refuse => .refuse

def rewrite (b : Book) : Tree → Tree
    | .halt x => .halt (finish b x)
    | .ask t y n => .ask (align b t) (rewrite b y) (rewrite b n)

def indexed (b : Book) (t : Tree) := pass.map (rewrite b t)

theorem indexedLaw (ok : EffectTree.Real s u b) (t : Tree) :
    (indexed b t).eval u = t.eval u := by
    rw [indexed,Width.Path.RewriteBinary.mapLaw]
    induction t
    case halt x =>
      cases x <;> simp only [rewrite,finish,Tree.eval,Exit.outcome,
                 List.map_map,Function.comp_def,alignLaw ok]
    case ask t y n l r => rw [rewrite,Tree.eval,alignLaw ok,l,r];rfl

open EffectTree (valid discover lower empty Equivalent)

def test (book : Book) (hs : List Shape) (p q : Plan) :=
   if valid book then
     match lower book p empty [],lower book q empty [] with
     | some x,some y => Reaching.matchesAt hs (indexed book x) (indexed book y)
     | _,_ => false
   else false

theorem holds {hs p q} (h : test b hs p q = true) : Equivalent p q := by
   unfold test at h
   split at h
   next good =>
     split at h
     next x y px qy =>
       intro e sn len
       obtain ⟨α,pin,live⟩ := EffectTree.existsValuation good sn e
       have same := EffectTree.compareLaw pin len h
       rw [indexedLaw live,indexedLaw live] at same
       have zero : EffectTree.Represents α empty (fun _ => 0) := fun _ => rfl
       have left := EffectTree.lowered live pin zero px
       have right := EffectTree.lowered live pin zero qy
       rw [same] at left
       exact EffectTree.unique left right
     cases h
   cases h

def agree (hs : List Shape) (p q : Plan) :=
   test (discover q empty (discover p empty [])) hs p q

theorem exactMatch {hs p q} (ok : agree hs p q = true) : Equivalent p q := holds ok

end Offsets
end LedgerVM

end
