import VerifiedCompiler.Effects.History

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

open Language Language.Packing
open Language.Product (finalView paired reduced)
open Reaching (matchesAt commute)

/-! Let the producer exhibit the *whole* normalized case split
    before solving it. Both equalities are checked. A supplied tree
    cannot remove a branch or an obligation. -/
def inputs (indexed moved : Bool) (hs : List Shape) (p q : Plan) :
    Option (Tree × Tree) := do
  let b := discover q empty (discover p empty [])
  guard (valid b)
  let x ← lower b p empty []
  let y ← lower b q empty []
  let apply := fun z => if indexed then Offsets.indexed b z else z
  let left := apply x
  let right := if moved then commute.transform (apply y) else apply y
  return (finalView hs [] false left, finalView hs [] false right)

theorem diagonal {i : Bool} {hs : List Shape} {x y a b : Tree}
    (h : (finalView hs [] false x, finalView hs [] false (if i then commute.transform y else y)) = (a,b))
    (ok : Harvest.agrees 240 a b = true) : matchesAt hs x y = true := by
  have go : Harvest.agrees 240 (finalView hs [] false x)
      (finalView hs [] false (if i then commute.transform y else y)) = true := by
    exact congrArg (fun z : Tree × Tree => Harvest.agrees 240 z.1 z.2) h |>.trans ok
  unfold Reaching.matchesAt
  apply (Bool.or_eq_true _ _).mpr
  cases i
  · exact Or.inl go
  exact Or.inr go
theorem cut {α : Type} {f : Front α} {s p q a b i j}
    (route : inputs i j (hintsFor f s) p q = some (a,b))
    (ok : Harvest.agrees 240 a b = true) : CheckedChoice.agrees f s p q = true := by
   let book := discover q empty (discover p empty [])
   simp only [inputs,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at route
   obtain ⟨_,validity,x,hx,y,hy,pair⟩ := route
   have well : valid book = true := by
     split at validity
     · assumption
     contradiction
   have same := diagonal (i:=j) (hs:=hintsFor f s) (x:=if i then Offsets.indexed book x else x)
      (y:=if i then Offsets.indexed book y else y) pair ok
   unfold CheckedChoice.agrees
   apply (Bool.or_eq_true _ _).mpr
   cases i with
   | false =>
      apply Or.inl
      unfold EffectTree.compare test
      rw [ite_eq_left well,hx,hy]
      exact same
   | true =>
      apply Or.inr
      unfold Offsets.agree Offsets.test
      rw [ite_eq_left well,hx,hy]
      exact same

end EffectTree
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

open Language Language.Packing
open Language.Product (finalView)
open Reaching (commute)

deriving instance DecidableEq for Query

/-! Factor the construction into claims over first-order intermediate
    results. In particular the specification, the dictionary of reads,
    the two log trees, and the normalized trees are never trusted. -/
theorem fromProgram {α : Type} {f : Front α} {p : Plan} {m : Image}
    (src : program f m.source = some p)
    (fitsOK : fits m.source p = true)
    (eq : Sealed.identical (optimized m.source p) m = true) :
    wasCompiled f m = true := by
   obtain ⟨a,hp,ep⟩ := Option.bind_eq_some_iff.mp src
   cases ep
   have out : baseline f m.source = some (optimized m.source (f.lower a)) := by
      unfold baseline
      rw [hp]
      simp only [Option.bind_eq_bind,Option.bind,guard,ite_eq_left fitsOK,Option.pure_def]
   unfold wasCompiled
   rw [out]
   exact eq

def uIndex (i : Bool) (b : Book) (x : Tree) :=
    if i then Offsets.indexed b x else x

def inspect (h : List Shape) (i j : Bool) (b : Book) (x : Tree) :=
   let t := uIndex i b x
   finalView h [] false (if j then commute.transform t else t)

theorem stitched {α : Type} {f : Front α} {s p q a b x y i j d h}
    (book : discover q empty (discover p empty []) = d)
    (good : valid d = true) (hs : hintsFor f s = h)
    (left : lower d p empty [] = some x)
    (right : lower d q empty [] = some y)
    (lx : inspect h i false d x = a)
    (ry : inspect h i j d y = b)
    (ok : Harvest.agrees 240 a b = true) : CheckedChoice.agrees f s p q = true := by
   apply cut (i:=i) (j:=j) _ ok
   unfold inputs
   rw [book, hs]
   simp only [guard,ite_eq_left good,Option.bind_eq_bind,Option.bind,
     Option.pure_def,left,right]
   exact congrArg some (Prod.ext lx ry)
end EffectTree
end LedgerVM

end
