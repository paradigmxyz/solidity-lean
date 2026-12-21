import VerifiedCompiler.Product.Deployment

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Product
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

set_option maxHeartbeats 380000
theorem universalChange (hs : List Shape) (fs : Fields) (l w)
    (e : Env) (small : e.input.length < 2^256) (x : Tree) :
    (observed hs fs false x).eval (atEntry l w e) =
       x.eval (atEntry l w e) := by
   unfold observed
   rw [reassembleLaw]
   exact (Flow.optimized hs false).valid l w e small x

def paired (extra : Rewrite) (hs : List Shape) (fs : Fields) (clear : Bool) (x y : Tree) :=
    agrees 240 (extra.transform (observed hs fs clear x))
       (extra.transform (observed hs fs clear y))

theorem forEvery {m : Image} {l fs x y n hs extra}
    (src : front m.source l = some (fs,x))
    (dst : nativeTree m l n = some y)
    (yes : paired extra hs fs false x y = true) : Preserves source.read m := by
   have ready : ∀ w (e : Env), e.input.length < 2^256 →
       Tree.eval (atEntry l w e) x = y.eval (atEntry l w e) := by
      intro w e len
      have eq := compared yes (atEntry l w e)
      rw [extra.law,extra.law,universalChange hs fs l w e len x,universalChange hs fs l w e len y] at eq
      exact eq
   clear yes
   refine Flow.forEntries (f:=source) compiler (slots:=l) (m:=m) (x:=x) (y:=y) (n:=n) ?_ dst ready
   simp only [front,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at src
   obtain ⟨p,parse,_,ready0,_,order,both⟩ := src
   have ok : compiler.admissible p = true := by
      split at ready0
      next valid => exact valid
      contradiction
   have layout : (Flow.model p).layout = l := by
      split at order <;> first | assumption | contradiction
   cases both
   have inside : source.parse m.source = some p := parse
   simp only [sourceTree,inside,Option.bind_eq_bind,Option.bind_some,guard,ok,ite_true,Option.pure_def]
   change (if (Flow.model p).layout = l then some () else failure).bind _ = _
   rw [ite_eq_left layout];rfl

/-! Account for commuted XOR and the fact that, when destination
and source cover the same entire half-word, the preceding clear can
eliminate an arbitrary value in the other half. -/
theorem flippedBlend (m x y : Word) :
   Evm.xor (Evm.and m (Evm.xor x y)) x =
       Evm.or (Evm.and m y) (Evm.and (~~~m) x) := by
   rw [←blend]
   exact BitVec.xor_comm _ _

theorem flippedAnd (m n b a : Word) (h : m &&& n = 0) :
   Evm.and m (Evm.or (Evm.and n b) a) = Evm.and m a := by
   rw [Evm.or,BitVec.or_comm]
   exact cancelled _ _ _ _ h

def merge (op : Binary) (x y : Signal) : Signal :=
    match op,x,y with
    | .bxor,.binary .band (.literal m) (.binary .bxor v u),_ =>
        if v = y then .binary .bor (.binary .band (.literal m) u)
             (.binary .band (.literal (~~~m)) y)
        else .binary op x y
    | .band,.literal m,.binary .bor (.binary .band (.literal n) _) u =>
        if m &&& n = 0 then .binary .band x u else .binary op x y
    | _,_,_ => .binary op x y

theorem mergeLaw (op : Binary) (x y : Signal) (a : Input) :
    (merge op x y).eval a = op.apply (x.eval a) (y.eval a) := by
   unfold merge
   split
   next m v u =>
      split
      next h => subst v;exact (flippedBlend m (y.eval a) (u.eval a)).symm
      rfl
   next m n b u =>
      split
      next h => exact (flippedAnd m n (b.eval a) (u.eval a) h).symm
      rfl
   rfl

def reduced := (Path.RewriteBinary.lift ⟨merge,mergeLaw⟩).thenDo slices

def finalView (hs : List Shape) (fs : Fields) (clear : Bool) (t : Tree) :=
   reduced.transform (observed hs fs clear t)

theorem traced {m : Image} {l fs x y n hs clear extra}
    (src : front m.source l = some (fs,x))
    (dst : nativeTree m l n = some y)
    (yes : paired extra hs fs clear x y = true) : AdequateImage m := by
   refine restricted src dst ?_
   simp only [front,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at src
   obtain ⟨p,_,_,ready0,_,order,both⟩ := src
   have ok : compiler.admissible p = true := by
      split at ready0
      next valid => exact valid
      contradiction
   have layout : Packing.table p.fields = l := by
      split at order <;> first | assumption | contradiction
   cases both
   subst l
   have size : (Packing.table p.fields).Valid := (compiler.proof _ ok).1.1
   intro e w small pad
   have eq := compared yes (atEntry (Packing.table p.fields) w e)
   rw [extra.law,extra.law,observedLaw size pad small,observedLaw size pad small] at eq
   exact eq

def ResultOf (q : Packing.Row) (out : Candidate) :=
   let m := out.output.image q.src
   AdequateImage m ∧ (out.arbitrary = true → Preserves source.read m)

theorem results {q : Packing.Row} {out fs x y}
   (src : front q.src q.slots = some (fs,x))
   (tgt : backOf q out = some y)
   (yes : paired reduced q.hints fs (!out.arbitrary) x y = true) : ResultOf q out := by
   unfold backOf at tgt
   refine ⟨traced src tgt yes,?_⟩
   intro h
   rw [h,Bool.not_true] at yes
   exact forEvery src tgt yes

def Claim (q : Packing.Row) :=
   Generated (q.direct.image q.src) ∧ ResultOf q q.plain ∧
   ResultOf q q.gas ∧ ResultOf q q.size

def Verified (rs : List Packing.Row) := ∀ q ∈ rs, Claim q

theorem timelines {rs : List Packing.Row} (proof : Verified rs) {q} (mem : q ∈ rs) :
   ∀ output ∈ [q.direct,q.plain.output,q.gas.output,q.size.output],
        Timeline.Across source.read (output.image q.src) := by
   obtain ⟨own,p,g,s⟩ := proof q mem
   intro output h
   simp only [List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl|rfl
   · exact Timeline.unlimited own.2.2
   · exact layoutReplay p.1
   · exact layoutReplay g.1
   exact layoutReplay s.1

theorem single {q} (yes : Claim q) : Verified [q] := by
   intro item mem
   cases List.mem_singleton.mp mem
   exact yes

theorem combine {xs ys} (left : Verified xs) (right : Verified ys) : Verified (xs++ys) :=
   fun m h => (List.mem_append.mp h).elim (left m) (right m)

end Product
end Language
end LedgerVM

end
