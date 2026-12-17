import VerifiedCompiler.Control.Branches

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

open WordVM.Reader (Tokens Text word identifier lex version eat)

/-! Layout instructions for nested static products. A product
begins and ends at a fresh storage word. A boundary at an already
aligned cursor is a no-op, including nested record/array boundaries. -/
inductive Step where
   | cut (bank : Bool)
   | field (slot : Packing.Decl)

abbrev Road := List Step
def align (p : Place) : Place :=
   if p.used = 0 then p else ⟨p.n+1,0⟩

def boundary (p : Cursors) (bank : Bool) : Cursors := fun j =>
   if j = bank then align (p j) else p j

theorem rounded (p : Place) : (align p).used = 0 := by
   unfold align;split
   · assumption
   rfl

theorem idempotent (p : Place) : align (align p) = align p := by
   rw [align,ite_eq_left (rounded p)]

theorem nextWord {f : Field} {p : Cursors}
    (past : earlier f p) (bank : Bool) : earlier f (boundary p bank) := by
   unfold earlier at *
   simp only [boundary]
   split
   · unfold align
     split
     · exact past
     left
     dsimp only
     omega
   exact past

def flat : Road → List Packing.Decl
   | [] => []
   | .field u :: us => u :: flat us
   | .cut _ :: us => flat us

def arrange : Road → Cursors → Option Fields
   | [],_ => some []
   | .cut bank :: r,p => arrange r (boundary p bank)
   | .field x :: r,p => do
       guard (available p x)
       return cell p x :: (← arrange r (Packing.advance p x))

theorem apartFrom {f : Field} {p : Cursors} {ds : Road} {fs}
    (h : earlier f p) (ok : arrange ds p = some fs) :
   ∀ x ∈ fs, Packing.disjoint f x := by
   induction ds generalizing p fs with
   | nil => cases ok;intro x m;cases m
   | cons node ds ih =>
     cases node with
     | cut bank => exact ih (nextWord h bank) ok
     | field d =>
         by_cases room : available p d
         · simp only [arrange,guard,room,ite_true,Option.bind_eq_bind,
                Option.bind_some,Option.bind_eq_some_iff,Option.pure_def] at ok
           obtain ⟨ys,rest,eq⟩ := ok
           cases eq
           intro x m
           rcases List.mem_cons.mp m with rfl|mem
           · exact Packing.fresh h room
           exact ih (Packing.preserved h d) rest x mem
         simp only [arrange, guard, ite_eq_right room] at ok; cases ok

theorem soundLayout {p : Cursors} {ds : Road} {fs : Fields}
    (ok : arrange ds p = some fs) :
    fs.length = (flat ds).length ∧ Clean fs ∧
    fs.map (fun f => (f.key.1,f.part.ty)) = (flat ds).map (fun d => (d.temporary,d.ty)) := by
    induction ds generalizing fs p with
    | nil =>
       cases ok;exact ⟨rfl,⟨(by intro f h; cases h),List.Pairwise.nil⟩,rfl⟩
    | cons node ds ih =>
     cases node with
     | cut bank => exact ih (p:=boundary p bank) ok
     | field d =>
          by_cases room : available p d
          · simp only [arrange,guard,room,ite_true,Option.bind_eq_bind,
                 Option.bind_some,Option.bind_eq_some_iff,Option.pure_def] at ok
            obtain ⟨ys,rest,eq⟩ := ok
            cases eq
            obtain ⟨len,⟨bound,apart⟩,shapes⟩ := ih rest
            refine ⟨by simp only [flat,List.length_cons,len],⟨?_,?_⟩,?_⟩
            · intro f member
              rcases List.mem_cons.mp member with rfl|inside
              · exact Packing.safe _ _
              exact bound f inside
            · exact List.pairwise_cons.mpr ⟨apartFrom (Packing.moved p d room) rest,apart⟩
            rw [flat,List.map_cons,List.map_cons,shapes]
            rfl
          simp only [arrange, guard, ite_eq_right room] at ok; cases ok

/-! Embedding scalar layouts cannot silently change the generated
slot or byte offset. In particular, unrelated transient fields do not
advance the persistent cursor. -/
theorem conservative (ds : List Packing.Decl) (p : Cursors) :
   arrange (ds.map Step.field) p = allocate ds p := by
   induction ds generalizing p with
   | nil => rfl
   | cons d ds ih => simp only [List.map_cons,arrange,allocate,ih]

theorem untouched (p : Cursors) (j side : Bool) (ne : j ≠ side) :
   boundary p side j = p j := by simp [boundary,ne]

theorem rootOffset (p : Cursors) (u : Packing.Decl) :
   (cell (boundary p u.temporary) u).part.lo = 0 := by
   have a := (countOK u.ty).2
   have c := rounded (p u.temporary)
   simp only [cell,whereAt,boundary,ite_true,Span.lo,beginAt,c,Nat.zero_add,a,Nat.mul_zero]

end Product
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
namespace Product
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

open WordVM.Reader (Tokens Text word identifier lex version eat nat?)

/-! Resolve every projection by its root and complete typed path,
never by a field's spelling alone. A selector is an ordered sequence
of member names and literal indices. The two constructors cannot
collide, even when the member is a decimal-looking identifier. -/
inductive Key where
   | member (name : Text)
   | element (index : Nat)
   deriving Repr, DecidableEq, BEq

abbrev Trail := List Key

structure Link where
   root : Text
   path : Trail
   symbol : Text
   ty : ScalarType
   deriving Repr

abbrev Index := List Link

def lookup (idx : Index) (root : Text) (path : Trail) :=
    idx.find? fun b => decide (b.root = root ∧ b.path = path)

theorem exactPath {idx name path x} (hit : lookup idx name path = some x) :
    x ∈ idx ∧ x.root = name ∧ x.path = path := by
   unfold lookup at hit
   have law := List.find?_some hit
   exact ⟨List.mem_of_find?_eq_some hit, of_decide_eq_true law⟩

def traversal : Nat → Tokens → Option (Trail × Tokens)
  | 0,_ => none
  | n+1,[46]::x::xs => do
      guard (identifier x)
      let (trail,tail) ← traversal n xs
      return (.member x :: trail,tail)
  | n+1,[91]::k::[93]::xs => do
      let v ← nat? k
      let (trail,tail) ← traversal n xs
      return (.element v :: trail,tail)
  | _+1,[46]::_ | _+1,[91]::_ => none
  | _+1,xs => some ([],xs)

def rewriteAt (idx : Index) (name : Text) (ts : Tokens) : Option (Text × Tokens) := do
  let (trail,tail) ← traversal (ts.length+1) ts
  let entry ← lookup idx name trail
  return (entry.symbol,tail)

theorem resolution {idx name ts symbol rest}
    (ok : rewriteAt idx name ts = some (symbol,rest)) :
    ∃ trail x, traversal (ts.length+1) ts = some (trail,rest) ∧
     x ∈ idx ∧ x.root = name ∧ x.path = trail ∧ x.symbol = symbol := by
  simp only [rewriteAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨⟨a,b⟩,p,x,hit,eq⟩ := ok
  obtain ⟨member,left,right⟩ := exactPath hit
  cases eq
  exact ⟨a,x,p,member,left,right,rfl⟩

def lowerNames (idx : Index) : Nat → Tokens → Option Tokens
  | _,[] => some []
  | 0,_::_ => none
  | n+1,x::xs => do
      if idx.any (fun link => link.root == x) then
         let (y,ys) ← rewriteAt idx x xs
         return y::(← lowerNames idx n ys)
      return x::(← lowerNames idx n xs)

/-! No original token may impersonate a generated binding. Require
both lookup keys and generated symbols to be unique, before parsing
any expressions or choosing a function selector. -/
def safeIndex (idx : Index) (ts : Tokens) :=
  decide (idx.map (fun x => (x.root,x.path))).Nodup &&
  decide (idx.map Link.symbol).Nodup &&
  idx.all (fun x => decide (x.symbol ∉ ts))

def resolve (idx : Index) (ts : Tokens) : Option Tokens := do
   guard (safeIndex idx ts)
   lowerNames idx (ts.length+1) ts

theorem freshNames {idx ts ys} (ok : resolve idx ts = some ys) :
    (idx.map (fun x => (x.root,x.path))).Nodup ∧
    (idx.map Link.symbol).Nodup ∧
    ∀ x ∈ idx, x.symbol ∉ ts := by
  simp only [resolve,guard,Option.bind_eq_bind] at ok
  split at ok
  next good =>
    simp only [safeIndex,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
       ] at good
    exact ⟨good.1.1,good.1.2,good.2⟩
  contradiction

theorem injective {α β : Type} (f : α → β) {xs : List α}
    (nd : (xs.map f).Nodup) {x y} (a : x ∈ xs) (b : y ∈ xs)
    (eq : f x = f y) : x = y := by
   induction xs with
   | nil => cases a
   | cons z zs ih =>
      rw [List.map_cons,List.nodup_cons] at nd
      rcases List.mem_cons.mp a with rfl|later
      · rcases List.mem_cons.mp b with rfl|tail
        · rfl
        exact (nd.1 (List.mem_map.mpr ⟨y,tail,eq.symm⟩)).elim
      rcases List.mem_cons.mp b with rfl|tail
      · exact (nd.1 (List.mem_map.mpr ⟨x,later,eq⟩)).elim
      exact ih nd.2 later tail

theorem unique {idx ts ys} (ok : resolve idx ts = some ys)
    {x y : Link} (mem : x ∈ idx) (mem' : y ∈ idx) :
    x.symbol = y.symbol ↔ x.root = y.root ∧ x.path = y.path := by
   obtain ⟨keys,sym,_⟩ := freshNames ok
   constructor
   · intro h
     have he := injective Link.symbol sym mem mem' h
     cases he
     exact ⟨rfl,rfl⟩
   rintro ⟨a,b⟩
   have h : (x.root,x.path) = (y.root,y.path) := Prod.ext a b
   cases injective (fun v : Link => (v.root,v.path)) keys mem mem' h
   rfl

/-! A type is already elaborated before allocation. A shape has a
finite number of leaves and may contain arbitrarily nested products.
A cut is not a dummy field: it contributes no value, name or slot. -/
inductive Item where
   | cut
   | leaf (path : Trail) (ty : ScalarType)
   deriving Repr

abbrev ShapePlan := List Item

def within (k : Key) : Item → Item
  | .cut => .cut
  | .leaf path ty => .leaf (k::path) ty

def wrap (xs : ShapePlan) : ShapePlan := .cut :: (xs ++ [.cut])

def repeatPlan (n : Nat) (m : ShapePlan) :=
    wrap ((List.range n).flatMap fun i => m.map (within (.element i)))

def recordPlan (pairs : List (Text × ShapePlan)) :=
    wrap (pairs.flatMap fun m => m.2.map (within (.member m.1)))

theorem neighboring {xs : ShapePlan} {k p t} :
    Item.leaf p t ∈ xs.map (within k) ↔
       ∃ q, Item.leaf q t ∈ xs ∧ p = k::q := by
   rw [List.mem_map]
   constructor
   · rintro ⟨r,mem,h⟩
     cases r with
     | cut => contradiction
     | leaf q z =>
        cases h
        exact ⟨q,mem,rfl⟩
   rintro ⟨q,mem,rfl⟩
   exact ⟨.leaf q t,mem,rfl⟩

theorem wrapped {xs p t} :
    Item.leaf p t ∈ wrap xs ↔ Item.leaf p t ∈ xs := by
  simp [wrap]

theorem indices {n xs p t} :
   Item.leaf p t ∈ repeatPlan n xs ↔
     ∃ i q, i < n ∧ Item.leaf q t ∈ xs ∧ p = .element i :: q := by
   rw [repeatPlan,wrapped,List.mem_flatMap]
   simp only [List.mem_range,neighboring]
   constructor
   · rintro ⟨i,lt,q,h,k⟩
     exact ⟨i,q,lt,h,k⟩
   rintro ⟨i,q,lt,h,k⟩
   exact ⟨i,lt,q,h,k⟩

theorem members {fields p t} :
   Item.leaf p t ∈ recordPlan fields ↔
    ∃ name xs q, (name,xs) ∈ fields ∧ Item.leaf q t ∈ xs ∧ p = .member name :: q := by
   rw [recordPlan,wrapped,List.mem_flatMap]
   simp only [neighboring]
   constructor
   · rintro ⟨⟨name,xs⟩,h,q,m,e⟩
     exact ⟨name,xs,q,h,m,e⟩
   rintro ⟨name,xs,q,h,m,e⟩
   exact ⟨(name,xs),h,q,m,e⟩

theorem outside {i n xs p t} (far : n ≤ i) :
    Item.leaf (.element i :: p) t ∉ repeatPlan n xs := by
   intro h
   obtain ⟨j,q,less,_,same⟩ := indices.mp h
   cases same
   omega

theorem fieldUnique {idx ts ys} (ok : resolve idx ts = some ys)
    {name trail l r} (h : lookup idx name trail = some l)
    (inside : r ∈ idx) :
    l.symbol = r.symbol ↔ name = r.root ∧ trail = r.path := by
   obtain ⟨mem,rfl,rfl⟩ := exactPath h
   exact unique ok mem inside

end Product
end Language
end LedgerVM

end
