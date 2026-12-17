import VerifiedCompiler.Validation.Regions

/-!
# Independent checks for candidate byte strings

A candidate gets no credit for agreeing on sample arguments. Compare the
source tree with a tree recovered from the runtime; both carry the complete
error and return branches. The resulting proof refers only to the public
source semantics and literal image.
-/

namespace VerifiedCompiler.Alternatives

open SolarTV SolarTV.EVM.State EvmRules LedgerVM Harvest
open LedgerVM.Language

def hints (types : List (List ScalarType)) : List Shape :=
  types.flatMap (Width.Path.shapesOf 0)

/-- Compare complete entry trees, trying both operand orders when the
normalization permits it. Argument shapes guide rewrites, not assumptions. -/
def compare {α : Type} {f : Language.Front α} (k : Circuit f)
    (suggest : α → List Shape) (m : Image) (n : Nat) :
    Option (PLift (Language.Preserves f.read m)) := do
  let p ← f.parse m.source
  let l := (f.semantics p).layout
  let hs := suggest p
  match left : sourceTree k m.source l, right : nativeTree m l n with
  | some x, some y =>
    if h : Reaching.matchesAt hs x y = true then
      return ⟨Flow.forEntries k left right (fun w e => Reaching.compareAt h l w e)⟩
    else none
  | _, _ => none

/-- Recompute the concrete key preimage at the point of the memory read. -/
def keyed (m : Image) (n : Nat) :
    Option (PLift (Variable.Preserves Variable.read m)) := do
  let p ← Variable.parse m.source
  let hs := guesses ⟨Keyed.layout 0, p.entries⟩
  let base := p.field.base
  if safe : priceSafe m = true then
    match left : Reaching.sourceTree m.source base, right : Reaching.targetTree m base hs n with
    | some x, some y =>
      if h : Reaching.matchesAt hs x y = true then
        return ⟨Reaching.nativeCode left safe right h⟩
      else none
    | _, _ => none
  else none

open LedgerVM.Indexing

/-- One region of an exhaustive input partition. Its equalities are used
only under the region invariant proved by the covering theorem. -/
private def part (l : Layout) (m : Image) (n : Nat) (x : Tree) (hs : List Shape) (g : Facts) :
    Option (PLift (Same l m n x g)) :=
  match found : segment l m n g with
  | none => none
  | some y =>
    if hit : Reaching.matchesAt hs (specialize g x) y = true then
      some ⟨⟨y, found, fun e w len _ => Reaching.compareAt hit l w e len⟩⟩
    else none

private def allParts (l : Layout) (m : Image) (n : Nat) (x : Tree) (hs : List Shape) :
    (gs : List Facts) → Option (PLift (∀ g ∈ gs, Same l m n x g))
  | [] => some ⟨fun _ h => False.elim (List.not_mem_nil h)⟩
  | a :: more => do
    let head ← part l m n x hs a
    let tail ← allParts l m n x hs more
    return ⟨fun g h => (List.mem_cons.mp h).elim
      (fun same => same.symm ▸ head.down) (tail.down g)⟩

/-- Split on the first argument. The last case includes every word outside
the enumerated interval. The cut size affects search, not the domain. -/
def indexed (m : Image) (n : Nat) :
    Option (PLift (Language.Preserves Indexed.source.read m)) :=
  match parsed : Indexed.read m.source with
  | none => none
  | some p => do
    if legal : Indexed.compiler.admissible p = true then
      if safe : priceSafe m = true then
        let hs := hints (p.methods.map (·.args))
        let axes : List Axis := [⟨readIndex 0, min 16 p.fields.length⟩]
        let proof ← allParts (Packing.table p.fields) m n (Indexed.compiler.tree p) hs (grid axes)
        return ⟨translation (f := Indexed.source) Indexed.compiler parsed legal safe
          (axes := axes) proof.down⟩
      else none
    else none

/-- Materialize the source tree once before checking every region.
The tree is a hint. It must equal the typed lowering, and all partitions
including the out-of-range region are still checked. -/
def indexedBy (m : Image) (n : Nat) (x : Tree) : Bool :=
  (Indexed.read m.source).any fun p =>
    let hs := hints (p.methods.map (·.args))
    let axes : List Axis := [⟨readIndex 0, min 16 p.fields.length⟩]
    Indexed.compiler.admissible p && priceSafe m && decide (Indexed.compiler.tree p = x) &&
      (allParts (Packing.table p.fields) m n x hs (grid axes)).isSome

theorem indexedBy_ok {m : Image} {n : Nat} {x : Tree}
    (hit : indexedBy m n x = true) : (indexed m n).isSome = true := by
  unfold indexed
  split
  next h => simp [indexedBy, h] at hit
  next p h =>
    simp only [indexedBy, h, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hit
    obtain ⟨⟨⟨legal, safe⟩, same⟩, yes⟩ := hit
    cases same
    obtain ⟨checked, found⟩ := Option.isSome_iff_exists.mp yes
    simp only [dite_eq_left legal, dite_eq_left safe, found,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

end VerifiedCompiler.Alternatives
