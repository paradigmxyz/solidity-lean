import Lean.Data.Json
import Verify.LoopSource.Equiv.Inv
import Certify.Schema.Document

/-!
# The invariant inference tool's candidates, as values

A candidate invariant and measure arrive as the schema's `loop_candidate` document
(`crates/certify-schema/src/invariant.rs`): words, formulas, leaves and trees constructor for
constructor, externally tagged with their fields by name (`{"bin": {"op": "add", "a": .., "b": ..}}`,
`"caller"`), numbers that may exceed `2 ^ 53` as decimal strings. `WordJ`, `FormulaJ`, `InvariantJ`
and `LoopCandidate` mirror them with derived decoders and encoders; `Certify.Loop.Leaves` writes the
leaves with the same words. The schema's `mod` is the fragment's `BinOp.mod` (the remainder, `0`
for a zero divisor), both ways.

The candidates are untrusted: the kernel checks every sequent they give.
-/

namespace Certify.Loop.InferJson

open Lean SolidCore.Refinement.Generic Verify.LoopSource.Equiv.Inv
open Certify.Schema (BigInt)

/-! ## The schema's words and formulas -/

/-- A unary word operation as the schema names it. -/
inductive UnOpJ where
  | iszero | not
  deriving FromJson, ToJson, Repr, Inhabited, DecidableEq

/-- A binary word operation as the schema names it (`mod` last, as schema 2.4 appends it). -/
inductive BinOpJ where
  | add | sub | mul | div | lt | gt | eq | and | or | xor | shl | shr | byte | mod
  deriving FromJson, ToJson, Repr, Inhabited, DecidableEq

/-- A word (`invariant::WExpr`): `lit`'s `n` and `init`'s `slot` are decimal strings. -/
inductive WordJ where
  | caller
  | lit (n : BigInt)
  | arg (i : Nat)
  | init (slot : BigInt)
  | un (op : UnOpJ) (a : WordJ)
  | bin (op : BinOpJ) (a b : WordJ)
  | sinit (k : WordJ)
  | sel (c a b : WordJ)
  | hash (a b : WordJ)
  deriving FromJson, ToJson, Repr, Inhabited

/-- A formula (`invariant::F`). -/
inductive FormulaJ where
  | fact (e : WordJ) (b : Bool)
  | le (a b : WordJ)
  | lt (a b : WordJ)
  | eq (a b : WordJ)
  | lin (a b c d : WordJ)
  | or (f g : FormulaJ)
  | not (f : FormulaJ)
  deriving FromJson, ToJson, Repr, Inhabited

/-- An invariant (`invariant::Invariant`): its conjuncts and measure. -/
structure InvariantJ where
  conjuncts : Array FormulaJ
  measure : WordJ
  deriving FromJson, ToJson, Repr, Inhabited

/-- Where a candidate comes from. -/
inductive CandidateSource where
  | annotation | inferred
  deriving FromJson, ToJson, Repr, Inhabited, DecidableEq

/-- A `loop_candidate` document's body (`invariant::LoopCandidate`): the MIR loop's invariant and,
for the while route, the source loop's. -/
structure LoopCandidate where
  «function» : String
  selector : Nat
  loop : Nat
  source : CandidateSource
  invariant : InvariantJ
  source_invariant : Option InvariantJ
  deriving FromJson, ToJson, Repr, Inhabited

/-! ## Between the schema's words and the fragment's -/

/-- The fragment's unary operation. -/
def UnOpJ.toOp : UnOpJ → UnOp
  | .iszero => .iszero | .not => .not

/-- The fragment's binary operation. -/
def BinOpJ.toOp : BinOpJ → Except String BinOp
  | .add => .ok .add | .sub => .ok .sub | .mul => .ok .mul | .div => .ok .div | .lt => .ok .lt
  | .gt => .ok .gt | .eq => .ok .eq | .and => .ok .and | .or => .ok .or | .xor => .ok .xor
  | .shl => .ok .shl | .shr => .ok .shr | .byte => .ok .byte | .mod => .ok .mod

/-- The schema's name of a unary operation. -/
def UnOpJ.ofOp : UnOp → UnOpJ
  | .iszero => .iszero | .not => .not

/-- The schema's name of a binary operation. -/
def BinOpJ.ofOp : BinOp → BinOpJ
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .lt => .lt | .gt => .gt
  | .eq => .eq | .and => .and | .or => .or | .xor => .xor | .shl => .shl | .shr => .shr
  | .byte => .byte | .mod => .mod

/-- A natural number the schema writes as a decimal string. -/
def wordNat (what : String) (b : BigInt) : Except String Nat :=
  if b.val < 0 then .error s!"{what}: {b.val} is negative" else .ok b.val.toNat

/-- The fragment's word. -/
def WordJ.toWExpr : WordJ → Except String WExpr
  | .caller => .ok .caller
  | .lit n => return .lit (← wordNat "lit" n)
  | .arg i => .ok (.arg i)
  | .init s => return .init (← wordNat "init" s)
  | .un op a => return .un op.toOp (← a.toWExpr)
  | .bin op a b => return .bin (← op.toOp) (← a.toWExpr) (← b.toWExpr)
  | .sinit k => return .sinit (← k.toWExpr)
  | .sel c a b => return .sel (← c.toWExpr) (← a.toWExpr) (← b.toWExpr)
  | .hash a b => return .hash (← a.toWExpr) (← b.toWExpr)

/-- The schema's word. -/
def WordJ.ofWExpr : WExpr → WordJ
  | .caller => .caller
  | .lit n => .lit ⟨n⟩
  | .arg i => .arg i
  | .init s => .init ⟨s⟩
  | .un op a => .un (UnOpJ.ofOp op) (WordJ.ofWExpr a)
  | .bin op a b => .bin (BinOpJ.ofOp op) (WordJ.ofWExpr a) (WordJ.ofWExpr b)
  | .sinit k => .sinit (WordJ.ofWExpr k)
  | .sel c a b => .sel (WordJ.ofWExpr c) (WordJ.ofWExpr a) (WordJ.ofWExpr b)
  | .hash a b => .hash (WordJ.ofWExpr a) (WordJ.ofWExpr b)

/-- The fragment's formula. -/
def FormulaJ.toF : FormulaJ → Except String F
  | .fact e b => return .fact (← e.toWExpr) b
  | .le a b => return .le (← a.toWExpr) (← b.toWExpr)
  | .lt a b => return .lt (← a.toWExpr) (← b.toWExpr)
  | .eq a b => return .eq (← a.toWExpr) (← b.toWExpr)
  | .lin a b c d => return .lin (← a.toWExpr) (← b.toWExpr) (← c.toWExpr) (← d.toWExpr)
  | .or f g => return .or (← f.toF) (← g.toF)
  | .not f => return .not (← f.toF)

/-- The invariant's conjuncts and measure in the fragment. -/
def InvariantJ.toInv (i : InvariantJ) : Except String (List F × WExpr) :=
  return (← i.conjuncts.toList.mapM FormulaJ.toF, ← i.measure.toWExpr)

/-- A `loop_candidate` document's body, decoded once: the source loop's invariant (the while
route's), if any, and the MIR loop's. The whole body is checked against the schema's form first
(every field, and no other). -/
def candidateOfDocument (body : Json) : Except String (Option (List F × WExpr) × (List F × WExpr)) := do
  Certify.Schema.checkForm "loop_candidate" Certify.Schema.Form.loopCandidate body
  let c : LoopCandidate ← fromJson? body
  return (← c.source_invariant.mapM InvariantJ.toInv, ← c.invariant.toInv)

/-- A `loop_candidate` document's text (its envelope), decoded once: the source loop's invariant,
if any, and the MIR loop's. -/
def candidateOfText (text : String) : Except String (Option (List F × WExpr) × (List F × WExpr)) := do
  candidateOfDocument (← Certify.Schema.openEnvelope "loop_candidate" (← Certify.Schema.parseDocument text))

end Certify.Loop.InferJson
