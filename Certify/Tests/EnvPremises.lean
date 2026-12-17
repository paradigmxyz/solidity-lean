import Certify.Tests.NestedMap
import Certify.Shape.Part

/-! # Tests of the statement's footprint premise derivation (Certify/SpecConnect/Footprint.lean)

The statement's per-call premise is the footprint table of the connected theorems, derived in Lean
from the spec connection's own slot computation (`Certify.SpecConnect.fnSlots`: the tree's and the
spec's mapping slots, deduplicated and sorted) and the export's ABI (the address parameters' positions),
one row per function in the bundle's order; the Shape part reads the same row back from each connected
theorem's type (`footprintRowOf`).

* A function over one mapping gets the row `(sel, idx, [slot], [])`, one over a mapping of mappings
  `(sel, idx, [], [slot])`, one over no mapping none; in the bundle's order.
* A row's premise elaborates to the connected theorem's own (`fp_meets`'s), and the Shape part's
  reader takes its literals.
* A statement that leaves the premise out is refused: the connected theorem is no VC without it, and
  the premise audit refuses the global form as an assumption with no witness. -/

namespace Certify.Tests.EnvPremises

open Lean Meta Elab
open SolidCore.Spec SolidCore.Refinement SolidCore.Refinement.Generic Certify.SpecConnect

/-- A write to `m[arg 0]` for the mapping at slot 0. -/
def flatTree : Tree := .halt true [] [(WExpr.hash (WExpr.arg 0) (WExpr.lit 0), WExpr.arg 1)] []

/-- A write to slot 0. -/
def plainTree : Tree := .halt true [] [(WExpr.lit 0, WExpr.arg 1)] []

-- Each function's slots, as the spec connection states its theorem.
#guard fnSlots flatTree ([], []) == some ([0], [])
#guard fnSlots Certify.Tests.NestedMap.approve_tree ([], []) == some ([], [0])
#guard fnSlots plainTree ([], []) == some ([], [])
-- A mapping only the spec reads is the function's too.
#guard fnSlots plainTree ([3], []) == some ([3], [])
-- A slot of a mapping of mappings is not also a first-level slot.
#guard fnSlots flatTree ([], [0]) == some ([], [0])

-- The key positions: the address parameters.
#guard addressPositions [.address, .uint 256] == [0]
#guard addressPositions [.uint 256, .address, .address] == [1, 2]
#guard addressPositions [] == []

/-- A function spec with an address first. -/
def fs (sel : Nat) : FnSpec :=
  { name := s!"T.f{sel}", selector := sel, params := [.address, .uint 256], rets := [], payable := false,
    requires := [], ensures := [], succeedsIf := [] }
/-- A spec of four functions: flat, nested, no mapping, flat again. -/
def B : Bundle where
  fuel := 0
  spec := { name := "T", fns := [], invariants := [], ghosts := [], specs := [fs 1, fs 2, fs 3, fs 4] }
/-- Its probe, as the spec connection evaluates it. -/
def pr : Probe where
  specName := "T"
  contractName := "T"
  deployed := some []
  fns := [("T.f1", .tree 2 0 1 flatTree), ("T.f2", .tree 2 0 2 Certify.Tests.NestedMap.approve_tree),
    ("T.f3", .tree 2 0 3 plainTree), ("T.f4", .tree 2 0 4 flatTree)]

-- One row per function that reads a mapping, in the bundle's order; none for the one that does not.
#guard premiseText (footprintTable B pr) ==
  "SolidCore.Spec.CallFootprintSep 8192 [(1, [0], [0], []), (2, [0], [], [0]), (4, [0], [0], [])]"
#guard footprintTable B { pr with fns := [("T.f3", .tree 2 0 3 plainTree)] } == []

-- A row's premise is the connected theorem's, and the Shape part reads its literals back.
#eval show TermElabM Unit from do
  let ci ← getConstInfo ``Certify.Tests.NestedMap.fp_meets
  let d := ci.type.getArg! 0
  let .ok stx := Parser.runParserCategory (← getEnv) `term
      "fun (ρ : SolidCore.Refinement.Generic.Val) => SolidCore.Spec.NestedFootprintSep 8192 [0] [] [0] ρ.args"
    | throwError "the premise does not parse"
  let e ← Term.elabTerm stx none
  unless ← isDefEq e d do throwError "the premise {e} is not fp_meets's {d}"
  let .lam _ _ body _ := d | throwError "fp_meets's premise is not a function of the evaluation"
  unless Certify.Shape.natList? (body.getArg! 1) == some [0] && Certify.Shape.natList? (body.getArg! 3) == some [0] do
    throwError "the Shape part does not read the premise's slots"

/-- **Control: without its premise the connected theorem is no VC**: the published theorem must state it. -/
example : TreeMeetsFixed Certify.Tests.NestedMap.spec Certify.Tests.NestedMap.approve_spec
    Certify.Tests.NestedMap.ctx 2 Certify.Tests.NestedMap.approve_tree ∨ True := by
  fail_if_success (left; exact Certify.Tests.NestedMap.fp_meets)
  exact Or.inr trivial

namespace e1
/-- An expected-style statement conditional on the global flat premise, with no witness for it. -/
def S : Prop := (∀ A ∈ [SolidCore.Spec.MapSlotsSeparated [0]], A) → 1 = 1
end e1
#eval Certify.Tests.NestedMap.expect ``e1.S true "MapSlotsSeparated"

namespace e2
/-- The same with the refuted global nested premise. -/
def S : Prop := (∀ A ∈ [SolidCore.Spec.NestedSlotsSeparated [] [0]], A) → 1 = 1
end e2
#eval Certify.Tests.NestedMap.expect ``e2.S true "NestedSlotsSeparated"

end Certify.Tests.EnvPremises
