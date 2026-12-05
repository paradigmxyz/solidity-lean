import Lean.Elab.Term
import Certify.SpecConnect.Probe
import Certify.SpecConnect.Under
import Certify.SpecConnect.FootprintMemo

/-!
# Each call's keccak256 footprint premise, derived once for the spec connection and the statement

A function that reads or writes mappings is proved of its erased tree under the premise of its own
calls (`NestedFootprintSep a idx ms ns`, Certify/SpecConnect/NestedFootprint.lean), and the published
statement assumes it call by call (`CallFootprintSep a tbl`, Certify/SpecConnect/Under.lean). Both
read it from one table, built here from the run's own data and nothing the driver writes:

* the caller `a`: the fixed-caller route's sender, `0x2000` (`fixedCaller`);
* the key positions `idx`: the positions of the function's address parameters in the exported
  spec's ABI (`addressPositions`), the keys a call adds to the caller's;
* the slots `ms` and `ns`: the mapping and mapping-of-mapping slots of the function's connected
  theorem (`fnSlots`, Certify/SpecConnect/Probe.lean: its tree's, with the spec's own when the
  connection reads them, which the request's does not: `requestSpecSlots`), deduplicated and
  sorted as the spec connection states them.

`footprintTable` has one row per function spec whose tree hashes a key into a literal slot, in the
bundle's order, and none for a function that reads no mapping: a spec with no mapping has the
empty table, and its statement has no premise.
-/

namespace Certify.SpecConnect

open SolidCore.Spec SolidCore.Refinement.Generic

/-- The fixed-caller route's sender: every stage call's `msg.sender`. -/
def fixedCaller : Nat := 0x2000

/-- The positions of a function's address parameters: the keys a call of it adds to the caller. -/
def addressPositions (ps : List Ty) : List Nat :=
  (List.range ps.length).filter fun i => ps[i]? == some .address

/-- A function's row from its selector, key positions and slots: none when it hashes no key into a
slot. -/
def footprintRow? (sel : Nat) (idx : List Nat) (slots : List Nat × List Nat) : Option FootprintRow :=
  if slots.1.isEmpty && slots.2.isEmpty then none else some (sel, idx, slots.1, slots.2)

/-- The key positions of each function spec of a bundle, in its order. -/
def keyPositions (b : Bundle) : List (List Nat) :=
  b.spec.specs.map fun fs => addressPositions fs.params

/-- **The footprint table** of the bundle `b` against the probe `pr` of its contract: one row per
function spec whose tree hashes a key into a literal slot, in the bundle's order. -/
def footprintTable (b : Bundle) (pr : Probe) (specSl : List Nat × List Nat := ([], [])) : List FootprintRow :=
  (b.spec.specs.zip pr.fns).filterMap fun (fs, (_, fp)) => match fp with
    | .tree _ _ sel t => (fnSlots t specSl).bind (footprintRow? sel (addressPositions fs.params))
    | _ => none

/-- Whether the request's spec connection reads the spec's own mapping slots (`Config.specSlots`):
it does not, so neither does the statement's table. Certify/SpecConnect/Part.lean configures the
connection with it. -/
def requestSpecSlots : Bool := false

/-- The table of a contract and its bundle, with the spec's slots `specSl`, on the plain erasure.
On the unrolled stage it finds the functions without loops that read mappings, which is enough to
refuse such a run (the footprint route is not stated there); this module does not import the
unrolled probe, whose module would select the unrolled stage for every run that imports it. -/
def footprintTableOf
    (contract? : Except SolidCore.Solidity.TypeCheck.TypeError SolidCore.Solidity.TypeCheck.CheckedContract)
    (fuel : Nat) (b : Bundle) (specSl : List Nat × List Nat) : Except String (List FootprintRow) :=
  (probe contract? fuel b).map (footprintTable b · specSl)

/-! ## Evaluation, for the statement -/

open Lean Meta Elab

/-- The type of a table's evaluation: `Except String (List FootprintRow)`. -/
def tableTy : Expr :=
  mkApp2 (mkConst ``Except [Level.zero, Level.zero]) (mkConst ``String)
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``SolidCore.Spec.FootprintRow))

unsafe def evalTableUnsafe (e : Expr) : MetaM (Except String (List FootprintRow)) :=
  Meta.evalExpr (Except String (List FootprintRow)) tableTy e

/-- The value of a closed table term, computed by the interpreter. Untrusted: it only proposes the
premise the statement states, which the spec connection's theorems must then prove under. -/
@[implemented_by evalTableUnsafe]
opaque evalTable (e : Expr) : MetaM (Except String (List FootprintRow))

/-- **The table of the terms `contract`, `fuel` and `bundle`** (a run's Lowering `contract?` and
`fuel`, and its exported bundle constant), by evaluating `footprintTableOf`, with the spec's slots
when the request's connection reads them (`requestSpecSlots`). -/
def tableOfTerms (contract fuel : Lean.Term) (bundle : Name) :
    TermElabM (Except String (List FootprintRow)) := do
  let specSl ← if requestSpecSlots then specSlots bundle else pure ([], [])
  let stx ← `(Certify.SpecConnect.footprintTableOf $contract $fuel $(mkIdent bundle) $(quote specSl))
  let e ← Term.elabTermEnsuringType stx tableTy
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar then return .error "the footprint table's inputs are not closed terms"
  evalTable e

/-- A row as Lean source: `(sel, [idx], [ms], [ns])`. -/
def rowText (r : FootprintRow) : String :=
  s!"({r.1}, {r.2.1}, {r.2.2.1}, {r.2.2.2})"

/-- The table as Lean source: `[rows]`. -/
def tableText (tbl : List FootprintRow) : String :=
  "[" ++ ", ".intercalate (tbl.map rowText) ++ "]"

/-- The premise of the table as Lean source, a predicate on calls:
`SolidCore.Spec.CallFootprintSep 8192 [rows]`. -/
def premiseText (tbl : List FootprintRow) : String :=
  s!"SolidCore.Spec.CallFootprintSep {fixedCaller} {tableText tbl}"

end Certify.SpecConnect
