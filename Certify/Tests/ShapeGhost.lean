import Certify.Shape.Ghost

/-! # Tests of the ghost-code route of the shape part (no certified corpus entry has ghost code)

A synthetic export with two functions: `mint` assigns the ghost `sum`, `get` assigns none. Its
per-entry `find?`-by-index facts hold by the kernel's evaluation (`rfl`), the export's ghost step is
the identity on `get`'s calls (`ghostStep_id_on`) though not everywhere, the kinded conditions
`GVCs` reduce to one condition and one `find?` fact per function, and a wrong index is refuted. -/

namespace Certify.Tests.ShapeGhost

open SolidCore.Spec SolidCore.Refinement Certify.SpecToBytecode

def mintSpec : FnSpec :=
  { name := "G.mint", selector := 0x40c10f19, params := [.uint 256], rets := [], payable := false,
    requires := [], ensures := [], succeedsIf := [], ghostSets := [("sum", [], .lit 1)] }

def getSpec : FnSpec :=
  { name := "G.get", selector := 0x6d4ce63c, params := [], rets := [], payable := false,
    requires := [], ensures := [], succeedsIf := [] }

def bundle : Bundle :=
  { spec := { name := "G", fns := [], invariants := [], ghosts := ["sum"], specs := [mintSpec, getSpec] }, fuel := 64 }

def fnMint : Abi.Fn := ⟨0x40c10f19, [.uint 256]⟩
def fnGet : Abi.Fn := ⟨0x6d4ce63c, []⟩

/-- The per-entry fact: each spec is the first of its selector, at its index. -/
theorem find_mint : bundle.spec.specs.find? (fun fs => fs.selector == fnMint.sel) = some bundle.spec.specs[0] := rfl
theorem find_get : bundle.spec.specs.find? (fun fs => fs.selector == fnGet.sel) = some bundle.spec.specs[1] := rfl

/-- A spec at the wrong index is refuted. -/
example : (bundle.spec.specs.find? (fun fs => fs.selector == fnGet.sel)).map (·.selector) ≠ some bundle.spec.specs[0].selector := by
  decide

/-- The export has ghost code: its ghost step is not the identity everywhere (the check
`exportStep_id` needs fails). -/
example : (bundle.spec.specs.all fun fs => fs.ghostSets.isEmpty) = false := by decide

/-- On `get`'s calls the export's ghost step is the identity. -/
example (s : List (Nat × Nat)) (call : SolarTV.Call) (h : SolidCore.Verify.VC.stageScope fnGet s call) (g : Ghost) :
    Shapes.exportStep bundle call g = g :=
  ghostStep_id_on (fs := getSpec) (by decide) find_get rfl call h g

/-- The kinded conditions of the two entries are one condition and one `find?` fact each. -/
example (Tm Tg : SolidCore.Refinement.Generic.Tree) (hm : TreeMeetsGhost bundle mintSpec ctx0 1 Tm)
    (hg : TreeMeetsFixed bundle getSpec ctx0 0 Tg) :
    GVCs bundle bundle.spec.specs [⟨fnMint, Tm, .ghost⟩, ⟨fnGet, Tg, .fixed⟩] :=
  ⟨⟨hm, find_mint⟩, ⟨hg, find_get⟩, trivial⟩

/-- A `fixed` entry for the ghost-assigning function is refused by the table's kind check. -/
example (core : SolidCore.Solidity.Source.Contract) (fuel : Nat) (fns : List Abi.Fn) (Tm Tg : SolidCore.Refinement.Generic.Tree) :
    gtableOk core fuel fns bundle.spec.specs [⟨fnMint, Tm, .fixed⟩, ⟨fnGet, Tg, .fixed⟩] = false := by
  simp [gtableOk, bundle, mintSpec]

/-- info: 'Certify.SpecToBytecode.holdsGhost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holdsGhost

/-- info: 'Certify.SpecToBytecode.ghostStep_id_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ghostStep_id_on

end Certify.Tests.ShapeGhost
