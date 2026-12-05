import Certify.Tests.Footprint.Tok
import Certify.Tests.Footprint.Specs
import Certify.SpecConnect.Command

/-! # The footprint route through the spec connection

`certify_spec` on the Lean-built `Tok` (Certify/Tests/Footprint/Tok.lean) with Lean-built specs, as
the request's spec connection configures it (`ghostFixed`, no spec slots):

* `flatB`, `transfer(to, value)` over the mapping at slot 0, keyed by the caller and `to`: its
  third ensures (`to == msg.sender || balanceOf[to] == value`) holds only when the two slots differ
  for different keys;
* `nestedB`, `approve(spender, value)` over the mapping of mappings at slot 1, with a succeeds-if
  condition (`msg.value == 0`), so it goes through `_meets0` and `_succeeds`.

Each function is proved under its calls' own footprint premise, `TreeMeetsFixedOn` of
`NestedFootprintSep 8192 idx ms ns` and `HoldsFnUnder` of it on the call's argument words, with the
three axioms; no theorem of either run mentions `NestedSlotsSeparated` or `MapSlotsSeparated`. The
mutant `mutB` (`balanceOf[to] == value + 1`) is refused, its verdict naming the failure. -/

namespace Certify.Tests.Footprint

open SolidCore.Spec

/-- The scratch directory of these runs. -/
def dir : System.FilePath := ".lake/certify-footprint"

/-- A verdict, as these tests read it. -/
structure VerdictView where
  ok : Bool
  proved : List String
  deriving Lean.FromJson

/-- The verdict `certify_spec` wrote to `dir / file`. -/
def verdict (file : String) : IO VerdictView := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / file)) >>= Lean.fromJson?)

end Certify.Tests.Footprint

#eval show IO Unit from IO.FS.createDirAll Certify.Tests.Footprint.dir

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
certify_spec Certify.Tests.FootprintFlat from
  { «namespace» := `Certify.Tests.Footprint.Tok, bundle := `Certify.Tests.Footprint.flatB,
    ghostFixed := true, specSlots := false, output := some (Certify.Tests.Footprint.dir / "flat.json") }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
certify_spec Certify.Tests.FootprintNested from
  { «namespace» := `Certify.Tests.Footprint.Tok, bundle := `Certify.Tests.Footprint.nestedB,
    ghostFixed := true, specSlots := false, output := some (Certify.Tests.Footprint.dir / "nested.json") }

-- The mutant is refused: its verdict is not ok and proves nothing.
#guard_msgs (drop error) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
certify_spec Certify.Tests.FootprintMut from
  { «namespace» := `Certify.Tests.Footprint.Tok, bundle := `Certify.Tests.Footprint.mutB,
    ghostFixed := true, specSlots := false, output := some (Certify.Tests.Footprint.dir / "mut.json") }

open Lean in
#eval show MetaM Unit from do
  for (file, ok) in [("flat.json", true), ("nested.json", true), ("mut.json", false)] do
    let v ← Certify.Tests.Footprint.verdict file
    unless v.ok == ok && v.proved.isEmpty == !ok do throwError "{file}: ok {v.ok}, proved {v.proved}"
  if (← getEnv).contains `Certify.Tests.FootprintMut.transfer_holds then
    throwError "the mutant's theorem was declared"
  -- No connected theorem names a global hash premise.
  for n in [`Certify.Tests.FootprintFlat.transfer_holds, `Certify.Tests.FootprintNested.approve_holds,
      `Certify.Tests.FootprintFlat.transfer_meets, `Certify.Tests.FootprintNested.approve_meets] do
    let ci ← getConstInfo n
    for g in [``SolidCore.Spec.NestedSlotsSeparated, ``SolidCore.Spec.MapSlotsSeparated] do
      if ci.type.getUsedConstants.contains g then throwError "{n} assumes {g}"

/-- info: Certify.Tests.FootprintFlat.transfer_holds {c : SolidCore.Solidity.TypeCheck.CheckedContract}
  (hc : Certify.Tests.Footprint.Tok.contract? = Except.ok c) (step : SolidCore.Spec.GhostStep)
  (hstep :
    ∀ (call : SolarTV.Call),
      SolidCore.Verify.VC.stageScope Certify.Tests.FootprintFlat.fn_transfer Certify.Tests.FootprintFlat.deployed call →
        ∀ (g : SolidCore.Spec.Ghost), step call g = g) :
  SolidCore.Spec.HoldsFnUnder
    (fun call => SolidCore.Spec.NestedFootprintSep 8192 [0] [0] [] (SolidCore.Spec.callArgs call))
    (SolidCore.Refinement.solidCore Certify.Tests.Footprint.Tok.fuel) c
    (SolidCore.Verify.VC.stageScope Certify.Tests.FootprintFlat.fn_transfer Certify.Tests.FootprintFlat.deployed)
    Certify.Tests.FootprintFlat.spec Certify.Tests.FootprintFlat.ctxOf step Certify.Tests.FootprintFlat.transfer_spec -/
#guard_msgs (whitespace := lax) in
#check Certify.Tests.FootprintFlat.transfer_holds

/-- info: 'Certify.Tests.FootprintFlat.transfer_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Certify.Tests.FootprintFlat.transfer_holds

/-- info: 'Certify.Tests.FootprintNested.approve_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Certify.Tests.FootprintNested.approve_holds

/-- info: Certify.Tests.FootprintNested.approve_meets :
  SolidCore.Spec.TreeMeetsFixedOn (fun ρ => SolidCore.Spec.NestedFootprintSep 8192 [0] [] [1] ρ.args)
    Certify.Tests.FootprintNested.spec Certify.Tests.FootprintNested.approve_spec Certify.Tests.FootprintNested.ctx 2
    Certify.Tests.FootprintNested.approve_tree -/
#guard_msgs (whitespace := lax) in
#check Certify.Tests.FootprintNested.approve_meets
