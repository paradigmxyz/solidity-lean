import Certify.Loop.ResourcesCore

/-!
# `certify_loop_inventory`: the export's spec inventory

The command form of solar's `loop_final.py` `LoopSpecInventory` module: that the export is of this
run's source bytes, which functions it specifies (by name and selector, in order), and, when some
function has no spec, that the export has no contract invariant and for each such function no entry
of its name or selector. Each is `decide +kernel` on the export's constants, as the Python wrote it.
-/

namespace Certify.Loop.Inventory

open Lean Elab Command
open Certify.Loop

set_option hygiene false

/-- A loop function the export does not specify. -/
structure NoSpec where
  fn : String
  /-- `Contract.fn`, the export's name of it. -/
  qualified : String
  sel : Nat
  deriving FromJson, Repr, Inhabited

/-- `certify_loop_inventory`'s input. -/
structure InventoryInput where
  ns : String
  /-- The export's manifest constant, e.g. `Certified.x.gen.C.Spec.manifest`. -/
  manifest : String
  /-- The export's bundle, e.g. `Certified.x.gen.C.Spec.C`. -/
  bundle : String
  sourceSha256 : String
  inventory : List (String × Nat)
  nospec : List NoSpec
  deriving FromJson, Repr, Inhabited

def num (n : Nat) : Term := Syntax.mkNumLit (toString n)

def runInventory (j : Json) : CommandElabM Unit := do
  let r : InventoryInput ← decode "inventory" j
  let ns := identOf r.ns
  let sha := identOf (r.manifest ++ ".sourceSha256")
  let specsMap := identOf (r.bundle ++ ".spec.specs.map")
  let specsAll := identOf (r.bundle ++ ".spec.specs.all")
  let invs := identOf (r.bundle ++ ".spec.invariants")
  let cmds : Array (String × Syntax) ← liftMacroM do
    let mut out : Array (String × Syntax) := #[]
    out := out.push ("source_is_fresh", ← `(command|
      theorem source_is_fresh : $sha = $(Syntax.mkStrLit r.sourceSha256) := by
        decide +kernel))
    let items ← r.inventory.toArray.mapM fun (n, s) => `(($(Syntax.mkStrLit n), $(num s)))
    out := out.push ("inventory", ← `(command|
      theorem inventory : $specsMap (fun s => (s.name, s.selector)) = [$items,*] := by
        decide +kernel))
    -- With a function the export does not specify (a True part), the export has no contract
    -- invariant either (loop_final.py states it only then).
    unless r.nospec.isEmpty do
      out := out.push ("no_invariants", ← `(command|
        theorem no_invariants : $invs = [] := by
          decide +kernel))
    for ns' in r.nospec do
      let id := mkIdent (Name.mkSimple s!"{ns'.fn}_no_spec")
      out := out.push (s!"{ns'.fn}_no_spec", ← `(command|
        theorem $id :
            ($specsAll fun s => s.name != $(Syntax.mkStrLit ns'.qualified) && s.selector != $(num ns'.sel)) = true := by
          decide +kernel))
    pure out
  elabCommand (← `(command| namespace $ns))
  for (d, stx) in cmds do
    elabDecl "inventory" d stx
  elabCommand (← `(command| end $ns))

syntax (name := loopInventory) "certify_loop_inventory " (str <|> ident) : command

@[command_elab loopInventory]
def elabLoopInventory : CommandElab := fun stx => do runInventory (← jsonOfSource stx[1])

end Certify.Loop.Inventory
