import Certify.SpecConnect.Probe
import Verify.LoopSource.Proof.EraseLoop
import Verify.LoopSource.Invariant.Final

/-!
# The loop and while routes' probes

For a function the generic stage does not erase: its argument widths and the tree of its loop
erasure (`eraseLoopStmt`, then `brTree`), as `TreeLoop.contractLoopCheck` reads them; and, for a
function whose loop is a `while` loop, the tree of its while erasure with the loop data the driver's
obligation module proposed (`Final.whileOf`). A module imports this file for `--loops`.
-/

namespace Certify.SpecConnect

open SolidCore.Refinement.Generic

/-- The loop probe of the spec functions the generic stage does not erase, by name. -/
def loopProbe (contract? : Except SolidCore.Solidity.TypeCheck.TypeError SolidCore.Solidity.TypeCheck.CheckedContract)
    (fuel : Nat) (b : SolidCore.Spec.Bundle) : List (String × LoopProbe) :=
  match contract? with
  | .error _ => []
  | .ok c => b.spec.specs.filterMap fun fs =>
    match c.core.findFunctionBySelector? fs.selector with
    | none => none
    | some f =>
      match eraseFn (envOf c.core) fuel f with
      | some _ => none
      | none => some (fs.name,
        match widthsOf f.params f.paramAbiCleanups with
        | none => .noWidths
        | some ws =>
          if f.returns.all wordBinding then
            match (Loop.eraseLoopStmt { envOf c.core with facts := argFacts ws 0 } fuel f.body
                (initState f)).bind (brTree f (argFacts ws 0)) with
            | none => .noLoop
            | some t => .tree fs.succeedsIf.length fs.selector ws t
          else .returns)

/-- The while probe of the spec function `name` with the loop data `wd`. -/
def whileProbe (contract? : Except SolidCore.Solidity.TypeCheck.TypeError SolidCore.Solidity.TypeCheck.CheckedContract)
    (fuel : Nat) (b : SolidCore.Spec.Bundle) (name : String) (wd : Verify.LoopSource.Invariant.WhileData) :
    Option WhileProbe :=
  match contract? with
  | .error _ => none
  | .ok c => (b.spec.specs.find? (·.name == name)).map fun fs =>
    match c.core.findFunctionBySelector? fs.selector with
    | none => .missing
    | some f =>
      match widthsOf f.params f.paramAbiCleanups with
      | none => .noWidths
      | some ws =>
        if f.returns.all wordBinding then
          match Verify.LoopSource.Invariant.Final.whileOf contract? fs.selector fuel wd with
          | none => .noWhile
          | some (n, _, t) => .tree fs.succeedsIf.length fs.selector ws n t
        else .returns

end Certify.SpecConnect
