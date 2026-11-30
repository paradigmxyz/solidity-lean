import Certify.SpecConnect.Probe
import Verify.Generic.CtorWords
import Verify.Spec.TreeArgs
import Verify.Spec.TreeLoopArgs
import Verify.LoopSource.Equiv.DeployedParts
import Verify.ShapeSpecExportTac

/-!
# The constructor's probe (`--loops --ctor-args`)

For a constructor with word parameters, the loop route's spec for every argument list states the
constructor's erasure of the core module's contract (`Generic.ctorShapeOf`, by `kernel_rfl`). The
probe computes that erasure (`eraseStmt` over the argument words, with `msg.sender` the contract
itself) and the writes of its one normal leaf, as loop_final.py's constructor probe printed them;
`certify_spec` states them as terms (`ToExpr`). Untrusted: `shape_eq` checks them in the kernel.

A module imports this file for `--loops --ctor-args`.
-/

namespace Certify.SpecConnect

open SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Solidity

deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Tag
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Fail
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.SymState
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Leaf
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Br

/-- The constructor's erasure: its parameters' bounds, the tree and its normal leaf's writes. -/
structure CtorProbe where
  widths : List Nat
  tree : Br
  writes : Writes

/-- The constructor's probe of the checked contract `contract?` at `fuel`, or why it has none
(loop_final.py's `ctor_probe_lean` and `parse_ctor_probe`): uint256 word parameters, no returns,
and an erasure that is one normal leaf. -/
def ctorProbe (contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract) (fuel : Nat) :
    Except String CtorProbe :=
  match contract? with
  | .error _ => .error "the constructor probe: typecheck error"
  | .ok c =>
    match TypeCheck.CheckedProgram.constructorFunctionFor? c.program c.decl with
    | none => .error "the constructor probe: no constructor function"
    | some fn =>
      match widthsOf fn.params fn.paramAbiCleanups with
      | none => .error "the constructor probe: the parameters' widths are undefined"
      | some wds =>
        if !wordParams fn.params || !fn.returns.isEmpty then
          .error "the constructor probe: not word parameters with no returns"
        else if wds != List.replicate wds.length (2 ^ 256 - 1) then
          .error s!"the constructor's parameters are not {wds.length} uint256 word(s) (bounds {wds})"
        else
          match eraseStmt { envOf c.core with facts := argFacts wds 0 } fuel fn.body
              { initState fn with caller := .lit selfAddress } with
          | none => .error "the constructor's body is outside the erasure (eraseStmt)"
          | some (.leaf (.normal S)) => .ok { widths := wds, tree := .leaf (.normal S), writes := S.writes }
          | some (.leaf _) => .error "the constructor probe: no normal leaf"
          | some (.ite ..) =>
            .error "the constructor's erasure branches (it reverts on some argument lists): the deployed statement states constructors that return on every argument list only"

end Certify.SpecConnect
