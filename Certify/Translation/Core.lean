import Lean
import SolidCore.Solidity.Checked

/-!
# A checked intermediate value for the source dispatcher

Reflect the proposed executable contract as data, never as syntax parsed
from a pretty-printer. These instances are used for sharing reductions
between selectors. They are not a source of facts: the kernel checks the
entire value, including all function bodies, against the contract obtained
by type-checking and elaborating the independent source unit.
-/

namespace Certify.Translation
set_option maxHeartbeats 2000000
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.Ty
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.StorageLayout
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.StorageField
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.ImmutableField
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.EventField
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.EventDecl
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.ErrorDecl
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.BindingDecl
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.AbiCleanup
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.EnvWord
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.EnvLookup
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.EnvBytesLookup
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.StorageReadMode
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.ExtFnPart
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.UnaryOp
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.BinaryOp
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.ValueCleanup
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.CastKind
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.EncodeKind
deriving instance Lean.ToExpr for SolidCore.Solidity.Shared.Call.ExternalCallKind
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.ExternalHashKind
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.Expr
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.LValue
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.TupleTarget
deriving instance Lean.ToExpr for SolidCore.Solidity.Yul.Op
deriving instance Lean.ToExpr for SolidCore.Solidity.Yul.Expr
deriving instance Lean.ToExpr for SolidCore.Solidity.Yul.Target
deriving instance Lean.ToExpr for SolidCore.Solidity.Yul.Stmt
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.Stmt
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.FunctionDef
deriving instance Lean.ToExpr for SolidCore.Solidity.Source.Contract

end Certify.Translation
