import Certify.Data.Lowering
import Certify.Tests.CtorProbeFixture

/-! # The Lowering probe's constructor parameters

`LoweringProbe.ctorArgs` on the fixture's constructors: off the loop route, `uint256`, `bool`,
`int256` and `bytes32` parameters are probed (their widths `2 ^ 256 - 1`, `1`, `2 ^ 256 - 1`,
`2 ^ 256 - 1`); a `string` parameter is refused; on the loop route only words are, so a `bool` is
refused there. A storage-reference parameter and a typed parameter sharing a name with another
binding cannot be written as a constructor in Solidity (constructors take memory parameters, have
no returns, and solc rejects duplicate names), so `ctorParams`'s refusals are controlled
on hand-built parameter lists below. -/

namespace Certify.Tests.CtorProbe

open Certify.Data.LoweringProbe SolidCore.Solidity SolidCore.Solidity.Source

def unit := Fixture.importedSourceUnit

/-- The probe's bounds, or its refusal. -/
def probe (c : String) (loops : Bool) : Except String (List Nat) :=
  match ctorArgs unit c 4096 loops with
  | .args wds _ _ _ => .ok wds
  | .refused why => .error why
  | _ => .error "not a constructor-argument result"

#guard probe "TypedArgs" false == .ok [2 ^ 256 - 1, 1, 2 ^ 256 - 1, 2 ^ 256 - 1]

#guard probe "ShadowArg" false == .ok [2 ^ 256 - 1, 2 ^ 256 - 1]

-- A string parameter has no width (`widthsOfT`), so the probe refuses it before its type check.
#guard probe "StringArg" false == .error "the constructor parameters' widths are undefined"

-- The loop route's widths (`widthsOf`) are words only: a bool has none there.
#guard probe "TypedArgs" true == .error "the constructor parameters' widths are undefined"

/-- A parameter of type `ty`. -/
def param (n : String) (ty : Source.Ty) (ref : Bool := false) : BindingDecl :=
  { name := n, ty, isStorageRef := ref }

#guard ctorParams [param "a" .uint256, param "b" .address, param "c" .bool, param "d" .int256,
  param "e" (.fixedBytes 32)]

#guard !ctorParams [param "a" .uint256 (ref := true)]

#guard !ctorParams [param "a" (.fixedBytes 20)]

#guard !ctorParams [param "a" .bytesCalldata]

end Certify.Tests.CtorProbe



