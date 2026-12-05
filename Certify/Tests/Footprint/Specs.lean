import Verify.Spec.Contract

/-! # The Lean-built specs of the footprint controls

Specs of `Tok` (Certify/Tests/Footprint/Tok.lean): `flatB` (`transfer`, a mapping at slot 0),
`nestedB` (`approve`, a mapping of mappings at slot 1), `pingB` (`ping`, no mapping), and the
mutant `mutB`. -/

namespace Certify.Tests.Footprint

open SolidCore.Spec

/-- `transfer`'s spec: it returns true, empties the caller's balance and sets `to`'s, unless `to` is
the caller. -/
def flatB : Bundle where
  fuel := 0
  spec := { name := "Tok", fns := [], invariants := [], ghosts := [], specs := [
    { name := "Tok.transfer", selector := 0xa9059cbb, params := [.address, (.uint 256)], rets := [.bool],
      payable := false, requires := [],
      ensures := [(.bin .eq (.ret 0) (.lit 1)),
        (.bin .eq (.load (.entry (.slot 0) (.env .sender)) (.lit 0) 32 (.uint 256)) (.lit 0)),
        (.bin .or (.bin .eq (.arg 0) (.env .sender))
          (.bin .eq (.load (.entry (.slot 0) (.arg 0)) (.lit 0) 32 (.uint 256)) (.arg 1)))],
      succeedsIf := [] }] }

/-- `approve`'s spec: with no value it succeeds, returns true and sets the caller's allowance. -/
def nestedB : Bundle where
  fuel := 0
  spec := { name := "Tok", fns := [], invariants := [], ghosts := [], specs := [
    { name := "Tok.approve", selector := 0x095ea7b3, params := [.address, (.uint 256)], rets := [.bool],
      payable := false, requires := [],
      ensures := [(.bin .eq (.ret 0) (.lit 1)),
        (.bin .eq (.load (.entry (.entry (.slot 1) (.env .sender)) (.arg 0)) (.lit 0) 32 (.uint 256)) (.arg 1))],
      succeedsIf := [(.bin .eq (.env .value) (.lit 0))] }] }

/-- The spec mutant: `balanceOf[to] == value + 1`. -/
def mutB : Bundle where
  fuel := 0
  spec := { name := "Tok", fns := [], invariants := [], ghosts := [], specs := [
    { name := "Tok.transfer", selector := 0xa9059cbb, params := [.address, (.uint 256)], rets := [.bool],
      payable := false, requires := [],
      ensures := [(.bin .or (.bin .eq (.arg 0) (.env .sender))
          (.bin .eq (.load (.entry (.slot 0) (.arg 0)) (.lit 0) 32 (.uint 256)) (.bin .add (.arg 1) (.lit 1))))],
      succeedsIf := [] }] }

/-- `ping`'s spec: it returns true. It reads no mapping. -/
def pingB : Bundle where
  fuel := 0
  spec := { name := "Tok", fns := [], invariants := [], ghosts := [], specs := [
    { name := "Tok.ping", selector := 0x5c36b186, params := [], rets := [.bool],
      payable := false, requires := [], ensures := [(.bin .eq (.ret 0) (.lit 1))], succeedsIf := [] }] }

end Certify.Tests.Footprint
