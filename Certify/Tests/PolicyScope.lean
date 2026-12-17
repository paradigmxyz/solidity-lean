import Certify.Translation.PolicyScope

/-! Malformed wire claims must not become meaningful zero-valued terms. -/

namespace Certify.Tests.PolicyScope
open SolidCore.Spec Certify.Translation.Policy

private def f : FnSpec :=
  ⟨"Box.pick", 7, [.uint 256], [.uint 256], false, [], [.bin .eq (.ret 0) (.arg 0)], [], []⟩
private def bundle (m : FnSpec) : Bundle := ⟨⟨"Box", [], [], [], [m], none⟩, 0⟩
private def check (t : Term) := scopeOK (bundle { f with ensures := [t] })

#guard scopeOK (bundle f)
#guard check (.old (.arg 0))
#guard !check (.bin .eq (.ret 0) (.arg 1))
#guard !check (.ret 1)
#guard !check (.var "notBound")
#guard !check (.ghost "g" [])
#guard !check (.ite (.lit 1) (.arg 0) (.arg 2))
#guard !check (.len (.entry (.slot 0) (.arg 2)))
#guard !check (.old (.ret 0))
#guard !check (.old (.old (.arg 0)))
#guard check (.all "x" (.uint 256) (.bin .eq (.var "x") (.var "x")))
#guard !scopeOK (bundle { f with requires := [.ret 0] })
#guard !scopeOK (bundle { f with succeedsIf := [.old (.arg 0)] })
#guard !scopeOK (bundle { f with succeedsIf := [.ret 0] })
#guard !scopeOK { bundle f with spec := { (bundle f).spec with invariants := [.arg 0] } }
#guard !scopeOK { bundle f with spec := { (bundle f).spec with
    ctor := some ⟨[.uint 256], [], [.arg 1]⟩ } }

private def u : Certify.Data.Doc.Param := ⟨"value", "uint256", some #[.uint 256]⟩
private def a : Certify.Data.Doc.Param := ⟨"recipient", "address", some #[.uint 160]⟩
private def m : Wire.Method := ⟨"pick", "pick(uint256)", 7, #[u], #[u], "view", "function"⟩
private def abi : Wire.Interface := ⟨"Box", #[m], none⟩

#guard Wire.compatible .address a
#guard !Wire.compatible (.uint 160) a
#guard (Wire.validate abi (bundle f)).isOk
#guard !Wire.agrees abi { f with selector := 0 }
#guard !Wire.agrees abi { f with name := "Box.other" }
#guard !Wire.agrees abi { f with rets := [] }
#guard !Wire.agrees abi { f with params := [.bool] }
#guard !Wire.agrees { abi with functions := #[m,m] } f
#guard !Wire.agrees { abi with functions := #[{ m with signature := "pick(int256)" }] } f
#guard !Wire.agrees { abi with functions := #[{ m with outputs := #[a] }] } f
#guard !Wire.agrees { abi with functions := #[{ m with mutability := "payable" }] } f

#guard check (.load (.slot 5) (.lit 0) 32 (.uint 256))
#guard !check (.load (.slot 5) (.lit 0) 0 (.uint 256))
#guard !check (.load (.slot 5) (.lit 1) 32 (.uint 256))
#guard !check (.load (.slot 5) (.lit 0) 2 .address)
#guard !check (.load (.slot (2^256)) (.lit 0) 32 (.uint 256))
#guard !check (.load (.packedElem (.slot 0) (.arg 0) 0) (.lit 0) 1 .bool)
#guard !check (.len (.elem (.slot 0) (.arg 0) 0))
#guard check (.load (.packedElem (.slot 0) (.arg 0) 4)
    (.bin .mul (.bin .mod (.arg 0) (.lit 4)) (.lit 8)) 8 (.uint 64))

private def inv : Bundle :=
  { bundle f with spec := { (bundle f).spec with invariants := [.lit 1] } }
private def extra (kind : String) : Wire.Interface :=
  { abi with functions := #[m, {m with name := "another", selector := 42, kind}] }
#guard (Wire.validate (extra "getter") inv).isOk
#guard !(Wire.validate (extra "function") inv).isOk
#guard (Wire.validate (extra "function") (bundle f)).isOk

end Certify.Tests.PolicyScope
