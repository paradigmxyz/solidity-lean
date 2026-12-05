import Certify.Data.Lowering

/-! The constructor probe's `normalsOnly` on the generic fragment's raised leaf (a revert with a
custom error's data): false, as `Verify.Generic.CtorWords`' `normalsOnly` has it, alone or beside
a plain revert, while plain reverts alone are true. -/

open SolidCore.Refinement

#guard Certify.Data.LoweringProbe.normalsOnly [] (.leaf (.raised [.lit 0])) == false
#guard Certify.Data.LoweringProbe.normalsOnly []
  (.ite (.arg 0) (.leaf (.reverted .empty)) (.leaf (.raised []))) == false
#guard Certify.Data.LoweringProbe.normalsOnly []
  (.ite (.arg 0) (.leaf (.reverted .empty)) (.leaf (.reverted (.panic 1)))) == true
