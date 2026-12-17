import Certify.Translation.Entry

/-! The check-creation CLI has no implicit choice of constructor values.
Canonical decimal words here have the same range as the export schema. -/

namespace Certify.Tests.Installation
open Certify.Translation

#guard (parseWords "-").toOption == some []
#guard (parseWords "0,42,169").toOption == some [0, 42, 169]
#guard (parseWords (toString (2 ^ 256 - 1 : Nat))).toOption == some [2 ^ 256 - 1]
#guard (parseWords (toString (2 ^ 256 : Nat))).isOk == false
#guard ["", "00", "01", "1,", ",1", "1,,2", " 3", "3 ", "0x12", "-1", "+1", "[]", "1.2"].all
    fun text => !(parseWords text).isOk

-- No deployment at all and an explicitly empty argument list must lead to
-- different literal statements, even for an empty list of constructor args.
private def x : CreationInput := ⟨⟨#[0x00]⟩, []⟩
#guard !(creationOptionExpr (some x)).equal (creationOptionExpr none)
#guard !(creationExpr x).equal (creationExpr { x with init := ⟨#[0x01]⟩ })
#guard !(creationExpr x).equal (creationExpr { x with words := [0] })

end Certify.Tests.Installation
