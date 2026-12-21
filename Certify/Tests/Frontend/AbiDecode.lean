import Certify.Frontend

/-! `abi.decode`'s type argument. Only solc's own `abi.decode` keeps a parenthesized type list as a
tuple of types; a receiver that the source declares and names `abi` (a `uint256` parameter with a
using-for library function `decode`) is not it, whether its argument is `x` or `(x)`: both are
refused alike, since SolidCore would read the call as the builtin. The sources are
`fixtures/sol/` (pinned solc 0.8.35). -/

/-- error: {"class":"translate","message":"identifier 'abi' references declaration 25, not solc's builtin: a declaration named like a builtin is out of scope","stage":"frontend"} -/
#guard_msgs in
certify_source Certify.Tests.Frontend.AbiPlain from "fixtures/abi_plain.ast.json" contract "C"

/-- error: {"class":"translate","message":"identifier 'abi' references declaration 25, not solc's builtin: a declaration named like a builtin is out of scope","stage":"frontend"} -/
#guard_msgs in
certify_source Certify.Tests.Frontend.AbiParens from "fixtures/abi_parens.ast.json" contract "C"

namespace Certify.Tests.Frontend.AbiDecode

open Certify.Frontend

/-- `abi.decode` with its receiver resolved to declaration `ref` at type `ti`. -/
def callee (ref : Int) (ti : String) : Node :=
  .obj { nodeType := .str "MemberAccess" }
    (.memberAccess
      (.obj { nodeType := .str "Identifier", name := .str "abi", types := { typeIdentifier := some ti },
              referencedDeclaration := .num (Lean.JsonNumber.fromInt ref) } .none)
      (.str "decode"))

#guard Translate.isAbiDecodeCall (callee (-1) "t_magic_abi")
#guard !Translate.isAbiDecodeCall (callee 25 "t_uint256")
#guard !Translate.isAbiDecodeCall (callee 25 "t_magic_abi")
#guard !Translate.isAbiDecodeCall (callee (-1) "t_uint256")

end Certify.Tests.Frontend.AbiDecode
