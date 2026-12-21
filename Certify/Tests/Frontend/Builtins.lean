import Certify.Frontend

/-! Identifiers spelled as solc's builtins. solc's AST (pinned solc 0.8.35) of a contract that
declares its own `assert` or `require` resolves the call to that function, and SolidCore would
read the call by its spelling as the builtin assertion: the front end refuses it. A contract that
calls the builtins themselves (negative declaration ids) is translated and type checks. The
sources are `fixtures/sol/`. -/

/-- error: {"class":"translate","message":"identifier 'assert' references declaration 7, not solc's builtin: a declaration named like a builtin is out of scope","stage":"frontend"} -/
#guard_msgs in
certify_source Certify.Tests.Frontend.ShadowAssert from "fixtures/shadow_assert.ast.json" contract "C"

/-- error: {"class":"translate","message":"identifier 'require' references declaration 7, not solc's builtin: a declaration named like a builtin is out of scope","stage":"frontend"} -/
#guard_msgs in
certify_source Certify.Tests.Frontend.ShadowRequire from "fixtures/shadow_require.ast.json" contract "C"

certify_source Certify.Tests.Frontend.BuiltinCalls from "fixtures/builtin_calls.ast.json" contract "C"

#guard Certify.Tests.Frontend.BuiltinCalls.importedContractAccepted
