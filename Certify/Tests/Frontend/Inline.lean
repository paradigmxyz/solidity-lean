import Certify.Frontend.Command

/-! Field, syntax and occurrence checks on pinned solc output. Each mutation
must actually hit its target and fail at the stated boundary. The tests of
reflection compare the entire accepted tree, not merely this return code. -/

namespace Certify.Tests.Frontend.Inline

open Certify.Frontend

private def check (src contract before after cls : String) : IO Unit := do
  let changed := src.replace before after
  if src == changed then throw (IO.userError s!"mutation missed {before}")
  match translateText changed contract "Test.Inline" with
  | .error r =>
    unless r.kind == cls do throw (IO.userError s!"{before} gave {r.toJson.compress}")
  | .ok _ => throw (IO.userError s!"accepted {before} → {after}")

#guard_msgs in
#eval show IO Unit from do
  let asm ← IO.FS.readFile "Certify/Tests/Frontend/fixtures/asm.ast.json"
  let block ← IO.FS.readFile "Certify/Tests/Frontend/fixtures/yul_fragment.ast.json"
  check asm "A" "\"name\":\"r\",\"nativeSrc\"" "\"name\":\"q\",\"nativeSrc\"" "translate"
  check asm "A" "t_uint256" "t_uint8" "translate"
  check asm "A" "\"declaration\":4" "\"declaration\":14" "translate"
  check asm "A" "\"valueSize\":1" "\"valueSize\":2" "translate"
  check asm "A" "\"isOffset\":false" "\"isOffset\":true" "translate"
  check asm "A" "\"value\":\"1\"" ("\"value\":\"" ++ toString (2^256 : Nat) ++ "\"") "translate"
  check asm "A" "\"evmVersion\"" "\"flags\":[\"unknown\"],\"evmVersion\"" "translate"
  check asm "A" "\"externalReferences\":[{" "\"externalReferences\":[{\"future\":[]," "unclassified-field"
  check block "YulFragment" "\"suffix\": \"slot\"" "\"suffix\": \"offset\"" "translate"
  check block "YulFragment" "\"isSlot\": true" "\"isSlot\": false" "translate"
  check block "YulFragment" "\"name\": \"mul\"" "\"name\": \"delegatecall\"" "translate"
  check block "YulFragment" "\"name\": \"mul\"" "\"name\": \"sstore\"" "translate"
  check block "YulFragment" "\"name\": \"mul\"" "\"name\": \"caller\"" "translate"
  check block "YulFragment" "\"value\": \"default\"" "\"value\": \"other\"" "translate"
  check block "YulFragment" "\"nodeType\": \"YulCase\"" "\"nodeType\": \"YulCase\", \"future\": {}" "unclassified-field"
  check block "YulFragment" "\"nodeType\": \"YulForLoop\"" "\"nodeType\": \"YulForLoop\", \"future\": []" "unclassified-field"
  check block "YulFragment" "\"nodeType\": \"YulTypedName\"" "\"nodeType\": \"YulTypedName\", \"future\": 1" "unclassified-scalar-field"

end Certify.Tests.Frontend.Inline
