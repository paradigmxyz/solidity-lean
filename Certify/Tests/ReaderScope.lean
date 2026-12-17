import Certify.SpecConnect.SpecExport
import Certify.Translation.SourceFile

/-! Literal source and NatSpec regression checks. These test the reader, not loop proofs. -/

namespace Certify.Tests.ReaderScope
open Certify.Translation SolidCore.Verify.SourceText SolidCore.Spec

private def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat
private def parse (s : String) := SourceFile.resolve (bytes s)

local instance : BEq Term where
  beq a b := (Lean.toExpr a).equal (Lean.toExpr b)

-- Kernel checks of the return alias and comment delimiters inside quotes.
theorem resultAlias :
    Words.condition ⟨[], []⟩ (some [114]) Words.kwResult = some (.ret 0) := by rfl

theorem reasonBytes :
    Words.tokens [34, 47, 47, 64, 34] = some [.sym [34, 47, 47, 64]] := by rfl

/-- info: 'Certify.Tests.ReaderScope.resultAlias' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms resultAlias

/-- info: 'Certify.Tests.ReaderScope.reasonBytes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms reasonBytes

-- Test the full file through the public resolver. The loop hints must not
-- become external invariants, preconditions or additional postconditions.
private def sample := parse (include_str "../../scripts/verify/Counter.sol")

#guard sample.any fun c => Id.run do
  let s := c.policy.spec
  let some ctor := s.ctor | return false
  let [inc, bump, mx] := s.specs | return false
  return c.interface.length == 5 &&
    s.invariants == [.bin .le (slotWord 0) (slotWord 1)] &&
    ctor.ensures == [.bin .and (.bin .eq (slotWord 1) (.arg 0)) (.bin .eq (slotWord 0) (.lit 0))] &&
    inc.requires == [.bin .lt (slotWord 0) (slotWord 1)] &&
    bump.requires.isEmpty && bump.succeedsIf.isEmpty &&
    bump.ensures == [.bin .eq (slotWord 0) (.bin .add (.old (slotWord 0)) (.arg 0))] &&
    mx.ensures == [.bin .eq (.ret 0) (.ite (.bin .ge (.arg 0) (.arg 1)) (.arg 0) (.arg 1)),
      .bin .and (.bin .ge (.ret 0) (.arg 0)) (.bin .ge (.ret 0) (.arg 1))]

private def method (stmt : String) (tag := "ensures result == n") (out := "uint256") :=
  parse ("contract Box { uint256 private k;\n/// @custom:" ++ tag ++
    "\nfunction f(uint256 n) external returns (" ++ out ++ ") { " ++ stmt ++ " } }")

private def reason (stmt : String) : Option String := do
  let [.contract c] := (← method stmt).unit.items | none
  let [_, .function f] := c.items | none
  let some (.block [.expr (.call (.ident "require")
      [.positional (.binary .gt (.ident "n") (.literal (.number "0"))),
       .positional (.literal (.string s))]), .returnValues (some (.ident "n"))]) := f.body | none
  return s

#guard reason "require(n > 0, \"x // @custom:assume false\"); return n;" ==
  some "x // @custom:assume false"
#guard reason "require(n > 0, 'other'); return n;" == some "other"
#guard reason "require(n > 0, \"\"); return n;" == some ""
#guard (method "require(n > 0, \"bad\\n\"); return n;").isNone
#guard (method "require(n > 0, \"open); return n;").isNone
#guard (method "require(n > 0, 'bad', 0); return n;").isNone
#guard (method "return n;" "ensures result == n && r == n" "uint256 r").any fun c =>
  c.policy.spec.specs.any fun f =>
    f.ensures == [.bin .and (.bin .eq (.ret 0) (.arg 0)) (.bin .eq (.ret 0) (.arg 0))]
#guard (method "return n;" "ensures old(result) == n").isNone
#guard (method "return n;" "ensures old(k) == n" "uint k").isNone
#guard Words.condition ⟨[Words.kwResult], []⟩ (some (bytes "r")) Words.kwResult == some (.arg 0)
#guard (method "return n;" "requires result == n\n/// @custom:ensures result == n").isNone
#guard (method "return n;" "requires old(k) == n\n/// @custom:ensures result == n").isNone
#guard (method "return n;" "ensures result == n\n/// && n > 1").isNone
#guard (method "return n;" "ensures result == n // || false").isNone

-- The older G0 grammar can parse a prefix of these annotations. Its
-- precedence must not bypass the same full-line check in the resolver.
private def setter (suffix : String) :=
  bytes ("contract S { uint256 public x;\n/// @custom:ensures x == a" ++ suffix ++
    "\nfunction set(uint256 a) external { x = a; } }")

#guard (SourceFile.parse (setter "")).isSome
#guard ["\n/// && x == 0", " // && x == 0"].all fun suffix =>
  let b := setter suffix
  (SourceFile.parse b).isNone && (SourceFile.resolve b).isNone

private def loop (hints : String) (body := "for (uint i = 0; i < n; i++) { k++; }") :=
  method ("\n/// @custom:" ++ hints ++ "\n" ++ body ++ " return n;")

#guard (loop "invariant i <= n\n/// @custom:invariant k == old(k) + i\n/// @custom:decreases n - i").any
  fun c => Id.run do
    let [.contract d] := c.unit.items | return false
    let [_, .function f] := d.items | return false
    let some (.block [.forLoop _ _ (some (.unary .postIncrement (.ident "i")))
      (.block [.expr (.unary .postIncrement (.ident "k"))]), _]) := f.body | return false
    return true
#guard (method "uint j;\n/// @custom:invariant j <= n\nwhile (j < n) { ++j; } return n;").isSome
#guard (loop "assume false").isNone
#guard (loop "ensures k == n").isNone
#guard (loop "invariant missing <= n").isNone
#guard (loop "invariant old(i) == n").isNone
#guard (loop "invariant old(k) == n" "for (uint k; k < n; k++) {}").isNone
#guard (loop "invariant i <=").isNone
#guard (loop "decreases n - i\n/// @custom:decreases n").isNone
#guard (loop "invariant k <= n" "k++;").isNone
#guard (loop "invariant i <= n" "while (k < n) { k++; }").isNone

-- A contract invariant applies even to untagged public functions.
#guard (parse "/// @custom:invariant k < 5\ncontract C { uint private k;
  function g() public { k++; } function h() internal { k--; } }").any fun c =>
  c.policy.spec.specs.map (·.name) == ["C.g"]

private def namedStorage (name : String) (op := "") :=
  parse ("contract S { uint256 public " ++ name ++ ";\n/// @custom:ensures " ++ name ++
    " == a\nfunction set(uint256 a) external { " ++ name ++ " = a" ++ op ++ "; } }")

#guard (namedStorage "replacement").isSome
#guard (namedStorage "replacement" " + 0").isSome
#guard ["__time", "__call_success", "__returndatasize", "__returndataword", "result",
    "this"].all fun k => (namedStorage k).isNone && (namedStorage k " + 0").isNone

end Certify.Tests.ReaderScope
