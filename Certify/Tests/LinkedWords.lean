import Certify.Translation.LinkClaim
import Certify.Translation.SourceFile

/-! A zero-valued immutable is still a relocation, not an ordinary PUSH.
A missing binding must never be interpreted as that zero. -/

namespace Certify.Tests.LinkedWords
open Certify.Translation SolidCore.Refinement.Universal SolidCore.Solidity.Source

private def p : Path :=
  ⟨⟨[], 0⟩, [], ⟨[[.effect (.immutable 9 32 .word) 0, .stop]]⟩⟩

private def w : Certificate :=
  ⟨1, 1, none, p, { cert := {offsets := [], needs := [], top := 0}, maxs := [], known := none }⟩

private def plan : Link.Plan := ⟨127 :: List.replicate 32 0, [(9, "cap")], [(9, 1, 32)]⟩
private def field : ImmutableField := ⟨"cap", .uint256⟩
private def deployed := State.empty.storeImmutable "cap" (.word 0)
private def output (n : UInt8) := ByteArray.mk ((127 :: List.replicate 31 0) ++ [n]).toArray

/-- Prove the read through the unmodified source map, not just the
computable witness. Preserve a written zero and last-write-wins. -/
private def writes : Link.Writes := [("cap", 0), ("other", 7), ("cap", 8)]

example : ImmutableMap.lookup? (Link.written writes) "cap" = some (.word 0) := by
  rw [← Link.lookup_eq]
  rfl

example : ImmutableMap.lookup? (Link.written writes) "other" = some (.word 7) := by
  rw [← Link.lookup_eq]
  rfl

example : ImmutableMap.lookup? (Link.written writes) "absent" = none := by
  rw [← Link.lookup_eq]
  rfl

#guard plan.words p [field] deployed == some [(9, 0)]
#guard (plan.words p [field] State.empty).isNone
#guard ({plan with bindings := [(8, "cap")]}.words p [field] deployed).isNone
#guard ({plan with bindings := [(9, "other")]}.words p [field] deployed).isNone
#guard ({plan with bindings := [(9, "cap"), (9, "cap")]}.words p [field] deployed).isNone
#guard plan.check w [(9, 0)] (output 0)
#guard plan.check w [(9, 19)] (output 19)
#guard !(plan.check w [(9, 19)] (output 0))
#guard !({plan with holes := []}.check w [(9, 0)] (output 0))
#guard !({plan with holes := [(9, 2, 32)]}.check w [(9, 0)] (output 0))
#guard !({plan with holes := [(9, 1, 31)]}.check w [(9, 0)] (output 0))
#guard !({plan with holes := [(8, 1, 32)]}.check w [(9, 0)] (output 0))

private def source (mods : String) :=
  let code := "contract Sample { uint256 " ++ mods ++ " cap; uint256 public stored; " ++
    "constructor(uint256 raw) { cap = raw; stored = raw + 2; } }"
  SourceFile.resolve (code.toUTF8.data.toList.map UInt8.toNat)

#guard (source "public immutable").map (·.interface.length) == some 2
#guard (source "immutable private").map (·.interface.length) == some 1
#guard (source "external immutable").isNone
#guard (source "public constant").isNone

end Certify.Tests.LinkedWords
