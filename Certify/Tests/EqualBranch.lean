import SolidCore.Refinement.Universal.Agree

/-! A value, its sign extension and every occurrence in an observation
can be exchanged on the clean branch, not on a dirty or unrelated one. -/

namespace Certify.Tests.EqualBranch
open SolidCore.Refinement.Generic SolidCore.Refinement.Universal

private def a : WExpr := .arg 0
private def clean := sextW 32 a
private def same : WExpr := .bin .eq a clean
private def different : WExpr := .bin .xor a clean

private def observed (x : WExpr) : Tree :=
  .halt true [.byteOf x 0] [(.hash x (.init 0), .bin .add x (.lit 2))]
    [⟨[.sinit x], [.byteOf (.sel x a (.lit 3)) 7]⟩]

private def rejected : Tree := .halt false [] [] []

#guard GuardedEq.agree [(same, true)] (observed a) (observed clean)
#guard GuardedEq.agree [(different, false)] (observed a) (observed clean)
#guard GuardedEq.agree [(.bin .sub a clean, false)] (observed a) (observed clean)
#guard !GuardedEq.agree [(same, false)] (observed a) (observed clean)
#guard !GuardedEq.agree [(different, true)] (observed a) (observed clean)
#guard !GuardedEq.agree [(.bin .lt a clean, false)] (observed a) (observed clean)
#guard !GuardedEq.agree [(same, true)] (observed a) (observed (.arg 1))

private def returned (x : WExpr) := Tree.halt true [.byteOf x 0] [] []

#guard agreeComm (.ite same (returned a) rejected) (.ite different rejected (returned clean))
#guard !agreeComm (.ite same rejected (returned a)) (.ite same rejected (returned clean))
#guard !agreeComm (.ite same (returned a) rejected) (.ite same (returned clean) (returned a))

example : GuardedEq.word [(same, true)] clean = a := by decide +kernel
example : GuardedEq.word [(same, false)] clean = clean := by decide +kernel

end Certify.Tests.EqualBranch
