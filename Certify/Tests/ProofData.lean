import Certify.Translation.ProofData

/-! Pure transport controls. Passing these checks alone says nothing about
the truth of any theorem. The kernel must still check the decoded values. -/

namespace Certify.Tests.ProofData
open Lean Certify.Translation.ProofData

private def sample : ConstantInfo :=
  let n := Name.str (Name.num `A.B 2) "quoted.part.α"
  let src := .lam n (mkConst ``Nat) (.bvar 0) BinderInfo.implicit
  .defnInfo {
    name := n, type := .forallE n (mkConst ``Nat) (mkConst ``Nat) .implicit
    levelParams := [], hints := .regular 5, value := src, safety := .safe }

private def roundTrip : Except String Bool := do
  let table ← encode #[sample]
  let j ← Json.parse (toJson table).compress
  let copy ← decode (← fromJson? j)
  let #[.defnInfo d] := copy | throw "wrong kind"
  let .defnInfo original := sample | throw "not a definition"
  return d.type.equal original.type && d.value.equal original.value &&
    d.name == original.name && d.hints == original.hints

#guard roundTrip.toOption == some true

-- Two occurrences can have different elaborator metadata under the same
-- application. There must be just one node after dropping the metadata.
private def canonical : Except String Bool := do
  let zero := mkNatLit 0
  let succ := mkConst ``Nat.succ
  let left := mkApp succ zero
  let right := mkApp succ (.mdata {} zero)
  let both := mkApp2 (mkConst ``Nat.add) left right
  let t ← encode #[.defnInfo {
    name := `two, type := mkConst ``Nat, hints := .abbrev,
    levelParams := [], value := both, safety := .safe }]
  let copy ← encode (← decode t)
  return (toJson t).compress == (toJson copy).compress

#guard canonical.toOption == some true

-- A forward edge or cycle, even in a currently unused node, is malformed.
#guard !(decode { terms := #[.app 0 0] }).isOk
#guard !(decode { names := #[.str 1 "x"] }).isOk
#guard !(decode { levels := #[.succ 1] }).isOk
#guard !(decode { levels := #[.param 1] }).isOk
#guard !(decode { terms := #[.sort 0, .pi 0 0 0 4] }).isOk
#guard !(decode { terms := #[.nat "01"] }).isOk

private def raw (ty : Certify.Translation.ProofData.Term) : Tape :=
  { names := #[.str 0 "answer"], terms := #[ty]
    decls := #[⟨1, [], 0, 0, .proof⟩] }

#guard !(decode (raw (.bvar 0))).isOk
#guard !(decode (raw (.const 4 []))).isOk
#guard !(decode { raw (.sort 0) with decls := #[⟨1, [], 0, 0, .regular (2 ^ 32)⟩] }).isOk
#guard !(do decode (← encode #[sample, sample]) : Except String (Array ConstantInfo)).isOk
#guard !(encode #[.axiomInfo {
  name := `fake, levelParams := [], type := mkSort .zero, isUnsafe := false }]).isOk
#guard !(encode #[.defnInfo {
  name := `fake, levelParams := [], type := mkSort .zero, value := mkSort .zero,
  hints := .abbrev, safety := .partial }]).isOk

end Certify.Tests.ProofData
