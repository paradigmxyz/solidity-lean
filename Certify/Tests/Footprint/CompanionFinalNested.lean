import Certify.Tests.Footprint.CompanionFinal

/-! # The final proof under the premise, for `TokNested`

As CompanionFinal.lean, for the mapping of mappings: the statement part's proof of
`Certified.TokNested.Final.Statement`, elaborated from `hpub` and `hnv`. A module of its own: it
evaluates keccak256 on the witness call's footprint in the kernel (`footprint_sep`, one image per
lemma). -/

namespace Certify.Tests.Footprint

set_option maxHeartbeats 4000000 in
run_cmd do
  let (pub, nv) ← shapeTypes `Certified.TokNested.Final `Certified.TokNested.gen.Tok.Spec.Tok
    (← `(SolidCore.Spec.CallFootprintSep 8192 [(157198259, [0], [], [1])]))
  finalUnder nestedCfg `Certified.TokNested.Final pub nv

end Certify.Tests.Footprint
