import Verify.Gas.Loop.Test.Bump
import Verify.Gas.Loop.Test.BumpGen

/-! The axioms of every theorem of Verify.Gas.Loop and its tests: none beyond propext,
Classical.choice and Quot.sound. -/

/-- info: 'Verify.Gas.Loop.gasBoundL_iters' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.gasBoundL_iters

/-- info: 'Verify.Gas.Loop.callGas_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.callGas_succ

/-- info: 'Verify.Gas.Loop.callGas_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.callGas_mono

/-- info: 'Verify.Gas.Loop.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.fits_iff

/-- info: 'Verify.Gas.Loop.total_per_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.total_per_call

/-- info: 'Verify.Gas.Loop.resources_per_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.resources_per_call

/-- info: 'Verify.Gas.Loop.certified_per_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.certified_per_call

/-- info: 'Verify.Gas.Loop.equiv_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.equiv_past

/-- info: 'Verify.Gas.Loop.not_resources_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.not_resources_past

/-- info: 'Verify.Gas.Loop.not_certified_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.not_certified_past

/-- info: 'Verify.Gas.Loop.Test.Bump.iters_bumpCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.iters_bumpCall

/-- info: 'Verify.Gas.Loop.Test.Bump.own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.own

/-- info: 'Verify.Gas.Loop.Test.Bump.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.le

/-- info: 'Verify.Gas.Loop.Test.Bump.tier_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.tier_le

/-- info: 'Verify.Gas.Loop.Test.Bump.fits_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.fits_max

/-- info: 'Verify.Gas.Loop.Test.Bump.not_fits_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.not_fits_succ

/-- info: 'Verify.Gas.Loop.Test.Bump.bump_per_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.bump_per_call

/-- info: 'Verify.Gas.Loop.Test.Bump.per_iter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.per_iter

/-- info: 'Verify.Gas.Loop.Test.Bump.exit_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.exit_eq

/-- info: 'Verify.Gas.Loop.Test.Bump.resources_evmir_per_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.resources_evmir_per_call

/-- info: 'Verify.Gas.Loop.Test.Bump.bump_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.bump_past

/-- info: 'Verify.Gas.Loop.Test.Bump.past_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.past_max

/-- info: 'Verify.Gas.Loop.Test.Bump.bump_not_certified_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.bump_not_certified_past

/-- info: 'Verify.Gas.Loop.Test.BumpGen.per_iter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpGen.per_iter

/-- info: 'Verify.Gas.Loop.Test.BumpGen.exit_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpGen.exit_eq

/-- info: 'Verify.Gas.Loop.Test.BumpGen.iters_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpGen.iters_eq

/-- info: 'Verify.Gas.Loop.Test.BumpGen.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpGen.covers

/-- info: 'Verify.Gas.Loop.Test.BumpGen.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpGen.resources
