import VerifiedCompiler.Compiler

/-!
The reference compiler is an opt-in library. Its statement is about
source files admitted by one of the specified profiles and arbitrary
untrusted candidate bytes. It does not quantify over all of Solidity.
-/

/-- info: 'VerifiedCompiler.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedCompiler.correct

/-- info: 'VerifiedCompiler.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedCompiler.certify
