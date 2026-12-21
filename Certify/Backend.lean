import Certify.Backend.Output
import Certify.Backend.Retarget
import Certify.Backend.PathTactic
import Certify.Backend.Match
import Certify.Backend.Inhabit
import Certify.Backend.Statement
import Certify.Backend.Companion
import Certify.Backend.Certificate

/-!
# Composing a run with the backend's proof

The parts that compose the certification driver's statement with the backend proof of the same
compile, in the environment of a module that imports both:

* `#certify backend_match "<request>"` (`Certify.Backend.Match`): the backend's MIR path proofs
  retargeted at the run's `stage0`, and `stage_match`;
* `#certify backend_statement` (`Certify.Backend.Statement`): the propositions the next two parts
  prove, apart from their proofs, so that their non-vacuity companions' instances are computed in a
  module that does not see the proofs;
* `#certify backend_certificate` and `#certify backend_receipt` (`Certify.Backend.Certificate`):
  the composition at the first lowered MIR (`spec_to_bytecode` or `source_to_bytecode`) and the
  receipt's statement `Receipt` with its proof `receipt`, each with its own companion
  (`Certify.Backend.Companion`).
-/
