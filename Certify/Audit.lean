import Certify.Audit.Replay
import Certify.Audit.CheckFinal
import Certify.Audit.Axioms

/-! # The audit commands of `lake exe certify`

* `replay` (Certify/Audit/Replay.lean): the kernel replay of a theorem's whole constant closure
  from an empty environment, sharded over Lean tasks, and its accounting into a receipt (also
  `replay-account` of the test executable, tests/certify, never of `certify`: it writes a receipt
  from shard records without running the kernel);
* `check-final` (Certify/Audit/CheckFinal.lean): the checker of a published statement (its type,
  its module's imports, its axioms, the module-wide guard and the fresh-byte gate), and
  `check-final --closure`, the module listing of a closure;
* `axioms` (Certify/Audit/Axioms.lean): the module-wide guard on generated modules, read from
  the compiled environment.

Each prints one JSON object on stdout (Certify/Audit/Json.lean) and exits 0 when what it checks
holds, 1 when it does not, 2 on a usage error. -/
