# Lifecycle

Construction with arguments, for the certification driver's lifecycle tier
(solar's tools/certify/generic.py --tier lifecycle).

- Route.lean: the argument-aware route. initArgs appends the ABI-encoded static
  argument words to the init code. DeployedAtWith and deployedAtWith are the
  constructor's result when called with those arguments (Wide.DeployedAt is the
  no-argument case, by deployedAt_iff_nil). Statement is the lifecycle
  statement: EthLib's run of the creation code returns the runtime bytes and
  storage (Deploys), and SolidCore's constructor leaves the same storage.
- KernelIndex.lean: mkIdx_eq, Std's HashMap bucket index equals mkIdxNat,
  the same index computed on Nat below 2^32 buckets. mkIdx reads the opaque
  platform word size, so without this every HashMap entry outside the first
  bucket is stuck in the kernel. Checks use it with kernel_rfl ... using.
- Examples.lean: kernel regressions for the source half: no parameters, a
  uint256 and an address in two slots, two uint256s, and a parameter that sets
  an immutable. Negative cases cover a wrong or missing argument, a missing
  slot, swapped slots and an immutable claimed as storage.

Check with
```
lake env lean Verify/Lifecycle/Route.lean
lake env lean Verify/Lifecycle/Examples.lean
```
after building Verify.Lifecycle.Examples' imports, including
SolidCore.Refinement.Deploy.

- DeployFrame.lean: deploys_of_postS, the bytecode half from a cut point at
  the creation frame. A PostS specification of the one frame a creation runs
  gives Deploys initcode code s, for any init code, runtime code and storage,
  without reducing EthLib's processMessage.
- Deploy/NoArgCtor.lean: the first instance. NoArgCtor's frame is stepped by
  EthLib's program logic, with SSTORE priced at its bound (sstore_then), and
  gives Deploys initcode code [(0, 7)].

- CreationFrame.lean: the generic creation frame. run is an evaluator of
  the creation frame over the opcodes solar's constructors run (PUSH0 to
  PUSH32, DUP, SWAP, POP, the stack's one- and two-operand opcodes,
  CALLVALUE, CODESIZE, CODECOPY, MLOAD, MSTORE, SSTORE, JUMP, JUMPI, JUMPDEST,
  RETURN), built from EthLib's decoder, prices, memory growth and copies.
  run_good proves it sound against EthLib's program logic once, by
  induction on its steps (SSTORE at its bound, sstore_then). observes turns
  that into EthLib's run of the creation through processMessage_postS. The
  results are deploys_of_check (check fuel init code s = true gives
  Deploys init code s) and not_deploys_of_refutes (refutes ... = true gives
  not Deploys). They depend on propext, Classical.choice and Quot.sound
  only.
- Deploy/Ctors.lean: NoArgCtor, ArgCtor, PairCtor and ImmutableCtor deploy,
  with their arguments appended by initArgs. Each is one kernel evaluation
  of check, with no instruction stepped by hand. ImmutableCtor's installed
  code is solar's runtime code with the immutable patched in (patchWord).
  The kernel negatives are a wrong argument (ArgCtor with 41, ImmutableCtor
  with 999), a missing slot (ArgCtor, PairCtor) and an unpatched immutable
  (ImmutableCtor's code as compiled).

- Symbolic.lean: the creation frame for every argument word at once. symRun
  runs the same steps as run with the argument words as variables (E.arg),
  the words computed from them as expressions over the frame's own word
  functions, and the memory as symbolic bytes; a JUMPI on a word that depends
  on the arguments falls through and records that word as a path condition.
  symRun_sound proves once, for any init code, that the symbolic run is the
  concrete run of initArgs init ws for every ws of that length meeting the
  path conditions. deploys_all turns one kernel evaluation of symCheck into
  Deploys for all of them; codeOf_patched reads a runtime code with
  immutables patched from argument words as patchWord. allArgsCheck reads the
  specification (specPre, specCode, specStore) off the run itself, and
  deploys_at recovers one concrete creation as its instance (the driver's
  LifecycleAll module). A JUMPI on a symbolic word to a concrete destination
  is a branch: the run takes the side that falls through (condition: the word
  is 0) when it returns, else the side that jumps (condition: ISZERO of the
  word is 0), so a creation whose zero-owner or dirty-word check reverts on
  either side is covered for the arguments that do not revert. SLOAD reads
  the frame's own writes; LOG0 to LOG4 record symbolic topics and data
  (specLogs), and logs_allArgs gives EthLib's logs of every such creation.
  Outside, besides what run refuses: a symbolic offset, size, jump
  destination or storage key, and a symbolic JUMPI to a symbolic or invalid
  destination whose fall-through side does not return.
- Deploy/CtorsAll.lean: the four constructors for every argument word:
  ArgCtor for any uint256 and any address below 2^160, PairCtor for any
  a, b with a + b < 2^256, ImmutableCtor for any x < 2^256 - 1 (runtime code
  patchWord runtime 45 x), with storage and code written from each
  constructor body. The storage is not derived from SolidCore's evaluation
  of the source; that link stays per argument list (Route.Statement).

- Deploy/OwnableCtor.lean: constructors that read storage, emit a log and
  revert on a zero owner. A hand-assembled Ownable constructor whose
  fall-through side reverts (the run takes the jump), and OpenZeppelin's
  MyContract (solar -Ogas osaka, creation sha256 125cb3f8...ec3e2): Deploys
  and the exact logs (OwnershipTransferred(0, a)) for every clean nonzero
  owner word, with kernel instances, the concrete evaluator agreeing, and
  controls: a zero or dirty owner reverts (not_deploys_of_revCheck), the
  symbolic check refuses it (atArgsCheck false), and a JUMPI whose both
  sides revert is refused.

The concrete evaluator (CreationFrame.lean) also steps SLOAD (the frame's
writes over the empty storage, at its cold price), LOG0 to LOG4 (each log
recorded in Cfg.lg and kept equal to EthLib's substate logs by Inv.logs; observes
and logs_of_run give the run's observable logs, obsLogs) and REVERT: run gives
no result at a REVERT, and runRev runs to it, so revCheck = true gives
not Deploys for any code and storage (not_deploys_of_revCheck).

Outside the evaluator: KECCAK256, calls, CREATE and other opcodes that
solar's constructors don't run today. Each theorem of Deploy/Ctors.lean is about concrete argument words;
Symbolic.lean and Deploy/CtorsAll.lean are about every argument word. The driver's lifecycle
tier certifies a creation when the kernel proves Deploys by deploys_of_check. When the kernel
proves neither that nor its refutation (not_deploys_of_refutes), the tier ends
UNSUPPORTED-lifecycle (exit 4) and certifies nothing.
