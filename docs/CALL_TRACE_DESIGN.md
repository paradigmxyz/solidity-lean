# Call-trace model: external calls, value and fallback

Status: slice 1 (§5) is implemented; CALL_TRACE_SLICE1.md says what is proved and where it departs
from this design (§11). Bases of the design: solidity-lean at `58b02fcf6`, solar at `698bec181`.
§0 and §0.1 list the issues earlier drafts had and how this design resolves them.
Kept throughout: the one-frame scope, the obligation that every semantic
revert meets `Allowed`/`Post`, own logs by position, and `OpenTrace` as a separate tier.

## 0. Issues resolved

| Issue | Resolution |
|---|---|
| `σ env` is shared across separately quantified gas, code and call, and its inputs omit concrete state that affects replies | §3.2, §4.2: the strategy is `σ_r`, built from **the one EthLib run `r`** being certified: on that run's own prefix it replies what the run's children replied; off the prefix it replies by a fixed lawful default. No ambient state is reconstructed; `replay_follows` proves the source follows and consumes exactly `r`'s prefix |
| An out-of-gas CALL step aborts the frame; it is not a no-child return | §3.3: `noChild` is only insufficient balance and depth, which push 0 and resume; a CALL step without its own gas is the frame's terminal abort, with the attempted opcode recorded and kept distinct |
| Existence and classification for every input in the domain | §4.1: `run_total`: for every input in the domain the runner returns; `halt_classified`: every exceptional halt of the frame on the checked bytes is out of gas (abort) or impossible, each other cause excluded by a named theorem of the bytes checker |
| A concrete witness run, not an abstract lawful strategy | §4.4: a concrete well-formed `env`, gas, the certified bytes and a call whose same-run projection is non-aborting, makes the successful `CALL`, and has a reentrant callee that changes the contract's storage between sent and resumed state, checked by the kernel |
| Freeze slice 1's limits; out-of-scope cases as refusal tests | §5: exact limits and one refusal test per excluded case |
| Creation: sent and resumed creator nonce with typed rollback; prove the code/data boundary | §3.1 nonce in the account state, §3.3 typed rules; §6.1 the boundary as a control-flow theorem, not `E ≤ size` |

## 0.1 Further issues resolved

| Issue | Resolution |
|---|---|
| `Lawful` is universal over histories, requests and sent states, but the failed-child default violates R2 where a no-child reply is mandatory (depth 1024 is in `Dom`), and strategies do not see the depth | §3.3 splits the rules. **Reply laws** (`Lawful`: R1, R3, R4, R5, R7-call) constrain what any strategy may answer and all hold of the total default. **Transition laws** (R2, R6) are exact facts of the one run, proved of `Proj.of` with the frame's depth from `Dom`, never asked of strategies. `replies_admissible` proves every actual reply meets the reply laws, so `lawful_run` follows, and `post_run` derives `Allowed`/`Post` of the actual run |
| R5 asks an arbitrary off-run code view to contain the certified bytes | R5 is preservation: if `K self` is the certified bytes then so is `K' self` |
| `Witness c code` is independent of `Valid` | §4.4: the witness is one input with `Dom` **and** `Valid (w0 env call) call`, and both the replay and the all-failing counterfactual run on that same world and call; §3.1 separates `Dom` (inputs the machine statement admits) from `Valid` (the advertised calls) |
| Creation follow-on: the nonce at the actual creator increment, collision included; `exec_below_E` against full-byte decoding | §6.1: R7-create is stated on the creator increment; `exec_below_E` is stated on EthLib's decoding of the whole code |

## 1. Scope and bar

Features, each widened only after the previous one's rules are proved and reviewed:

1. Slice 1, frozen in §5: zero-value `CALL` into opaque callees.
2. `STATICCALL`; more calls per path; syntactic self-calls.
3. Value: `payable`, `msg.value`, `address(this).balance`, value calls, `transfer`, `send`.
4. `fallback` and `receive`; then a delegating fallback (with dynamic `bytes` or Yul).

Bar per feature: SolidCore semantics checked against forge by the differential harness; stage
proofs until the driver gives the `OpenTrace` tier for a real contract using it, exported spec to
fresh bytes, cold replay, axioms `propext`, `Classical.choice`, `Quot.sound` only; refusing
controls; explicit refusal, at the source and at the bytes, of every use not covered.

## 2. What exists at the PR heads

| Layer | Today | File |
|---|---|---|
| SolidCore | Bodies are interaction trees; `Ans : List Exchange → Query → Option Answer` answers from the history; answers carry a `postWorld` that `adoptWorld` adopts; `fallback`/`receive` dispatch; self-calls may be inlined (`selfDispatchCall`) | `SolidCore/Refinement/SourceOracle.lean`, `SolidCore/Solidity/Interpreter.lean` |
| Generic stage | `CTree`: at most one call per path, answer `(ok, data)`, continuation on the pre-call storage, `callvalue = 0` | `Generic/CallTree.lean`, `Generic/CallStage.lean` |
| MIR | `world : List Event` orders logs and calls; the oracle answers calls and `storageAfter` from that history | `tv/SolarTV/Machine.lean` |
| Bytes | `STATICCALL` cut with a table of callee frames; `callValue_back` proved, unused | `Solar/AssembleCallSeg.lean`, `AssembleCallOpen.lean`, `AssembleCallValue.lean` |
| Statement | `OpenFunctional`, existential world, premises `CallEnvOk`, `EcrecoverAgree` | `Verify/ShapeCall.lean` |

## 3. The model

### 3.1 The frame and its domain

One frame: the contract's code at address `self`, entered by an ordinary message call (`CALL`
semantics: code address = `self`, not static, not a delegate or callcode context), from `caller`,
with `callvalue`, at depth `d ≤ 1024`, in a transaction that did not create `self` and with
`self`'s code in the state being exactly the certified bytes (no EIP-7702 delegation). These are
the fields of `CallT` beside the shared `Call`, which stays unchanged, and `Dom env gas call` is
exactly these conditions with `env.WF` and `gas < 2^256`.

`Dom` is what the machine-level statement admits; `Valid w call` is what the certificate
advertises: calldata selecting a certified function with ABI-well-formed word arguments, value 0
(slice 1), any opening state of `w`. Every theorem below that is about bytes assumes both.

The frame's **account state** `A = (storage, transient, balance, nonce)` and its **code view**
`K : Nat → List Nat` are what it can observe of the world. Per attempt `i`: the **sent state**
`(A_i, K_i)` after every write before the attempt, and the **resumed state** `(A'_i, K'_i)` it reads
after.

### 3.2 Source under a strategy

```lean
structure TReq where
  kind   : CallKind            -- call | staticcall | delegatecall | create | create2 (slice 1: call)
  target : Nat
  value  : Nat
  input  : List Nat            -- init code for create kinds
  salt   : Option Nat          -- create2
  gas    : Option Nat          -- a literal or the stipend; none = all

inductive NoChild where | balance | depth            -- push 0 and resume

inductive TOut where
  | child   (ok : Bool) (data : List Nat) (A' : AccountState) (K' : CodeView) (logs : List Log)
            (created : Option Nat)
  | noChild (why : NoChild)

abbrev Hist := List (TReq × (AccountState × CodeView) × TOut)
abbrev Strategy := Hist → TReq → AccountState × CodeView → TOut
structure W0 where A0 : AccountState; K0 : CodeView
```

`Source.runS w σ fuel c call`: `Source.runIn` from `w`, each external query answered by `σ` and
adopted by `adoptWorld`, `selfDispatch? := none`, precompiles opaque. It is prefix-total.
`Source.attempts w σ fuel c call : Hist` is the list of what it sent, from which state, and what
it was told.

`Lawful σ`: every reply of `σ`, at every history and sent state, obeys the **reply laws** of §3.3
(R1, R3, R4, R5, R7 for calls). A `noChild` reply is admissible to a strategy at any state; when
one is mandatory is a transition law of the run, not a reply law.

**The run's strategy** `σ_r` of a projection `P` (§4.1): on a history that is a prefix of
`P.attempts` and a request and sent state equal to the next attempt's, the next attempt's
outcome; on anything else (off the prefix), the fixed default `child false [] A K [] none` (a
failed child, which rolls back). The default meets every reply law. So `σ_r` is total and lawful
(`lawful_run`: the prefix replies meet the reply laws by `replies_admissible`, the default by
construction), and depends on nothing but `P`: no environment, no gas, no ambient state.

### 3.3 Rules (theorems of EthLib, never premises)

**Reply laws** (what `Lawful` asks of every reply, at every history and sent state; the default
meets all of them; `replies_admissible` proves them of every actual reply in `Proj.of`): R1, R3,
R4, R5, R7 for call kinds. **Transition laws** (exact facts of the one run, proved of `Proj.of`
using the frame's depth and state from `Dom`; strategies never see them): R2, R6.

| Rule | Kind | Statement | Status |
|---|---|---|---|
| R1 failed child | reply | `child false data A' K' logs none`: `A' = A` except nonce for create kinds (below), `K' = K`, `logs = []` | to prove |
| R2 no child | transition | in `Proj.of`, an attempt is `noChild` exactly when the value exceeds the balance (`balance`) or the frame's depth is 1024 (`depth`); then no callee runs, 0 is pushed, `A' = A`, `K' = K`, no logs, empty return data | balance: `callValueLow` branch of `callValue_back`; depth to prove |
| R3 static | reply | `staticcall`: `A' = A`, `K' = K`, no logs | storage: `meets_static`; logs: `meets_staticNoLogs`; rest to prove |
| R4 sizes | reply | `data.length < 2^256` | `outputRunnerIn` |
| R5 own code | reply | preservation: if `K self` is the certified bytes then `K' self` is too (any other `K` is unconstrained) | to prove from EIP-6780 and §3.1's domain |
| R6 frame rollback | transition | if the frame reverts or aborts, nothing of any child survives (state, nonce, logs, code) | to prove |
| R7 nonce | reply (calls) | call kinds: `nonce' = nonce` on failure or no child, arbitrary on success (a reentrant creation bumps it); create kinds: see §6.1 | call kinds: to prove; create kinds: the creation work's |

An out-of-gas CALL step (the frame lacks the step's own cost: access, memory growth, value) is
**not** an outcome: it is the frame's terminal abort (§4.1).

### 3.4 Reentrancy and the claim

The callee sees the sent state (every write before the attempt); the frame reads the resumed
state. A reentrant callee is one lawful outcome; nothing EthLib can produce is excluded. The
claim covers this frame's projection only: its status, output, own logs by position, sent and
resumed states, final account state, balance checkpoints and the requests it sends. It is not a
recursive certification of reentrant frames.

### 3.5 Observation

`OpenObs`: status, output, own logs with positions (the attempt index they follow), final
account state, balance checkpoints (entry after the credit, each sent and resumed state, end).
Full interleaving with callee logs stays a fact of the projection.

## 4. The statement

### 4.1 One run, projected, total and classified

```lean
inductive FrameEnd where
  | halted (success : Bool) (output : List Nat) (logs : List (Nat × Log)) (A : AccountState)
  | abort  (pc : Nat) (op : UInt8)          -- out of gas at pc, attempting op (CALL included)

structure Proj where
  attempts : Hist
  ends     : FrameEnd

def Proj.of (env : TargetEnv) (gas : Nat) (code : ByteArray) (call : CallT) : Option Proj
```

`Proj.of` reads one EthLib execution (`processMessage`) of the frame. Two theorems make it total
and classified on the domain, for the checked bytes:

- `run_total`: `Dom env gas call → ∃ P, Proj.of env gas code call = some P` (the runner returns,
  with no runner error, on every input of the domain);
- `halt_classified`: every exceptional halt of the frame on the checked bytes is out of gas, at a
  step of the frame, giving `.abort pc op`; each other cause is impossible there, by a named
  theorem of the bytes checker: stack underflow and overflow (`stack_ok`), invalid jump
  (`jump_ok`), invalid or undefined opcode (`op_ok`), a write in a static context (excluded by
  `Dom`), `RETURNDATACOPY` past the return data (`rdc_ok`, or the site is refused). A cause the
  checker cannot exclude makes the check fail, so the contract is refused.

### 4.2 OpenTrace

```lean
structure OpenTrace (c : CheckedContract) (fuel : Nat) (code : ByteArray)
    (Valid : W0 → CallT → Prop) (Allowed Post : W0 → CallT → OpenObs → Prop) : Prop where
  inhabited : ∃ w call, Valid w call
  equiv : ∀ env gas call, Dom env gas call → Valid (w0 env call) call →
    ∃ P, Proj.of env gas code call = some P ∧
    match P.ends with
    | .abort _ _ => Rollback env call P
    | .halted .. =>
      Source.runS (w0 env call) (σ_r P) fuel c call = some P.observe ∧
      Source.attempts (w0 env call) (σ_r P) fuel c call = P.attempts
  terminates : ∀ w call, Valid w call → ∀ σ, Lawful σ →
    ∃ obs, Source.runS w σ fuel c call = some obs ∧ Allowed w call obs
  meets : ∀ w call, Valid w call → ∀ σ, Lawful σ → ∀ obs,
    Source.runS w σ fuel c call = some obs → Post w call obs
  witness : Witness c fuel code Valid   -- §4.4
```

- **One run.** `equiv` is per input: the projection, the strategy and the source run all come
  from the same `(env, gas, call)`; `σ_r P` depends on `P` only.
- **Replay follows and consumes the run.** `Source.attempts … = P.attempts`: each request, each
  sent state and the number of attempts are the run's; since `σ_r P` answers the run's own
  outcome at each of them, the source never leaves the prefix, and the off-prefix default is never
  consulted (`replay_follows`).
- **Same initial world.** `w0 env call` (the contract's opening account state and code view) is
  the index `terminates` and `meets` quantify over. `post_run`: from `Dom`, `Valid (w0 env call)
  call`, `lawful_run P`, `equiv` and `terminates`/`meets`, the actual run's observation `P.observe`
  meets `Allowed` and `Post` (for `.halted`).
- **Semantic reverts** are `.halted false …`, so they meet `Allowed` and `Post`. Only `.abort` is
  separate, and it must prove `Rollback` (R6: the contract's account and the logs are as before
  the frame).
- **Scope**: `Dom` and `Valid`. No other premise: no runner premise, no `CallEnvOk`, no
  `EcrecoverAgree`.

### 4.3 What each layer proves

| Layer | Obligation |
|---|---|
| L0 SolidCore | `runS`, `attempts`, `Lawful`, `σ_r`, `lawful_run` (source side), prefix-totality, `replay_follows` |
| L1 generic stage | `TTree` (slice 1: §5's limits); source to first MIR, stepwise on attempts and sent states |
| L2 MIR | the oracle hypothesis on strategies (`CallsAgreeS`), every pass generic in it |
| L3 bytes | `Proj.of`, `run_total`, `halt_classified`; the `CALL` cut with the zero-value rule, its `depth` branch and its out-of-gas abort; R1, R5, R6, R7 for calls; `Rollback` |
| L4 statement | `OpenTrace`, `openTrace_of_check`, the witness |

### 4.4 Witness

```lean
def Witness (c) (fuel) (code) (Valid) : Prop :=
  ∃ env gas call P, Dom env gas call ∧ Valid (w0 env call) call ∧
    Proj.of env gas code call = some P ∧ P.ends.isHaltedSuccess ∧
    (∃ i, P.attempt i = (req, (A, K), .child true data A' K' logs none) ∧
          A'.storage slot ≠ A.storage slot) ∧                     -- the reentrant write
    Source.runS (w0 env call) (σ_r P) fuel c call = some P.observe ∧
    Source.runS (w0 env call) σ_fail fuel c call ≠ some P.observe  -- same world, same call
```

The witness must exhibit a **nested callback from a distinct callee into the contract**, checked
by the kernel: `B ≠ self`, and EthLib's run of `B`'s frame (inside the attempt) contains a
nested frame of the contract's own code, entered by `B` with the setter's calldata, which
succeeds and writes the slot the resumed state shows changed. A successful call to `self`, or a
storage delta alone, does not establish it:

```lean
  ∧ req.target ≠ self ∧ NestedCallback env gas code call P i B setterCalldata slot
```

Concretely: `env` holds the contract and a callee `B` whose code calls the contract's setter with
a fixed word, then returns a word; `call` is an advertised call of the certified function that
makes the slice-1 `CALL` to `B`. The replay and the counterfactual (`σ_fail`, the all-failing
strategy, lawful) run on the same `w0 env call` and `call`. Proved by the kernel (no `native_decide`): by evaluation if the run reduces in the
kernel within the per-run caps, else by the same symbolic step theorems the bytes edge uses,
instantiated.

## 5. Slice 1, frozen

**In scope**, and nothing else:

- One external entry point per certified function, non-payable, called by an ordinary message
  (§3.1), the contract pre-existing (`Dom`).
- At most **two** `CALL`s per execution path, counted statically on the function's tree, none in
  a loop, none in a modifier, none in inline assembly.
- Each `CALL`: value the literal `0`; a high-level call of a non-view external function of an
  interface, target a word (argument or storage), word arguments, at most one word return, no
  gas option, no `try`. The `EXTCODESIZE` guard solc emits before it reads the code view.
- A target that equals `self` at run time is an ordinary opaque attempt; a **syntactic** self-call
  (`this.f()`, `address(this)` as target) is refused.

**Refusal tests**, one per excluded case, each refused at the source with its reason and, built
by mutating the bytes of an accepted contract where it applies, at the bytes:

| Case | Source reason | Bytes refusal |
|---|---|---|
| three `CALL`s on one path | `calls per path > 2` | — |
| `CALL` in a loop | `call in loop` | — |
| `this.f()` | `syntactic self-call` | — |
| `STATICCALL` (view interface call) | `staticcall: slice 2` | `STATICCALL` byte not cut |
| `DELEGATECALL`, `CALLCODE` | by kind | byte not cut |
| `CALL` with value `v`, `transfer`, `send` | `value call` | value operand not provably zero |
| `payable` function, `msg.value` | `payable` | `CALLVALUE` check removed: refused |
| `address(this).balance`, `addr.balance` | `balance read` | `SELFBALANCE`/`BALANCE` not cut |
| `fallback`, `receive` | `fallback/receive` | — |
| `try`/`catch` | `try` | — |
| a gas option | `gas option` | — |
| dynamic or multi-word return | `return shape` | — |
| call in a modifier | `call in modifier` | — |
| `new C()`, `CREATE`/`CREATE2` | `creation` | byte not cut |
| `selfdestruct` | `selfdestruct` | byte not cut |
| inline-assembly call | `assembly` | — |

Controls on an accepted contract: the `CALL` value operand made nonzero; the two calls swapped;
a storage read after a call moved before it; a spec claiming storage is unchanged across the
call (false under the witness's reentrant callee). Differential cases (forge): reentrant callee
writing storage, reverting callee, empty account, logging callee, depth 1024, insufficient gas
at the CALL step (abort), a run-time target equal to `self`.

Target: a real contract meeting exactly these limits (the 33-contract matrix has none, so from
outside it).

## 6. Ownership and boundaries

JSON is decoded once into types: Lean structures that read or write a schema document derive
`FromJson`/`ToJson` (no `Json.getObjVal?`/`getArrVal?` walks); Rust uses typed `serde` structs
with `deny_unknown_fields` where the schema is closed (no `serde_json::Value` indexing); scripts
use dataclasses.

New files only: `SolidCore/Refinement/Trace/*.lean`, `Generic/TraceTree.lean`,
`Generic/TraceErase.lean`, `Generic/TraceStage.lean`, `Solar/AssembleTrace*.lean` (except
`*Create*`), `Verify/ShapeTrace.lean`. Shared hunks (`lakefile.lean` roots, later the dispatcher
entry) are agreed per hunk; driver changes go through the driver's owner.

### 6.1 With the creation work

Creation owns `Trace/Create.lean`, `Generic/TraceCreate.lean`, `Solar/AssembleTraceCreate*.lean`,
`Verify/ShapeTraceCreate.lean` and the create facts. The records carry, from the start: `create` /
`create2` kinds with value, init code and salt; `created` in `TOut.child`; the nonce in the
account state, sent and resumed; refused by name until creation lands. R7 for create kinds is
stated on the **creator increment**, as EthLib performs it: no increment on a no-child failure
(balance, depth) or when the creator's nonce is already the maximum (EIP-2681, which fails
before the increment and must be told apart from a collision, which fails after it); otherwise `nonce' = nonce + 1` whether or not init code runs (an address
collision fails after the increment, with no init code executed), plus whatever a successful
child's reentrant creations add.

`Solar/AssembleTraceSeg` and `AssembleTraceRun` take the program's end `E ≤ code.size`, and the
boundary is a control-flow theorem over EthLib's decoding of the **whole** code, not the
inequality: `exec_below_E`, every pc the frame executes is below `E`. It rests on: the
instruction boundaries EthLib's decoding gives from 0 over all of `code` agree with the
checker's on `[0, E)`, and no instruction starting below `E` ends past it (no `PUSH` immediate
crosses `E`); every successor of a reachable instruction (fall-through, and each jump target the
checker resolves) is a checked instruction below `E` or the instruction halts; and EthLib's
valid-`JUMPDEST` set, computed over the whole code, is never reached at or past `E`, since the
only jumps are to resolved targets below `E` (a `0x5b` in the data after `E` may be a valid
`JUMPDEST` by EthLib's analysis; it is unreachable, not invalid).
`CODECOPY` and `CODESIZE` read the whole code. With `E = code.size` it is today's statement.

### 6.2 With the inline-assembly work

The call primitive is SolidCore's existing external query (`emitLowLevelCall`); the Yul builtins
map onto it in the assembly work's files and stay refused there until the matching slice here
is accepted.

## 7. Settled choices

Separate `OpenTrace` tier, no CERTIFIED until an upfront prefix-safe `Resources` bound;
precompiles opaque; self-calls real attempts; `OpenObs` with balance checkpoints; own logs by
position, full interleaving only after SolidCore records event/call order.


## 11. Implementation notes and deviations

1. **The contract check tests something.** `Generic/TraceStage.lean` `checkT` takes the claimed ABI
   scope `abi` (the exported spec's selectors) and passes only when it is non-empty, names each
   selector once, names only selectors of the contract's ABI (`abiSelectors`) and `fns` checks
   exactly those selectors in order. Refusing controls: `checkT_nil` (empty scope) and
   `checkT_fns_nil` (no function checked, whatever the scope) are false by theorem;
   `tValid_inhabited` gives a call in scope for every check that passes.
2. **The reverting outer frame is proved, not assumed away.** The zero-value CALL cut on main
   (`Solar/AssembleCallValueZeroSeg.call0_cut`) reads back a run whose frame ends with no error, so
   it cannot cover a function that calls out and then reverts. L3 adds `call0_backR`/`call0_cutR`
   for runs that end with no error or with REVERT (`AssembleRevertCut.OkR`), as
   `AssembleRevertCall.staticcall_backR`/`staticcall_cutR` do for STATICCALL: a failing CALL step
   ends no such run (`error_ne_none_of_stepFailsR`), and REVERT shows the program's revert with its
   data, so `.halted false` meets `equiv`. An exceptional halt is `.abort` and must prove
   `Rollback`. A path the R-cut cannot read back makes the check fail: the contract is refused.
3. **The oracle hypothesis must count what the run table counts.** `TraceAgree`/`OAnsT` index the
   answer to a CALL by `machineCalls pre` (call events only), while a run's `tableOracle` answers by
   `sent w` (CALL and CREATE events). The two agree exactly on worlds with no create event, so
   both are restricted to such worlds (`NoCreate pre`), and the MIR proofs carry `NoCreate s.world`
   from the empty initial world: every effect the trace run accepts adds no create event (slice 1
   refuses creation), entering a function and terminators keep the world, and a CALL adds one call
   event. Creation, when slice 2 adds it, makes one positional index over calls and creates.
4. **The bytes edge answers by call, and a failed call's storage is free.** A run's `tableOracle`
   answers by message, so it cannot meet `TraceAgree`'s "every later world with no further call" on
   worlds that add a creation. `Solar/AssembleTraceTable.callOracle` is the same oracle indexed by
   calls (as `AssembleCallWorld.tabOracle` is for STATICCALL): `traceAgree_callOracle` proves it meets
   `TraceAgree` with the table's answers, and `callOracle_agree` that it reads as `tableOracle` on
   every world with no creation, which is every world the checked bytes reach. Past the table it
   answers failure with empty data; its storage there is the base oracle's, so `AnsIs.store` and
   `OAnsT`'s storage clause hold only for successful answers, and the MIR proof runs a failure's
   continuation over the valuation holding the oracle's storage (it only bubbles, so its storage
   never reaches the observable).
5. **Deviation: the bytes edge answers by position, not by replaying requests.** Matching
   the run's requests and sent worlds through every layer (`Follows`, `StepsAgree`) would need each layer's
   simulation to carry requests, which none does. Instead the source runs under the run table's
   positional strategy `σ_T`: the `k`-th call is answered with the table's `k`-th flag, data and (on success)
   storage. `fold_finish_pos`/`source_runS_pos` give SolidCore's run as the trace tree under the positional
   callee, `stageT_pos`/`stageT_tab` give the MIR the same observable under the table's oracle by call, so
   source, MIR and bytes agree on one run with no request matching. What this drops from §4.2: the
   `Source.attempts … = P.attempts` conjunct (the source's requests equal the run's). The statement keeps
   one run (`σ_T` depends on the run's table only), lawfulness of `σ_T` (to prove: its replies meet the
   reply laws because the run's callee frames do), and the witness's reentrancy evidence, which reads
   the run itself. A request-level conjunct can come back later without changing the observable proof.
6. **The bytes edge must relate reverts (see 2).** The CALL run theorem on main
   (`AssembleCreateRunF.runs_of_checkCF`, from `segF`) reads back only runs that succeed and gives `Within`,
   whose second disjunct (`Shapes.Inert`) lets every failed run with unchanged storage and no logs stand
   for itself, so it never proves a revert's data. Slice 1's bytes edge is stated as `WithinR`
   (`AssembleRevert.WithinR`): a run that succeeds or reverts gives the program's result (output, logs,
   storage); only an exceptional halt (`HaltsExceptionally`) may fail with nothing changed, which is the
   `.abort` case and its rollback, proved by EthLib's run rather than assumed. Plan, in C3 files:
   `AssembleTraceSegR.segTR` (`segF`'s CALL, GAS and plain cases over `OkR` runs, with `call0_cutR`, REVERT by
   `AssembleRevertCut.revert_backR`, failing steps by `error_ne_none_of_stepFailsR`; CREATE2 and CODECOPY
   refused by the slice-1 checker `checkT1 := checkCF ∧ no CREATE2/CODECOPY/STATICCALL` in the program), then
   `within_of_advancesTR` and `runs_of_checkT1R` giving `WithinR` under `tableOracle`, moved to `callOracle` on
   create-free worlds (`callOracle_agree`).
7. **Two oracles, one run.** The bytes edge (`AssembleTraceRunR.runs_of_checkCFR`, `WithinR`) holds under the
   CREATE bytes edge's oracle `FO code T.run T.cre`, which answers by message and reads the creation table after a
   creation; the trace stage (`stageT_run`) holds under `callOracle (baseF code) T.run`, by call. They agree
   on every world with no creation (`callOracle_agree`, and `FO` reads the run table when the last message is
   no creation), but the MIR-to-EVM-IR stage is stated at one oracle. The bridge, in C3 files:
   `Module.noCreate` (no CREATE/CREATE2 effect in the lowered MIR module, a check `checkT` adds, refusing
   creation at MIR), a frame invariant (the world has no creation; pending returns and resumed
   instructions create nothing), `apply_congr` (an effect that creates nothing reads two oracles that agree
   on creation-free worlds alike) and `moduleRun_congr` (the module's run is the same under both). Then
   source (`tableStrategy`) = MIR (`callOracle`) = MIR (`FO`) = EVM IR (`FO`) = bytes, with `WithinR`'s exceptional
   halt as the `.abort` case.
8. **The post-call worlds come from EthLib's states.** `stageT_run` needs, for each successful call of the
   run, an open world whose contract storage reads as the table's stored function. A table stores a
   function `Word → Word`, an open world's account storage is a finite map, so the worlds cannot be built
   from the table alone; but every stored function the cuts push is `storeOf st' msg.currentTarget` of an
   EthLib state `st'`, whose storage is finite. Plan: `runs_of_checkCFR` also returns, for each table entry,
   the EthLib state it was read from (a list `sts` with `T.stores = sts.map (storeOf · self)`, threaded
   through `segTR`'s CALL case, where `call0_cutQR` already names the state `st2`); a converter `worldOf` from an
   EthLib state's self account to an open world with `storageIn (worldOf st) slot = (storeOf st self (ofNat
   slot)).toNat` and the contract's code; then `posts := sts.map worldOf` meets `stageT_run`'s `hsto` and `hcode`
   (the code by EthLib's R5: a CALL never changes the caller's code).
9. **What the composed theorem still assumes of callees.**
   `AssembleTraceCompose.trace_source_bytes` proves source = bytes on one run, or an exceptional
   halt with nothing changed, under one named premise on the run, `SitesRunR`: at each CALL, the callee
   frame EthLib's runner returns meets `CallOk`: (a) the contract's account still exists after it, (b) if
   it succeeds it added no log, (c) its output has fewer than 2^256 bytes. (b) is not a proof gap but a
   model gap: SolarTV's world records only the frame's own logs (`called` adds no callee log), while
   EthLib's observable includes a callee's logs, so a callee that emits (an ERC-20 `Transfer`) makes the MIR
   and the bytes disagree. Removing (b) needs SolarTV's machine to carry callee logs through the oracle
   (a log answer per call, shared by every MIR and EVM IR semantics). (a) and (c) look provable
   from EthLib (no SELFDESTRUCT in the checked code, Cancun's rule for pre-existing accounts; memory and
   gas bound the output). Slice 1 proves (a) and (c) from EthLib and replaces (b) by `RunLogsNoneIn`,
   a fact of the one run (its outer frame has no log if it ends normally or reverts), which its
   statement carries explicitly, contrary to §4.2's "no other premise" (CALL_TRACE_SLICE1.md).
