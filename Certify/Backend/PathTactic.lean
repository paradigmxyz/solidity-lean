import Lean

/-!
# Re-proving a backend MIR path theorem against another module

The backend proves, per path, what its first lowered MIR module returns on every call with that
path's guards (`mirPath<i>`). Those proofs evaluate the module, so they do not survive replacing it
by the driver's `stage0` as a term. `pathTactic` proves the same statement about `stage0` with the
backend's own method, unfolding `stage0` instead of the backend's translation of its capture:
normalize the path's guards, run the module layer's interpreter with `simp`, split each MIR guard
the run leaves unresolved, and close what remains by `rfl` or a contradiction among the guards.

The simp set names the backend's lemmas by the names its own proofs use, so the tactic runs in
the backend's scope (`backendScope`): its adapter namespace and the namespaces it opens.
-/

namespace Certify.Backend

open Lean Meta Elab Tactic

/-- Splits the first unresolved `if` in the goal (the guard a symbolic MIR run stops at) and
rewrites only that guard in both branches; fails when there is none. -/
elab "certify_split_mir_guard" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← goal.getType
    -- Lean's split traversal ignores proofs and implicit instance arguments, and resolves nested
    -- conditions before the surrounding decision.
    let some term ← findSplit? target .ite | throwError "no unresolved MIR guard"
    let name ← mkFreshUserName `guard
    let (yes, no) ← goal.byCases term.getAppArgs[1]! name
    replaceMainGoal [yes.mvarId, no.mvarId]
    evalTactic (← `(tactic| all_goals
      simp (config := {failIfUnchanged := false}) only [$(mkIdent name):term]))

/-- The namespaces of the backend's solar-tv package and its word rules, as the backend's build
names them (they are renamed apart from solidity-lean's own `SolarTV` and `EvmRules`). -/
structure BackendRoots where
  tv : Name := `SolarTVBackend
  rules : Name := `BackendRules
  deriving Inhabited

/-- The scope every backend module is elaborated in: the adapter namespace `ns` and its opens. -/
def backendOpens (r : BackendRoots) : List OpenDecl :=
  [.explicit `Journal (r.tv ++ `Execution.Journal), .explicit `readWord (r.tv ++ `Execution.readWord),
   .explicit `wordBytes (r.tv ++ `Execution.wordBytes), .explicit `Stop (r.tv ++ `EVM.State.Stop),
   .explicit `funded (r.tv ++ `EVM.State.BackendEntry.funded),
   .simple (r.tv ++ `EVM.State.BudgetedPath) [], .simple (r.tv ++ `EVM.State.SymbolicEntry) [],
   .simple r.rules [], .simple `EthLib.Base [], .simple `EthLib.Execution.State [],
   .simple `EthLib.Execution.Evm []]

/-- The lemmas that normalize a path's guards. -/
def guardLemmas : List Name :=
  [`environment, `length_bytes, `Evm.eq, `Evm.sub, `Evm.lt, `Evm.gt, `Evm.iszero, `Evm.or, `Evm.shr,
   `BitVec.or_eq_zero_iff, `highAddressBits, `subZero, `ultFalse, `BitVec.ult_iff_toNat_lt, `and_comm,
   `or_comm]

/-- The module layer's interpreter and the backend's observation lemmas, after the module. -/
def runLemmas (r : BackendRoots) : List Name :=
  [`List.range_succ, r.tv ++ `MIR.State.Scalar.word, r.tv ++ `MIR.State.widenBits,
   `SolarTV.MIR.Lowered.Module.run, `SolarTV.MIR.Lowered.Module.startState,
   `SolarTV.MIR.Lowered.Function.start, `SolarTV.Machine.iterate, `SolarTV.MIR.Lowered.moduleBlock,
   `SolarTV.MIR.Lowered.segment, `SolarTV.MIR.Lowered.splitCall, `SolarTV.MIR.Lowered.bindPhis,
   `SolarTV.MIR.Lowered.bindParams, `SolarTV.MIR.Lowered.execInsts, `SolarTV.MIR.Lowered.switchTarget,
   `SolarTV.MIR.Lowered.evalPure, `SolarTV.MIR.Lowered.Env.set, `SolarTV.MIR.Lowered.Operand.eval,
   `SolarTV.MIR.Lowered.halt, `SolarTV.Machine.Effect.apply, `SolarTV.EVM.step, `EvmRules.Evm.lt,
   `EvmRules.Evm.gt, `EvmRules.Evm.ne, `EvmRules.Evm.or, `EvmRules.Evm.shr, `EvmRules.Evm.add,
   `BitVec.add_comm, `mir_load, `environment, `callOf, `length_bytes, `readStored, `readEmpty] ++
  guardLemmas ++ [`completion, `mirStateView]

private abbrev SimpArg := TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
  `Lean.Parser.Tactic.simpLemma]

private def lemmaArg (n : Name) : TacticM SimpArg := do
  let s ← `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  return ⟨s.raw⟩

private def starArg : TacticM SimpArg := do
  let s ← `(Lean.Parser.Tactic.simpStar| *)
  return ⟨s.raw⟩

/-- Proves the main goal, a path theorem about the module `stage0` whose guard hypotheses are
`hyps` (already introduced), the way the backend proves its own. -/
def pathTactic (r : BackendRoots) (stage0 : Name) (hyps : Array Name) : TacticM Unit := do
  let guards ← guardLemmas.toArray.mapM lemmaArg
  let run ← (#[stage0] ++ (runLemmas r).toArray).mapM lemmaArg
  let run := run ++ #[← starArg, ← lemmaArg `BitVec.ult_iff_toNat_lt]
  let hs : Array Term := hyps.map (⟨mkIdent ·⟩)
  unless hs.isEmpty do
    evalTactic (← `(tactic| try simp [$guards,*] at $hs*))
  evalTactic (← `(tactic| simp [$run,*]))
  evalTactic (← `(tactic| all_goals try (certify_split_mir_guard <;> simp_all)))
  evalTactic (← `(tactic| all_goals try simp [$run,*]))
  evalTactic (← `(tactic| all_goals first | rfl | (exfalso; omega)))

end Certify.Backend
