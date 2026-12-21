import SolidCore.Refinement.Solar.AssembleTraceBridge
import SolidCore.Refinement.Solar.AssembleTraceWorld

/-!
# Slice 1, source to bytecode, run by run

For a contract SolidCore's trace check accepts (`Generic.checkT`), whose lowered MIR module creates nothing
(`Generic.modNoCreate`), lowered to EVM IR (`Certified`, the backend stages) and to bytecode that the checker with
calls accepts (`AssemblyCut.checkCF`): every result of the exact bytecode on a call in scope, at any gas below
`2 ^ 256`, whose run meets `SitesRunR`, is SolidCore's result under a lawful strategy (the strategy of the run's
table, `tableStrategy`), or the run halted exceptionally and failed with nothing changed
(`trace_source_bytes`). `trace_source_bytesE` is the same for a program whose walk ends at
`E ≤ code.size`, under `SitesRunRN` (which `SitesRunR` gives, `sitesRunRN_of`) (`AssembleTraceSimE.checkCFE`), with the code past `E` (such as a child's init
code) as data; `trace_source_bytes` is it at `E = code.size`.

The chain, on one run: the bytes are the EVM IR under the run's oracle (`AssembleTraceRunR.runs_of_checkCFR`,
relating reverts), the EVM IR is the lowered MIR (`stage_of_certified`), the MIR under that oracle is the MIR under
the table's oracle by call (`AssembleTraceBridge.mir_FO_eq`), which is SolidCore under the table's strategy, whose
post-call worlds are the sent worlds with the contract's storage the table's (`AssembleTraceTable.stageT_run`,
`AssembleTraceWorld.setSelfStorage`, the storages finite by `AssembleTraceStorage.storage_of_tx`).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCompose

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Solar.RunOracle SolidCore.Refinement.Solar.AssembleCut
open SolidCore.Refinement.Solar.AssembleCreateRun SolidCore.Refinement.Solar.AssembleCreateRunF
open SolidCore.Refinement.Solar.AssembleTraceSegR SolidCore.Refinement.Solar.AssembleTraceRunR
open SolidCore.Refinement.Solar.AssembleTraceTable SolidCore.Refinement.Solar.AssembleTraceBridge
open SolidCore.Refinement.Solar.AssembleTraceWorld SolidCore.Refinement.Solar.AssembleLoop

/-- The finite storage the table's `k`-th entry reads as, the empty storage past the table. -/
noncomputable def storeAt (T : RunTable) (hfin : FinStores T) (k : Nat) : EvmYul.Storage :=
  if hk : k < T.stores.length then Classical.choose (hfin.1 _ (List.getElem_mem hk)) else default

/-- The worlds the table's strategy leaves: the sent world with the contract's storage the table's. -/
noncomputable def postOf (T : RunTable) (hfin : FinStores T) (k : Nat) (sent : Trace.World') : Trace.World' :=
  setSelfStorage sent (storeAt T hfin k)

theorem postOf_sto (T : RunTable) (hfin : FinStores T) (k : Nat) (sent : Trace.World')
    (hok : T.oks.getD k false = true) (j : Nat) :
    storageIn (postOf T hfin k sent) (j % wordSize) % wordSize =
      (T.stores.getD k (fun _ => 0) (BitVec.ofNat 256 j)).toNat := by
  have hk : k < T.stores.length := by
    rw [hfin.2.1]
    by_contra hn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hok
    cases hok
  have hj : j % wordSize < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hS := Classical.choose_spec (hfin.1 _ (List.getElem_mem hk)) (j % wordSize) hj
  have e : BitVec.ofNat 256 (j % wordSize) = BitVec.ofNat 256 j := BitVec.eq_of_toNat_eq (by simp [wordSize])
  rw [e] at hS
  unfold postOf storeAt
  rw [storageIn_setSelfStorage, dif_pos hk, hS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some, Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem fit_of_finStores {T : RunTable} (hfin : FinStores T) (k : Nat) :
    (T.outs.getD k .empty).size < 2 ^ 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : T.outs[k]? with
  | none => simp
  | some o => exact hfin.2.2 o (List.mem_of_getElem? h)

/-- **Slice 1's check of a contract and its lowered MIR**: the trace check (`Generic.checkT`) and no
CREATE or CREATE2 effect in the module (`Generic.modNoCreate`), which refuses creation at MIR. -/
def checkT1 (fuel mirFuel : Nat) (core : SolidCore.Solidity.Source.Contract) (m : SolarTV.MIR.Lowered.Module)
    (abi : List Nat) (fns : List TFn) (env : EnvFlags := .off) : Bool :=
  checkT fuel mirFuel core m abi fns env && modNoCreate m

theorem checkT1_parts {fuel mirFuel : Nat} {core : SolidCore.Solidity.Source.Contract}
    {m : SolarTV.MIR.Lowered.Module} {abi : List Nat} {fns : List TFn} {env : EnvFlags}
    (h : checkT1 fuel mirFuel core m abi fns env = true) :
    checkT fuel mirFuel core m abi fns env = true ∧ modNoCreate m = true := by
  simpa [checkT1] using h

/-- **Slice 1, source to bytecode, on one run, for a program that ends at `E`**: every result of
the exact bytecode on a call in scope whose run meets `SitesRunRN` is SolidCore's result under a lawful
strategy, or a failure of a run that halted exceptionally, which changes nothing; the checker's walk of
the program ends at `E ≤ bc.size` (`AssembleTraceSimE.checkCFE`), the code past it being data. -/
theorem trace_source_bytesE {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {env : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns env = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    {E : Nat} (hc : AssembleTraceSimE.checkCFE p bc cert mx E = true) (hcr : cert.creates = true)
    {S : Call → Prop}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk env (callOracle (baseF bc) T)) (w : Trace.W0) (code : List SolidCore.Solidity.Byte)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns s call) (hS : S call)
    (hQ : SitesRunRN gas bc call) (obs : Observable) (hrun : Final.Target.runWith gas bc call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful code σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionally gas bc call ∧ obs.success = false ∧ obs.storage = slotValue call.storage ∧
        obs.logs = []) := by
  obtain ⟨hchk, hmnc⟩ := checkT1_parts hchk1
  obtain ⟨T, hfin, hW⟩ := runs_of_checkCFRE hc hcr gas hgas call hQ
  rcases hW call rfl obs hrun with h | h
  · have hm := stage_of_certified (back (FO bc T.run T.cre)) call hS obs h
    change (SolarTV.MIR.Lowered.moduleSem _).run m call = some obs at hm
    rw [mir_FO_eq bc T.run T.cre hmnc call] at hm
    have hcode : ∀ k sent, Trace.CodeView.of (postOf T.run hfin k sent) selfAddress =
        Trace.CodeView.of sent selfAddress := fun k sent => codeView_setSelfStorage _ _
    obtain ⟨obs', hsrc, hmir⟩ := stageT_run (code := code) hd hsw hchk w call hv (baseF bc) T.run
      (postOf T.run hfin) hfin.2.1 (fit_of_finStores hfin) hcode (postOf_sto T.run hfin) (henv T.run)
    rw [hm] at hmir
    cases hmir
    exact Or.inl ⟨_, tableStrategy_lawful code T.run (postOf T.run hfin) (fit_of_finStores hfin) hcode, hsrc⟩
  · exact Or.inr h

/-- **Slice 1, source to bytecode, on one run**: every result of the exact bytecode on a call in scope
whose run meets `SitesRunR` is SolidCore's result under a lawful strategy, or a failure of a run that
halted exceptionally, which changes nothing. `trace_source_bytesE` at `E = bc.size`. -/
theorem trace_source_bytes {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {env : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns env = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    (hc : checkCF p bc cert mx = true) (hcr : cert.creates = true) {S : Call → Prop}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk env (callOracle (baseF bc) T)) (w : Trace.W0) (code : List SolidCore.Solidity.Byte)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns s call) (hS : S call)
    (hQ : SitesRunR gas bc call) (obs : Observable) (hrun : Final.Target.runWith gas bc call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful code σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionally gas bc call ∧ obs.success = false ∧ obs.storage = slotValue call.storage ∧
        obs.logs = []) :=
  trace_source_bytesE hd hsw hchk1 (E := bc.size) (by rw [AssembleTraceSimE.checkCFE_size]; exact hc) hcr
    back henv w code gas hgas call hv hS (sitesRunRN_of hQ) obs hrun

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCompose.trace_source_bytesE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_source_bytesE

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCompose.trace_source_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_source_bytes

end SolidCore.Refinement.Solar.AssembleTraceCompose
