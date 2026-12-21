import SolidCore.Refinement.Solar.AssembleTraceRunR
import SolidCore.Refinement.Solar.AssembleTraceTable
import SolidCore.Refinement.Generic.TraceOracleCongr

/-!
# The bytes edge's oracle and the trace stage's agree without creation

The CREATE bytes edge's oracle `FO code T A` (under which `AssembleTraceRunR.runs_of_checkCFR` holds) and the run
table's oracle by call `callOracle (baseF code) T` (under which `AssembleTraceTable.stageT_run` holds) answer
alike on every world with no creation (`FO_callOracle_agree`), so a lowered MIR module with no creation runs
alike under both (`mir_FO_eq`, from `Generic.moduleRun_congr`).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceBridge

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Solar.RunOracle SolidCore.Refinement.Solar.AssembleCreateSeg
open SolidCore.Refinement.Solar.AssembleCreateRun SolidCore.Refinement.Solar.AssembleTraceTable

/-- A world with no creation has no creation as its last message. -/
theorem lastCreate_of_noCreate {w : List Event} (h : NoCreate w) : lastCreate w = false := by
  unfold lastCreate
  cases hl : (w.filter Event.sends).getLast? with
  | none => rfl
  | some e =>
    have hm : e ∈ w := (List.mem_filter.mp (List.mem_of_getLast? hl)).1
    have he := h e hm
    cases e <;> simp_all [evCreates]

/-- **The two oracles of one run agree on every world with no creation.** -/
theorem FO_callOracle_agree (code : ByteArray) (T : RunTable) (A : CreateTable) :
    OAgree (FO code T A) (callOracle (baseF code) T) where
  env w hw n a := by
    obtain ⟨-, -, -, h⟩ := createOracle_other (o := tableOracle (baseF code) T) (A := A) (lastCreate_of_noCreate hw)
    rw [h, ((callOracle_agree (baseF code) T hw).1 n a).symm]
  result w hw := by
    obtain ⟨h, -⟩ := createOracle_other (o := tableOracle (baseF code) T) (A := A) (lastCreate_of_noCreate hw)
    rw [h, (callOracle_agree (baseF code) T hw).2.1.symm]
  storageAfter w hw := by
    obtain ⟨-, h, -⟩ := createOracle_other (o := tableOracle (baseF code) T) (A := A) (lastCreate_of_noCreate hw)
    rw [h, (callOracle_agree (baseF code) T hw).2.2.1.symm]
  transientAfter w hw := by
    obtain ⟨-, -, h, -⟩ := createOracle_other (o := tableOracle (baseF code) T) (A := A) (lastCreate_of_noCreate hw)
    rw [h, (callOracle_agree (baseF code) T hw).2.2.2.symm]
  keccak := rfl
  caller := rfl

/-- **The lowered MIR runs alike under the bytes edge's oracle and the trace stage's**, for a module
with no creation. -/
theorem mir_FO_eq (code : ByteArray) (T : RunTable) (A : CreateTable) {m : SolarTV.MIR.Lowered.Module}
    (hm : modNoCreate m = true) (call : Call) :
    (SolarTV.MIR.Lowered.moduleSem (FO code T A)).run m call =
      (SolarTV.MIR.Lowered.moduleSem (callOracle (baseF code) T)).run m call :=
  moduleRun_congr (FO_callOracle_agree code T A) hm call

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceBridge.mir_FO_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mir_FO_eq

end SolidCore.Refinement.Solar.AssembleTraceBridge
