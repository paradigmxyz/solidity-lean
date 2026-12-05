import Certify.Tests.Stages.Support
import counter.gen.Counter.Manifest
import counter.gen.Counter.Stage0
import counter.gen.Counter.Sched
import counter.gen.Counter.Evm1
import counter.gen.Counter.Evm2
import counter.gen.Counter.Evm3
import counter.gen.Counter.Evm4
import counter.gen.Counter.Evm5
import counter.gen.Counter.Bytecode

/-! # Negative controls of the stage commands, on Counter's committed export

The mutations negative.sh and stage_neg.sh made to exported text, made here to the exported data:
each must be refuted by the kernel check's own mismatch (a run that ends differently, a walk or a
checker that rejects), never by a timeout. -/

namespace Certify.Tests.Stages.Counter

open SolarTV SolarTV.Machine SolarTV.Export.Counter SolarTV.Milestone.W1

/-! ## A stage changed: the run proof fails on the path where the results differ -/

-- The final EVM IR dispatching `get()` on another selector.
certify_mutant SolarTV.Export.Counter.evm5 as evm5Selector at 0 7 :=
  SolarTV.EVM.Program.Instr.op (SolarTV.EVM.Memory.Op.stack (SolarTV.EVM.Op.push 0x6d4ce63d))

-- The final EVM IR storing nothing: `inc`'s SSTORE dropped as two POPs' worth (POP).
certify_mutant SolarTV.Export.Counter.evm5 as evm5NoStore at 0 29 :=
  SolarTV.EVM.Program.Instr.op (SolarTV.EVM.Memory.Op.stack SolarTV.EVM.Op.pop)

certify_expect_failure "sym_exec: the runs end in different results" in
theorem selector_run (o : Oracle) (call : Call) :
    EVM.Program.run o evm4 call 6 = EVM.Program.run o evm5Selector call 4 := by
  certify_stage

certify_expect_failure "sym_exec: the runs end in different results" in
theorem store_run (o : Oracle) (call : Call) :
    EVM.Program.run o evm4 call 6 = EVM.Program.run o evm5NoStore call 4 := by
  certify_stage

/-! ## The bytecode changed: the assembly walk and the loop checker reject it -/

certify_assembly SolarTV.Export.Counter in Asm

def code : ByteArray := ⟨(bytecode.map UInt8.ofNat).toArray⟩

certify_loop_checker SolarTV.Export.Counter evm5 code code

/-- The bytecode with byte `i` replaced by `b`. -/
def mutant (i b : Nat) : List Nat := bytecode.set i b

set_option maxRecDepth 100000 in
/-- A jump target moved (byte 2), an SSTORE as POP (byte 50), CREATE for SSTORE (byte 50): the
walk of the final EVM IR's items reaches another stream or none. -/
theorem walk_rejects : [(2, 53), (50, 80), (50, 240)].all fun (i, b) =>
    SolarTV.Assembly.walk (mutant i b) Asm.offset 0 Asm.items != some Asm.stream := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checkL_rejects : [(2, 53), (50, 80), (50, 240)].all fun (i, b) =>
    !SolidCore.Refinement.Solar.AssembleLoop.checkL evm5 ⟨((mutant i b).map UInt8.ofNat).toArray⟩ cert maxs := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The checker rejects the stage changed against the unchanged bytecode. -/
theorem checkL_rejects_stage :
    SolidCore.Refinement.Solar.AssembleLoop.checkL evm5Selector code cert maxs = false := by
  decide +kernel

/-! ## The certificate changed: the kernel's evaluation of the checker rejects it -/

set_option maxRecDepth 100000 in
/-- A budget below the block's items. -/
theorem checkL_rejects_cost :
    SolidCore.Refinement.Solar.AssembleLoop.checkL evm5 code { cert with costs := cert.costs.set 0 1 } maxs = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- A label at a byte that is no JUMPDEST. -/
theorem checkL_rejects_offset :
    SolidCore.Refinement.Solar.AssembleLoop.checkL evm5 code { cert with offsets := cert.offsets.set 1 0x35 } maxs = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- A memory bound below the stores. -/
theorem checkL_rejects_top :
    SolidCore.Refinement.Solar.AssembleLoop.checkL evm5 code { cert with top := 0 } maxs = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- A highest height below the one the block is entered with. -/
theorem checkL_rejects_maxs :
    SolidCore.Refinement.Solar.AssembleLoop.checkL evm5 code cert (maxs.set 3 0) = false := by
  decide +kernel

/-! ## A document out of shape is refused before any declaration -/

open Lean

/-- An `asm_cert` body with every field of the schema. -/
def fullBody : List (String × Json) := [("stage", "Evm5.json"),
  ("stage_sha256", String.ofList (List.replicate 64 'a')), ("bytecode_sha256", String.ofList (List.replicate 64 'b')),
  ("route", "loop"), ("maxs", Json.arr #[]), ("knowns", Json.null), ("ctxs", Json.null), ("frames", Json.null),
  ("skipped", Json.arr #[]), ("gas_bound", Json.null), ("mem", Json.null),
  ("cert", Json.mkObj [("offsets", Json.arr #[]), ("needs", Json.arr #[]), ("top", "0"), ("turned", Json.arr #[]),
    ("costs", Json.arr #[]), ("types", Json.arr #[]), ("rets", Json.arr #[]), ("env", false), ("reads", false),
    ("calls", false), ("creates", false)])]

#guard (Certify.Stages.readAsmCertBody (Json.mkObj fullBody)).toOption.isSome

/-- The same body with a field the schema does not have. -/
def extraField : Json := Json.mkObj (fullBody ++ [("note", Json.str "x")])

#guard match Certify.Stages.readAsmCertBody extraField with
  | .ok _ => false
  | .error f => f.message == "asm_cert: unknown field \"note\""

-- A digest that is not 64 lowercase hex digits (a 1.x draft's empty one) is refused.
#guard (Certify.Stages.readAsmCertBody (Json.mkObj fullBody |>.setObjVal! "stage_sha256" "")).toOption.isNone

end Certify.Tests.Stages.Counter
