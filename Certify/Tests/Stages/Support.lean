import Lean
import Certify.Stages.Command

/-! # Test support for the stage commands' negative controls

`certify_mutant P as Q at b k := i` declares `Q`, the EVM IR program `P` with instruction `k` of
block `b` replaced by the instruction term `i`: a mutation of the exported data, restated as the
literal the export's text would be. `certify_expect_failure "s" in cmd` elaborates `cmd` and
succeeds only when it fails with an error containing `s`, and not by a timeout or the recursion
limit: a negative control must be refuted by the check's own mismatch. -/

namespace Certify.Tests.Stages

open Lean Elab Command Certify.Stages

syntax (name := certifyMutant) "certify_mutant " ident " as " ident " at " num num " := " term : command

@[command_elab certifyMutant] def elabMutant : CommandElab := fun stx => do
  let `(certify_mutant $p as $q at $b $k := $t) := stx | throwUnsupportedSyntax
  let prog ← evalIn SolarTV.EVM.Program.Program p.getId
  let (b, k) := (b.getNat, k.getNat)
  unless b < prog.blocks.length && k < (prog.blocks.getD b []).length do
    throwError "no instruction {k} in block {b} of {p.getId}"
  let blocksT ← (prog.blocks.toArray.zipIdx).mapM fun (bl, bi) => do
    let xs ← (bl.toArray.zipIdx).mapM fun (ins, ki) =>
      if bi == b && ki == k then pure t else instrTerm ins
    `([$xs,*])
  elabCommand (← `(command| def $q : SolarTV.EVM.Program.Program := { blocks := [$blocksT,*] }))

syntax (name := certifyExpectFailure) "certify_expect_failure " str " in " command : command

@[command_elab certifyExpectFailure] def elabExpectFailure : CommandElab := fun stx => do
  let `(certify_expect_failure $s in $cmd) := stx | throwUnsupportedSyntax
  let saved := (← get).messages
  modify fun st => { st with messages := {} }
  let env ← getEnv
  -- Elaborated synchronously, so that a proof's errors are this command's messages.
  try withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) (elabCommand cmd)
  catch e => logException e
  let msgs := (← get).messages
  modify fun st => { st with messages := saved }
  -- the failed declaration leaves nothing behind
  setEnv env
  let errs ← (msgs.toList.filter (·.severity == .error)).mapM (·.toString)
  if errs.isEmpty then
    throwError "negative control not refuted: the command elaborated"
  if errs.any (fun e => (e.splitOn "timeout").length > 1 || (e.splitOn "maximum recursion").length > 1) then
    throwError "negative control refuted by a resource limit, not its mismatch: {errs}"
  unless errs.any (fun e => (e.splitOn s.getString).length > 1) do
    throwError "negative control refuted, but not with /{s.getString}/: {errs}"

end Certify.Tests.Stages

/-! ## MIR mutations

`certify_mir_mutant P as Q at f b k := i` declares `Q`, the lowered MIR module `P` with instruction
`k` of block `b` of function `f` replaced by the term `i` (`at f b term := t` replaces the block's
terminator), restated as the literal the export's text would be. -/

namespace Certify.Tests.Stages

open Lean Elab Command Certify.Stages SolarTV.MIR.Lowered

def mirOperandT : Operand → CommandElabM Term
  | .value n => `(SolarTV.MIR.Lowered.Operand.value $(num n))
  | .const w => `(SolarTV.MIR.Lowered.Operand.const $(num w.toNat))

def mirOperandsT (xs : List Operand) : CommandElabM Term := do
  let xs ← xs.toArray.mapM mirOperandT
  `([$xs,*])

def mirEffectT (e : SolarTV.Machine.Effect) : CommandElabM Term :=
  match effectName e with
  | some n => pure (i (`SolarTV.Machine.Effect ++ Name.mkSimple n))
  | none => match e with
    | .log t => `(SolarTV.Machine.Effect.log $(num t))
    | .env s => `(SolarTV.Machine.Effect.env $(Syntax.mkStrLit s))
    | _ => throwError "certify_mir_mutant: an effect it does not restate"

def mirOptT : Option Nat → CommandElabM Term
  | none => `(Option.none)
  | some n => `(Option.some $(num n))

def mirOpT (op : SolarTV.EVM.Op) : CommandElabM Term :=
  match opName op with
  | some n => pure (i (`SolarTV.EVM.Op ++ Name.mkSimple n))
  | none => throwError "certify_mir_mutant: a stack operation in lowered MIR"

def mirInstT : Inst → CommandElabM Term
  | .pure d op args => do `(SolarTV.MIR.Lowered.Inst.pure $(num d) $(← mirOpT op) $(← mirOperandsT args))
  | .effect d e args => do `(SolarTV.MIR.Lowered.Inst.effect $(← mirOptT d) $(← mirEffectT e) $(← mirOperandsT args))
  | .ne d a b => do `(SolarTV.MIR.Lowered.Inst.ne $(num d) $(← mirOperandT a) $(← mirOperandT b))
  | .assume n op args => do `(SolarTV.MIR.Lowered.Inst.assume $(← boolT n) $(← mirOpT op) $(← mirOperandsT args))
  | .word d a => do `(SolarTV.MIR.Lowered.Inst.word $(num d) $(← mirOperandT a))
  | .low d bits a => do `(SolarTV.MIR.Lowered.Inst.low $(num d) $(num bits) $(← mirOperandT a))
  | .select d c y n => do `(SolarTV.MIR.Lowered.Inst.select $(num d) $(← mirOperandT c) $(← mirOperandT y) $(← mirOperandT n))
  | .heapFloor d w => `(SolarTV.MIR.Lowered.Inst.heapFloor $(num d) $(num w.toNat))
  | .call d g args [] none => do `(SolarTV.MIR.Lowered.Inst.call $(← mirOptT d) $(num g) $(← mirOperandsT args))
  | _ => throwError "certify_mir_mutant: an instruction it does not restate"

def mirTermT : Terminator → CommandElabM Term
  | .jump t => `(SolarTV.MIR.Lowered.Terminator.jump $(num t))
  | .branch c y n => do `(SolarTV.MIR.Lowered.Terminator.branch $(← mirOperandT c) $(num y) $(num n))
  | .ret a b => do `(SolarTV.MIR.Lowered.Terminator.ret $(← mirOperandT a) $(← mirOperandT b))
  | .revert a b => do `(SolarTV.MIR.Lowered.Terminator.revert $(← mirOperandT a) $(← mirOperandT b))
  | .stop => `(SolarTV.MIR.Lowered.Terminator.stop)
  | .invalid => `(SolarTV.MIR.Lowered.Terminator.invalid)
  | .switch k d cs => do
    let cs ← cs.toArray.mapM fun (o, t) => do `(($(← mirOperandT o), $(num t)))
    `(SolarTV.MIR.Lowered.Terminator.switch $(← mirOperandT k) $(num d) [$cs,*])
  | .tailCall g args => do `(SolarTV.MIR.Lowered.Terminator.tailCall $(num g) $(← mirOperandsT args))
  | .leave vs => do `(SolarTV.MIR.Lowered.Terminator.leave $(← mirOperandsT vs))

syntax (name := certifyMirMutant) "certify_mir_mutant " ident " as " ident " at " num num (num <|> &"term") " := " term : command

@[command_elab certifyMirMutant] def elabMirMutant : CommandElab := fun stx => do
  let `(certify_mir_mutant $p as $q at $f $b $k := $t) := stx | throwUnsupportedSyntax
  let m ← evalIn SolarTV.MIR.Lowered.Module p.getId
  let (f, b) := (f.getNat, b.getNat)
  let k? : Option Nat := if k.raw.isOfKind numLitKind then some (TSyntax.getNat ⟨k.raw⟩) else none
  let some fn := m.functions[f]? | throwError "no function {f} in {p.getId}"
  let some bl := fn.blocks[b]? | throwError "no block {b} in function {f} of {p.getId}"
  if let some k := k? then
    unless k < bl.insts.length do throwError "no instruction {k} in block {b} of function {f}"
  let fnsT ← (m.functions.toArray.zipIdx).mapM fun (fn, fi) => do
    let blocksT ← (fn.blocks.toArray.zipIdx).mapM fun (bl, bi) => do
      let phis ← bl.phis.toArray.mapM fun (d, inc) => do
        let inc ← inc.toArray.mapM fun (pr, o) => do `(($(num pr), $(← mirOperandT o)))
        `(($(num d), [$inc,*]))
      let here := fi == f && bi == b
      let insts ← (bl.insts.toArray.zipIdx).mapM fun (ins, ki) =>
        if here && k? == some ki then pure t else mirInstT ins
      let term ← if here && k?.isNone then pure t else mirTermT bl.term
      `((⟨[$phis,*], [$insts,*], $term⟩ : SolarTV.MIR.Lowered.Block))
    let params ← natList fn.params
    let heap ← match fn.entryHeap with
      | none => `(Option.none)
      | some w => `(Option.some $(num w.toNat))
    `(({ params := $params, blocks := [$blocksT,*], entryHeap := $heap } : SolarTV.MIR.Lowered.Function))
  elabCommand (← `(command| def $q : SolarTV.MIR.Lowered.Module := { entry := $(num m.entry), functions := [$fnsT,*] }))

end Certify.Tests.Stages

