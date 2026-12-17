import Certify.Data.Stage
import Certify.Stages.Infer
import Certify.Stages.AsmCert
import Certify.SpecConnect.SpecExport
import Certify.Tests.Footprint.Specs
import SolidCore.Refinement.Solar.AssembleLoop

/-! # A Lean-built run of Tok through every part of the footprint route

The program, stages and documents of the runs of the Lean-built token
(Certify/Tests/Footprint/Tok.lean): `tok_flat`, whose spec is `transfer`'s over the mapping at slot 0
(`flatB`), and `tok_nested`, whose spec is `approve`'s over the mapping of mappings at slot 1
(`nestedB`), and the documents only of `tok_ping`, whose spec is `ping`'s, over no mapping
(`pingB`: the caller route's control, Certify/Tests/Footprint/Run/Route.lean), and `tok_xk`, the
flat run with the `asm_cert` of the checker with known contexts (route `knownContexts`, the Lean
context inference `inferCtx` with `inferKnown`'s memory bound and constants) in place of the loop
checker's, with its refusal controls' documents (`writeControls`). Nothing here is a
compiler's output: the first lowered MIR (`stage0`), the scheduled EVM IR (`sched`), the final
EVM IR (`evm1`, the scheduled program unchanged) and the bytecode (`bytecode`, `evm1` assembled by
`assemble` below) are Lean values of this module, and every
document a run reads is written from them by `writeDocs` (under `.lake/build`, never committed)
before the parts read them:

* `stage0`: a call with value reverts; the selector picks `approve`, `ping` or `transfer`, any
  other reverts; `approve` and `transfer` revert on an address argument with bits above 160 (as
  SolidCore's checked decoding does), `approve` writes `allowance[msg.sender][spender]` at
  `keccak256(spender . keccak256(msg.sender . 1))`, `transfer` writes `balanceOf[to]` then
  `balanceOf[msg.sender]` at `keccak256(key . 0)`, and each returns the word 1;
* `sched` and `evm1`: the same blocks as stack code, each block starting and ending with an empty
  stack (a value a later block reads is read again from the call data);
* the documents of each run: the stages and their `stage_manifest`, the `interface` (with the
  NatSpec tags the succeeds witness reads: `transfer`'s spec in the flat run, `approve`'s
  succeeds-if condition in the nested run), the `asm_cert` of the loop checker (the Lean inference
  `inferRoute`) with the checker's gas at the final EVM IR's fuel, the `spec_export` of the run's
  bundle, and the `certify_request` (tier `certified`; the flat run's succeeds witness is
  `transfer`'s zero call, the nested run's non-vacuity witness `approve`'s succeeds-if condition). -/

namespace Certify.Tests.Footprint.Run

open Lean SolarTV

/-- The largest address word: an address argument above it reverts. -/
def maxAddr : Nat := 2 ^ 160 - 1

/-- Tok's first lowered MIR. -/
def stage0 : MIR.Lowered.Module :=
  { entry := 0,
    functions := [
    { blocks := [
      -- 0: a call with value reverts
      ⟨[], [.effect (some 0) .callvalue []], .branch (.value 0) 1 2⟩,
      -- 1: revert
      ⟨[], [], .revert (.const 0) (.const 0)⟩,
      -- 2: the selector; approve?
      ⟨[], [.effect (some 1) .calldataload [.const 0], .pure 2 .shr [.const 224, .value 1],
            .pure 3 .eq [.value 2, .const 0x095ea7b3]], .branch (.value 3) 4 3⟩,
      -- 3: ping?
      ⟨[], [.pure 4 .eq [.value 2, .const 0x5c36b186]], .branch (.value 4) 5 6⟩,
      -- 4: approve: an address argument with bits above 160 reverts
      ⟨[], [.effect (some 6) .calldataload [.const 4], .pure 7 .gt [.value 6, .const maxAddr]],
        .branch (.value 7) 1 8⟩,
      -- 5: ping: return true
      ⟨[], [.effect none .mstore [.const 0, .const 1]], .ret (.const 0) (.const 32)⟩,
      -- 6: transfer?
      ⟨[], [.pure 5 .eq [.value 2, .const 0xa9059cbb]], .branch (.value 5) 7 1⟩,
      -- 7: transfer: an address argument with bits above 160 reverts
      ⟨[], [.effect (some 12) .calldataload [.const 4], .pure 13 .gt [.value 12, .const maxAddr]],
        .branch (.value 13) 1 9⟩,
      -- 8: allowance[msg.sender][spender] = value; return true
      ⟨[], [.effect (some 8) .calldataload [.const 36], .effect (some 9) .caller [],
            .effect none .mstore [.const 0, .value 9], .effect none .mstore [.const 32, .const 1],
            .effect (some 10) .keccak256 [.const 0, .const 64],
            .effect none .mstore [.const 0, .value 6], .effect none .mstore [.const 32, .value 10],
            .effect (some 11) .keccak256 [.const 0, .const 64],
            .effect none .sstore [.value 11, .value 8],
            .effect none .mstore [.const 0, .const 1]], .ret (.const 0) (.const 32)⟩,
      -- 9: balanceOf[to] = value; balanceOf[msg.sender] = 0; return true
      ⟨[], [.effect (some 14) .calldataload [.const 36],
            .effect none .mstore [.const 0, .value 12], .effect none .mstore [.const 32, .const 0],
            .effect (some 15) .keccak256 [.const 0, .const 64],
            .effect none .sstore [.value 15, .value 14],
            .effect (some 16) .caller [],
            .effect none .mstore [.const 0, .value 16], .effect none .mstore [.const 32, .const 0],
            .effect (some 17) .keccak256 [.const 0, .const 64],
            .effect none .sstore [.value 17, .const 0],
            .effect none .mstore [.const 0, .const 1]], .ret (.const 0) (.const 32)⟩] }] }

section
open EVM.Program (Instr)

/-- A push of the word `v`. -/
def push (v : Nat) : Instr := .op (.stack (.push (BitVec.ofNat 256 v)))
/-- A stack operation. -/
def sop (o : EVM.Op) : Instr := .op (.stack o)
/-- The selector of the call: `shr(224, calldataload(0))`. -/
def selector : List Instr := [push 0, .effect .calldataload 1, push 224, sop .shr]
/-- `mstore(off, ·)` of the word on top. -/
def mstoreTop (off : Nat) : List Instr := [push off, .op .store]
/-- `keccak256(0, 64)`. -/
def hash64 : List Instr := [push 64, push 0, .effect .keccak256 2]
/-- Return the word 1. -/
def retTrue : List Instr := [push 1] ++ mstoreTop 0 ++ [push 32, push 0, .ret]

/-- Tok's scheduled EVM IR: `stage0`'s blocks as stack code, each starting and ending with an empty
stack. -/
def sched : EVM.Program.Program :=
  { blocks := [
    -- 0
    [.effect .callvalue 0, .jumpi 1, .jump 2],
    -- 1
    [push 0, push 0, .revert],
    -- 2
    selector ++ [push 0x095ea7b3, sop .eq, .jumpi 4, .jump 3],
    -- 3
    selector ++ [push 0x5c36b186, sop .eq, .jumpi 5, .jump 6],
    -- 4
    [push maxAddr, push 4, .effect .calldataload 1, sop .gt, .jumpi 1, .jump 8],
    -- 5
    retTrue,
    -- 6
    selector ++ [push 0xa9059cbb, sop .eq, .jumpi 7, .jump 1],
    -- 7
    [push maxAddr, push 4, .effect .calldataload 1, sop .gt, .jumpi 1, .jump 9],
    -- 8: value; mstore(0, caller); mstore(32, 1); h; mstore(0, spender); mstore(32, h); sstore
    [push 36, .effect .calldataload 1, .effect .caller 0] ++ mstoreTop 0 ++ [push 1] ++ mstoreTop 32 ++
      hash64 ++ [push 4, .effect .calldataload 1] ++ mstoreTop 0 ++ mstoreTop 32 ++ hash64 ++
      [.effect .sstore 2] ++ retTrue,
    -- 9: value; mstore(0, to); mstore(32, 0); sstore; mstore(0, caller); mstore(32, 0); sstore 0
    [push 36, .effect .calldataload 1, push 4, .effect .calldataload 1] ++ mstoreTop 0 ++ [push 0] ++
      mstoreTop 32 ++ hash64 ++ [.effect .sstore 2, .effect .caller 0] ++ mstoreTop 0 ++ [push 0] ++
      mstoreTop 32 ++ [push 0] ++ hash64 ++ [.effect .sstore 2] ++ retTrue] }

/-- Tok's final EVM IR: the scheduled program, unchanged. -/
def evm1 : EVM.Program.Program := sched

/-! ## The assembler -/

/-- The big-endian bytes of `v` (at most 32 of them), none for 0. -/
def beBytes (v : Nat) : List Nat := go 32 v []
where go : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, v, acc => if v = 0 then acc else go k (v / 256) (v % 256 :: acc)

/-- The bytes of a push of `v`: `PUSH0` for 0, else `PUSHn` of its big-endian bytes. -/
def pushBytes (v : Nat) : List Nat :=
  let b := beBytes v
  (0x5f + b.length) :: b

/-- The opcode of a stack operation this program uses. -/
def stackByte : EVM.Op → Option Nat
  | .eq => some 0x14 | .gt => some 0x11 | .shr => some 0x1c | .iszero => some 0x15
  | .swap j => some (0x8f + j.val) | .dup j => some (0x7f + j.val) | .pop => some 0x50
  | _ => none

/-- An instruction's bytes, with the block offsets `offs` for its jump targets (`PUSH1` labels). -/
def instrBytes (offs : List Nat) : Instr → Option (List Nat)
  | .op (.stack (.push v)) => some (pushBytes v.toNat)
  | .op (.stack o) => (stackByte o).map ([·])
  | .op .store => some [0x52]
  | .op .load => some [0x51]
  | .effect .callvalue 0 => some [0x34]
  | .effect .calldataload 1 => some [0x35]
  | .effect .caller 0 => some [0x33]
  | .effect .sstore 2 => some [0x55]
  | .effect .keccak256 2 => some [0x20]
  | .jump t => offs[t]?.map fun o => [0x60, o, 0x56]
  | .jumpi t => offs[t]?.map fun o => [0x60, o, 0x57]
  | .ret => some [0xf3]
  | .revert => some [0xfd]
  | _ => none

/-- The targets of block `k`'s jumps, as the assembly walk reads them (`Certify.Stages.jumpTargets`):
every jump of the body, and of the final transfer those that do not fall through. -/
def blockTargets (n k : Nat) (b : List Instr) : List Nat :=
  let nxt := k + 1
  let body (is : List Instr) : List Nat := is.filterMap fun i => match i with
    | .jump t | .jumpi t => some t
    | _ => none
  match b.reverse with
  | .jump z :: .jumpi y :: rest =>
    body rest.reverse ++ (if z == nxt then [y] else if y == nxt then [z] else [z, y])
  | .jump z :: rest => body rest.reverse ++ (if z == nxt && nxt < n then [] else [z])
  | _ => body b

/-- The blocks with a label (a `JUMPDEST`): every block a jump targets. -/
def labelled (p : EVM.Program.Program) : List Nat :=
  p.blocks.zipIdx.flatMap fun (b, k) => blockTargets p.blocks.length k b

/-- A block's bytes: a `JUMPDEST` first when it has a label, then its body, then its final transfer,
as solar's assembler lays it out (and the assembly walk and the loop checker's layout read it): a
final `jumpi y; jump z` drops the jump when `z` is the next block, is turned (`ISZERO; PUSH z;
JUMPI`, falling through to `y`) when `y` is, and is both jumps otherwise; a final `jump z` to the
next block is dropped. -/
def blockBytes (n : Nat) (labels offs : List Nat) (k : Nat) (b : List Instr) : Option (List Nat) := do
  let nxt := k + 1
  let jmp (t op : Nat) : Option (List Nat) := offs[t]?.map fun o => [0x60, o, op]
  let (body, tail) ← match b.reverse with
    | .jump z :: .jumpi y :: rest =>
      if z == nxt then pure (rest.reverse, ← jmp y 0x57)
      else if y == nxt then pure (rest.reverse, 0x15 :: (← jmp z 0x57))
      else pure (rest.reverse, (← jmp y 0x57) ++ (← jmp z 0x56))
    | .jump z :: rest =>
      if z == nxt && nxt < n then pure (rest.reverse, []) else pure (rest.reverse, ← jmp z 0x56)
    | _ => pure (b, [])
  let bs ← body.mapM (instrBytes offs)
  return (if labels.contains k then [0x5b] else []) ++ bs.flatten ++ tail

/-- The block offsets: the running sum of the block sizes, with every label one byte. -/
def offsetsOf (p : EVM.Program.Program) : Option (List Nat) := do
  let labels := labelled p
  let sizes ← p.blocks.zipIdx.mapM fun (b, k) =>
    (blockBytes p.blocks.length labels (List.replicate p.blocks.length 0) k b).map (·.length)
  return (sizes.foldl (fun (acc : List Nat × Nat) s => (acc.1 ++ [acc.2], acc.2 + s)) ([], 0)).1

/-- The program's bytecode: its blocks in order, every jump a `PUSH1` of its target's offset. -/
def assemble (p : EVM.Program.Program) : Option (List Nat) := do
  let offs ← offsetsOf p
  unless offs.all (· < 256) do none
  let bs ← p.blocks.zipIdx.mapM fun (b, k) => blockBytes p.blocks.length (labelled p) offs k b
  return bs.flatten

end

/-- Tok's runtime bytecode: `evm1` assembled. -/
def bytecode : List Nat := (assemble evm1).getD []

#guard (assemble evm1).isSome && bytecode.length < 256


/-! ## The documents of a run -/

/-- A run of Tok: its name, the directory its documents are written to, its spec bundle, the NatSpec
tags of its interface's functions (function, tag), and its succeeds witness. -/
structure RunSpec where
  name : String
  dir : System.FilePath
  bundle : SolidCore.Spec.Bundle
  tags : List (String × String)
  witness : Option Certify.Schema.SucceedsWitness
  /-- The route of its `asm_cert`: `loop` (the loop checker) or `knownContexts` (the checker with known
  contexts). -/
  route : String := "loop"

/-- The flat run: `transfer`'s spec (its `@custom:ensures`), witnessed by `transfer`'s zero call. -/
def flat : RunSpec :=
  { name := "tok_flat", dir := ".lake/build/certify-tests/footprint_run/flat",
    bundle := Certify.Tests.Footprint.flatB, tags := [("transfer", "custom:ensures")],
    witness := some { function := "Tok.transfer", selector := 0xa9059cbb, arity := 2, args := #[⟨0⟩, ⟨0⟩],
                      value := ⟨0⟩ } }

/-- The nested run: `approve`'s spec, with its `@custom:succeeds-if` condition, the non-vacuity
witness. -/
def nested : RunSpec :=
  { name := "tok_nested", dir := ".lake/build/certify-tests/footprint_run/nested",
    bundle := Certify.Tests.Footprint.nestedB,
    tags := [("approve", "custom:ensures"), ("approve", "custom:succeeds-if")], witness := none }

/-- The run over no mapping: `ping`'s spec, with no NatSpec tag and no witness. Only its documents
are written: the control that the caller route and the module plan of a spec over no mapping keep
every caller (Certify/Tests/Footprint/Run/Route.lean). -/
def ping : RunSpec :=
  { name := "tok_ping", dir := ".lake/build/certify-tests/footprint_run/ping",
    bundle := Certify.Tests.Footprint.pingB, tags := [], witness := none }

/-- The flat run through the checker with known contexts: the same program, spec and witness, with
an `asm_cert` of the route `knownContexts` (`ctxAsmCert`) in place of the loop checker's, and the
documents of its refusal controls (`writeControls`). -/
def xk : RunSpec :=
  { flat with name := "tok_xk", dir := ".lake/build/certify-tests/footprint_run/xk", route := "knownContexts" }

/-- The export's namespace of a run. -/
def RunSpec.genNs (r : RunSpec) : String := s!"Certified.{r.name}.gen.Tok"

/-! The `interface` document's body, field for field as `Schema.Form.interface` checks it. -/

structure UintJ where
  bits : Nat
  deriving ToJson
structure WordJ where
  uint : UintJ
  deriving ToJson
structure ParamJ where
  abi_type : String
  name : String
  words : Option (List WordJ)
  deriving ToJson
structure SpanJ where
  column : Nat
  «end» : Nat
  file : String
  line : Nat
  start : Nat
  deriving ToJson
structure TagJ where
  span : SpanJ
  tag : String
  text : String
  deriving ToJson
structure FunctionJ where
  declared_in : String
  inputs : List ParamJ
  kind : String
  mutability : String
  name : String
  natspec : List TagJ
  outputs : List ParamJ
  selector : Nat
  signature : String
  span : SpanJ
  deriving ToJson
structure EventJ where
  signature : String
  topic : Option String
  deriving ToJson
structure ImmutableJ where
  abi_type : String
  id : Nat
  name : String
  deriving ToJson
structure CtorJ where
  inputs : List ParamJ
  natspec : List TagJ
  payable : Bool
  deriving ToJson
structure StorageJ where
  declared_in : String
  name : String
  offset : Nat
  slot : String
  «type» : String
  deriving ToJson
structure InterfaceJ where
  concrete : Bool
  «constructor» : Option CtorJ
  contract : String
  events : List EventJ
  fallback : Option String
  functions : List FunctionJ
  immutables : List ImmutableJ
  linearization : List String
  natspec : List TagJ
  receive : Bool
  storage : List StorageJ
  deriving ToJson

def spanAt (line : Nat) : SpanJ := { column := 3, «end» := 0, file := "Tok.sol", line, start := 0 }
def addressP (n : String) : ParamJ := { abi_type := "address", name := n, words := some [⟨⟨160⟩⟩] }
def uintP (n : String) : ParamJ := { abi_type := "uint256", name := n, words := some [⟨⟨256⟩⟩] }
def boolOut : ParamJ := { abi_type := "bool", name := "", words := none }

/-- The run's `interface`: Tok's three functions, its two mappings, and the run's NatSpec tags. -/
def interfaceOf (r : RunSpec) : InterfaceJ :=
  let tagsOf (f : String) (line : Nat) : List TagJ :=
    (r.tags.filter (·.1 == f)).map fun (_, t) => { span := spanAt line, tag := t, text := "" }
  let fn (name sig : String) (sel line : Nat) (inputs : List ParamJ) : FunctionJ :=
    { declared_in := "Tok", inputs, kind := "function", mutability := "nonpayable", name,
      natspec := tagsOf name line, outputs := [boolOut], selector := sel, signature := sig,
      span := spanAt line }
  { concrete := true, «constructor» := none, contract := "Tok", events := [], fallback := none,
    functions := [fn "transfer" "transfer(address,uint256)" 0xa9059cbb 4 [addressP "to", uintP "value"],
      fn "approve" "approve(address,uint256)" 0x095ea7b3 6 [addressP "spender", uintP "value"],
      fn "ping" "ping()" 0x5c36b186 8 []],
    immutables := [], linearization := ["Tok"], natspec := [], receive := false,
    storage := [{ declared_in := "Tok", name := "balanceOf", offset := 0, slot := "0",
                  «type» := "t_mapping(t_address,t_uint256)" },
                { declared_in := "Tok", name := "allowance", offset := 0, slot := "1",
                  «type» := "t_mapping(t_address,t_mapping(t_address,t_uint256))" }] }

/-- The run's `spec_export`: its bundle, as the export of `Tok`. -/
def specExportOf (r : RunSpec) : Certify.SpecConnect.SpecJson.SpecExportJ :=
  let facts := r.bundle.spec.specs.map fun fs =>
    { name := fs.name, selector := fs.selector,
      slots := if fs.selector == 0xa9059cbb then { flat := [0], nested := [] }
        else if fs.selector == 0x095ea7b3 then { flat := [], nested := [1] } else { flat := [], nested := [] },
      succeeds_if_nonpayable := !fs.succeedsIf.isEmpty,
      env := if fs.selector == 0x5c36b186 then [] else if fs.succeedsIf.isEmpty then [.sender]
        else [.sender, .value], unclassified := [] :
      Certify.SpecConnect.SpecJson.FnFactsJ }
  { manifest := { source := "Tok.sol", sourceSha256 := String.ofList (List.replicate 64 '0'), compiler := "lean",
                  options := [], bytecodeSha256 := Certify.Sha256.hexDigest ⟨(bytecode.map UInt8.ofNat).toArray⟩ },
    contracts := [{ name := "Tok", bundle := r.bundle, facts, ctor_refused := some "Tok has no constructor",
                    ghost_refused := [], ghost_sets := [], ctor_ghost_sets := [], ctor_ghost_sets_declared := false,
                    ctor_export := none }],
    trusted := [], closure := none }

def bytes : ByteArray := ⟨(bytecode.map UInt8.ofNat).toArray⟩

def hexOf (xs : List Nat) : String :=
  String.join (xs.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b)
    if s.length == 1 then "0" ++ s else s)

/-- A stage's document text, as the schema's writer writes it. -/
def stageText (index : Nat) (pass : String) (p : Certify.Data.StageProgram) : String :=
  Certify.Schema.documentText "stage"
    (toJson ({ contract := "Tok", index, pass, program := p } : Certify.Data.Stage))

/-- The stage manifest of a run, with each stage document's SHA-256. -/
def manifest (r : RunSpec) (s0 ss s1 : String) : Certify.Data.StageManifest :=
  { contract := "Tok", ns := r.genNs, sources := [],
    compiler := { version := "lean", commit := none, treeClean := false,
                  binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" },
    arguments := [], evmVersion := "osaka", optimization := "Gas",
    stages := [
      { file := "Stage0.json", sha256 := s0, definition := "stage0", kind := "mir", index := 0,
        pass := "lower-evm-shaped", passRun := 0, previous := none },
      { file := "Sched.json", sha256 := ss, definition := "sched", kind := "sched", index := 0,
        pass := "stack-schedule", passRun := 0, previous := some "Stage0.json" },
      { file := "Evm1.json", sha256 := s1, definition := "evm1", kind := "evm", index := 1,
        pass := "cfg-simplify-early", passRun := 0, previous := some "Sched.json" }],
    bytecode := { hex := hexOf bytecode, sha256 := Certify.Sha256.hexDigest bytes, codeEnd := bytecode.length },
    data := [], immutables := [], remappings := [], sourceClosureSha256 := none }

/-- The final EVM IR's fuel: its blocks, with no call and no loop. -/
def fuel : Nat := Certify.Stages.fuelOf evm1.blocks.length 0 0

/-- The loop checker's certificate for `evm1` and `bytecode` (the Lean inference). -/
def inferred : Except String (String × Certify.Stages.CertData) :=
  (Certify.Stages.inferRoute evm1 bytecode.toArray).mapError (·.message)

/-- The checker's gas at the final EVM IR's fuel. -/
def gasNeed : Except String Nat := do
  let (_, c) ← inferred
  let base : SolidCore.Refinement.Solar.Assemble.Cert :=
    { offsets := c.offsets, needs := c.needs, top := c.top.getD Certify.Stages.dynTop, turned := c.turned,
      costs := c.costs, types := c.types, rets := c.rets, env := c.env, reads := c.reads }
  return SolidCore.Refinement.Solar.AssembleLoop.gasBoundL base fuel

/-- The loop checker's `asm_cert` body with the gas bound `gas`. -/
def asmCert (gas : Nat) (stageSha : String) : Except String Json := do
  let (route, c) ← inferred
  unless route == "L" do throw s!"the inference gives the route {route}, not the loop checker's"
  let body : Certify.Stages.AsmCertJ :=
    { stage := "Evm1.json", stage_sha256 := stageSha, bytecode_sha256 := Certify.Sha256.hexDigest bytes,
      route := "loop",
      cert := { offsets := c.offsets, needs := c.needs, top := toString (c.top.getD Certify.Stages.dynTop),
                turned := c.turned, costs := c.costs, types := c.types, rets := c.rets, env := c.env,
                reads := c.reads, calls := false, creates := false },
      maxs := c.maxs, knowns := none, ctxs := none, frames := none, skipped := [],
      gas_bound := some (toString gas), mem := none }
  return toJson body

/-- The context inference's certificate for `evm1` and `bytecode`, and `inferKnown`'s memory bound and
known constants, as Certify/Tests/Stages/KnownComposed.lean takes them for the route `knownContexts`. -/
def ctxInferred : Except String (Certify.Stages.CtxCertData × Certify.Stages.CertData) := do
  let c ← (Certify.Stages.inferCtx evm1 bytecode.toArray).mapError (·.message)
  let k ← (Certify.Stages.inferKnown evm1 bytecode.toArray).mapError (·.message)
  return (c, k)

/-- `inferKnown`'s memory bound. -/
def ctxTop : Except String Nat := do
  let (_, k) ← ctxInferred
  return k.top.getD Certify.Stages.dynTop

/-- The checker with known contexts' gas at the final EVM IR's fuel: `gasBoundL` of the base of the
certificate with contexts. -/
def ctxGasNeed : Except String Nat := do
  let (c, _) ← ctxInferred
  let base : SolidCore.Refinement.Solar.Assemble.Cert :=
    { offsets := c.offsets, needs := [], top := ← ctxTop, turned := c.turned, costs := c.costs,
      rets := c.rets, env := c.env, reads := c.reads }
  return SolidCore.Refinement.Solar.AssembleLoop.gasBoundL base fuel

/-- The gas bound of the run with known contexts: the checker with known contexts' gas at the final
EVM IR's fuel, exactly. -/
def xkGas : Except String Nat := ctxGasNeed

/-- An `asm_cert` body with contexts (`ctxInferred`) of the route `route` (`knownContexts`,
`runContexts` or `boundedMemory`), with the memory bound `top`, the gas bound `gas` and the memory
bound `mem`, every field written; the known constants for every route but `runContexts`. -/
def ctxAsmCert (route : String) (top : Nat) (gas : Option Nat)
    (mem : Option Certify.Stages.MemBound.MemBoundDoc) (stageSha : String) : Except String Json := do
  let (c, k) ← ctxInferred
  let n := c.ctxs.length
  let knowns := if route == "runContexts" then none else k.knowns.map (·.map (·.map (·.map toString)))
  let body : Certify.Stages.AsmCertJ :=
    { stage := "Evm1.json", stage_sha256 := stageSha, bytecode_sha256 := Certify.Sha256.hexDigest bytes,
      route,
      cert := { offsets := c.offsets, needs := List.replicate n 0, top := toString top, turned := c.turned,
                costs := c.costs, types := List.replicate n [], rets := c.rets, env := c.env, reads := c.reads,
                calls := c.calls, creates := false },
      maxs := Certify.Stages.ctxMaxs c.ctxs, knowns,
      ctxs := some (c.ctxs.map (·.map fun x =>
        { need := x.need, max := x.max, types := x.types, labs := x.labs, succ := x.succ, rets := x.rets })),
      frames := none, skipped := [], gas_bound := gas.map toString, mem }
  return toJson body

/-- The `asm_cert` body of the run `r`: the loop checker's at its gas, or the checker with known
contexts' at `xkGas`. -/
def asmCertOf (r : RunSpec) (stageSha : String) : Except String Json := do
  if r.route == "knownContexts" then ctxAsmCert "knownContexts" (← ctxTop) (some (← xkGas)) none stageSha
  else asmCert (← gasNeed) stageSha

/-- A document's text at version 2.5, the version an `asm_cert` with its `mem` field is read at. -/
def text25 (kind : String) (body : Json) : String :=
  "{\n  \"schema\": " ++ Certify.Schema.quoteJson Certify.Schema.schemaId ++
    ",\n  \"version\": \"2.5\",\n  \"kind\": " ++ Certify.Schema.quoteJson kind ++ ",\n  \"body\": " ++
    Certify.Schema.canonical body 1 ++ "\n}\n"

/-- Writes `text` to `dir / file` and returns its SHA-256. -/
def put (dir : System.FilePath) (file text : String) : IO String := do
  IO.FS.writeFile (dir / file) text
  return Certify.Sha256.hexDigest text.toUTF8

/-- The `certify_request` text of the run `r` naming its stage manifest, interface and spec export
(their SHA-256 `m`, `iface` and `sp`) and the `asm_cert` at `asmPath` (its SHA-256 `a`). -/
def requestText (r : RunSpec) (m iface sp asmPath a : String) : String :=
  let req : Certify.Schema.CertifyRequest :=
    { name := r.name, contract := "Tok", module := s!"Certified.{r.name}", tier := .certified,
      source := { path := "gen/Tok/stages.json", sha256 := m },
      documents := #[{ kind := "stage_manifest", path := "gen/Tok/stages.json", sha256 := m },
        { kind := "interface", path := "interface.json", sha256 := iface },
        { kind := "asm_cert", path := asmPath, sha256 := a },
        { kind := "spec_export", path := "spec.json", sha256 := sp }],
      constructorArgs := #[], lean := { heartbeats := 4000000, maxRecDepth := some 512 },
      report := "report.json", succeedsWitness := r.witness }
  Certify.Schema.documentText "certify_request" (toJson req)

/-- The refusal controls of the run with known contexts: each a request naming the run's documents
with another `asm_cert` (Certify/Tests/Footprint/Run/Xk/Refuse.lean):

* `request_low.json`: the `knownContexts` certificate with the memory bound 0, below the 64 bytes the
  program hashes, which `checkXK` refuses (the kernel's evaluation of `check_ok` is false);
* `request_gas_low.json`: the certificate with its gas bound one below the checker's gas;
* `request_run.json`: the route `runContexts` (no gas bound);
* `request_mem.json`: the route `boundedMemory` (each call's own gas, under a per-call premise). -/
def writeControls (r : RunSpec) (m iface sp s1 : String) : IO Unit := do
  let top ← IO.ofExcept ctxTop
  let need ← IO.ofExcept ctxGasNeed
  let gas ← IO.ofExcept xkGas
  let mem : Certify.Stages.MemBound.MemBoundDoc :=
    { slots := ["0"], decode := "solidityBytes", base := toString top, per_word := "1", blocks := [0],
      fuel := { entry := "1", body := "1", exit := "1" } }
  let controls : List (String × Except String Json) :=
    [("low", ctxAsmCert "knownContexts" 0 (some gas) none s1),
     ("gas_low", ctxAsmCert "knownContexts" top (some (need - 1)) none s1),
     ("run", ctxAsmCert "runContexts" top none none s1),
     ("mem", ctxAsmCert "boundedMemory" top none (some mem) s1)]
  for (file, body) in controls do
    let a ← put r.dir s!"asm_cert_{file}.json" (text25 "asm_cert" (← IO.ofExcept body))
    discard <| put r.dir s!"request_{file}.json" (requestText r m iface sp s!"asm_cert_{file}.json" a)

/-- Writes every document of the run `r`: the stages and the stage manifest (under `gen/Tok/`, the
export's module path, as a driver's run keeps them), the interface, the certificate, the spec export
and the request. -/
def writeRun (r : RunSpec) : IO Unit := do
  let gen := r.dir / "gen" / "Tok"
  IO.FS.createDirAll gen
  let s0 ← put gen "Stage0.json" (stageText 0 "lower-evm-shaped" (.mir stage0))
  let ss ← put gen "Sched.json" (stageText 0 "stack-schedule" (.sched sched))
  let s1 ← put gen "Evm1.json" (stageText 1 "cfg-simplify-early" (.evm evm1))
  let m ← put gen "stages.json" (Certify.Schema.documentText "stage_manifest" (toJson (manifest r s0 ss s1)))
  let iface ← put r.dir "interface.json" (Certify.Schema.documentText "interface" (toJson (interfaceOf r)))
  let a ← put r.dir "asm_cert.json" (text25 "asm_cert" (← IO.ofExcept (asmCertOf r s1)))
  let sp ← put r.dir "spec.json" (Certify.Schema.documentText "spec_export" (toJson (specExportOf r)))
  discard <| put r.dir "request.json" (requestText r m iface sp "asm_cert.json" a)
  if r.route == "knownContexts" then writeControls r m iface sp s1

/-- Writes the four runs' documents. -/
def writeDocs : IO Unit := do
  writeRun flat
  writeRun nested
  writeRun ping
  writeRun xk

#eval writeDocs

end Certify.Tests.Footprint.Run
