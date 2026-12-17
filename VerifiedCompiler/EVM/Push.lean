import SolarTV.EVMIR.State.Interpreter
import SolarTV.MIR.State.Interpreter
import SolarTV.State.MemoryLaws
import SolarTV.Keccak
import Std.Data.HashMap

set_option Elab.async false

section

/-! Big-endian minimal PUSH0..PUSH32 payloads, proved against the decoder. -/
namespace Compact
open SolarTV SolarTV.EVM.State EvmRules
set_option maxRecDepth 9000
set_option maxHeartbeats 3700000

def putByte (x : Word) (b : Byte) : Word := (x <<< 8) ||| b.setWidth 256

theorem snocWord (x : Word) : putByte (x >>> 8) (x.setWidth 8) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases lt : i < 8
  · simp [putByte,hi,lt]
  · have e : 8 + (i-8) = i := by omega
    simp [putByte,hi,lt,e]

def digits : Nat → Word → List Byte
  | 0,_ => []
  | n+1,x => if x = 0 then [] else digits n (x >>> 8) ++ [x.setWidth 8]

theorem bounded (n : Nat) (x : Word) : (digits n x).length ≤ n := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits]
    split
    · simp
    simpa using ih (x >>> 8)

theorem decode (n : Nat) (x : Word) (bound : x.toNat < 256^n) :
    (digits n x).foldl putByte 0 = x := by
  induction n generalizing x with
  | zero =>
    have e : x = 0 := BitVec.eq_of_toNat_eq (by simp at bound; exact bound)
    rw [e];rfl
  | succ n ih =>
    rw [digits]
    split
    · subst x; rfl
    have h : (x >>> 8).toNat < 256^n := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      rw [Nat.pow_succ] at bound
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2 bound
    rw [List.foldl_append,ih _ h]
    exact snocWord x

def data (x : Word) : List Byte := digits 32 x

theorem decoded (x : Word) : (data x).foldl putByte 0 = x := by
  exact decode 32 x x.isLt

theorem short (x : Word) : (data x).length ≤ 32 := bounded _ _

theorem empty (x : Word) : data x = [] ↔ x = 0 := by
  constructor
  · intro h
    have t := decoded x
    rw [h] at t
    exact t.symm
  · rintro rfl; rfl

theorem inside (pre xs post : List Byte) :
    readBytes (pre ++ xs ++ post) pre.length xs.length = xs := by
  apply List.ext_getElem
  · simp [readBytes]
  intro i _ hi
  simp [readBytes,List.append_assoc,List.getElem?_append_right (by omega :
    pre.length ≤ pre.length + i),List.getElem?_append_left hi,hi]

def opPush (n : Nat) : Byte := BitVec.ofNat 8 (0x5f + n)
def emit (x : Word) : List Byte := opPush (data x).length :: data x

theorem opByte (n : Nat) (h : n ≤ 32) : (opPush n).toNat = 0x5f+n :=
  Nat.mod_eq_of_lt (by omega)

theorem load (pre post : List Byte) (x : Word) :
    pushValue (pre ++ emit x ++ post) pre.length (data x).length = x := by
  unfold pushValue emit
  let prefixBytes := pre ++ [opPush (data x).length]
  have h := inside prefixBytes (data x) post
  simp only [prefixBytes,List.length_append,List.length_cons,List.length_nil,
    List.append_assoc,List.cons_append,List.nil_append] at h
  rw [List.append_assoc]
  simp only [List.cons_append]
  rw [h]; exact decoded _

end Compact

end

section

namespace SolarTV.EVM.State
open EvmRules
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def fetched (cfg : Config) (world : Journal) (frame : Frame) (op : Byte) (info : Opcode) : Action :=
  let opcode := op.toNat
  if !info.available then stepFailed world
  -- Amsterdam's environment/memory fragment is admitted independently of the
  -- two-resource gas model. Account, storage and call operations remain errors.
  else if cfg.fork.atLeast .amsterdam &&
      ([0x31,0x3b,0x3c,0x3f,0x47,0x54,0x55,0x5c,0x5d,0xf0,0xf1,0xf2,0xf4,0xf5,0xfa,0xff].contains opcode ||
        (0xa0 ≤ opcode && opcode ≤ 0xa4)) then
    .error "Amsterdam state/account/call gas is not modeled"
  else if frame.stack.length < info.inputs || frame.stack.length - info.inputs + info.outputs > 1024 then
    stepFailed world
  else if let some op := pureOp opcode then
    let dynamic := if opcode = 0x0a then
      info.dynamic * ((256 - (frame.stack[1]?.getD 0).clz.toNat + 7) / 8) else 0
    if frame.gas < info.base + dynamic then stepExhausted world else
    match EVM.step ⟨BitVec.ofNat 256 frame.environment.input.length,
        BitVec.ofNat 256 frame.returnData.length⟩ op frame.stack with
    | none => stepFailed world
    | some stack => next world {frame with gas := frame.gas - info.base - dynamic} stack
  else if 0x60 ≤ opcode ∧ opcode ≤ 0x7f then
    if frame.gas < info.base then stepExhausted world else
      .ok (.next world {frame with
        pc := frame.pc + 1 + (opcode - 0x5f)
        stack := pushValue frame.code frame.pc (opcode - 0x5f) :: frame.stack
        gas := frame.gas - info.base})
  else if 0x80 ≤ opcode ∧ opcode ≤ 0x9f then
    let op := if opcode < 0x90 then EVM.Op.dup ⟨opcode - 0x80, by omega⟩
      else EVM.Op.swap ⟨opcode - 0x90, by omega⟩
    if frame.gas < info.base then stepExhausted world else
      match EVM.step ⟨0, 0⟩ op frame.stack with
      | none => stepFailed world
      | some stack => next world {frame with gas := frame.gas - info.base} stack
  else
    let values := frame.stack.take info.inputs
    let rest := frame.stack.drop info.inputs
    let a := values[0]?.getD 0
    let b := values[1]?.getD 0
    let c := values[2]?.getD 0
    match opcode with
    | 0x00 => .ok (.done ⟨.success, [], world, frame.gas, 0⟩)
    | 0xfe => stepFailed world
    | 0x40 | 0x41 | 0x42 | 0x43 | 0x44 | 0x45 | 0x46 | 0x48 | 0x49 | 0x4a | 0x4b =>
      if frame.gas < info.base then stepExhausted world
      else next world {frame with gas := frame.gas - info.base}
        (environmentValue cfg opcode a :: rest)
    | 0x20 => withMemory world frame (info.base + info.dynamic * ((b.toNat + 31) / 32)) a.toNat b.toNat fun frame =>
          next world frame (Keccak.hash (readBytes frame.memory a.toNat b.toNat) :: rest)
    | 0x30 | 0x32 | 0x33 | 0x34 | 0x36 | 0x38 | 0x3a | 0x3d | 0x47 | 0x58 | 0x59 | 0x5a | 0x5f =>
      if frame.gas < info.base then stepExhausted world else
        let value := match opcode with
          | 0x30 => frame.environment.address.setWidth 256
          | 0x32 => frame.environment.origin.setWidth 256
          | 0x33 => frame.environment.caller.setWidth 256
          | 0x34 => frame.environment.value
          | 0x36 => BitVec.ofNat 256 frame.environment.input.length
          | 0x38 => BitVec.ofNat 256 frame.code.length
          | 0x3a => frame.environment.gasPrice
          | 0x3d => BitVec.ofNat 256 frame.returnData.length
          | 0x47 => (account world frame.environment.address).balance
          | 0x58 => BitVec.ofNat 256 frame.pc
          | 0x59 => BitVec.ofNat 256 frame.memory.length
          | 0x5a => BitVec.ofNat 256 (frame.gas - info.base)
          | _ => 0
        next world {frame with gas := frame.gas - info.base} (value :: rest)
    | 0x31 | 0x3b | 0x3f =>
      let address := a.setWidth 160
      if opcode != 0x31 && cfg.unknownCode == some address then
        .error "MIR root runtime code is unknown" else
      let charge := if cfg.fork.atLeast .berlin && world.warmAddresses.contains address then 100 else info.base
      if frame.gas < charge then stepExhausted world else
        let value := if opcode = 0x31 then (account world address).balance
          else if opcode = 0x3b then BitVec.ofNat 256 (account world address).code.length
          else if world.accounts.any (fun a => a.address == address) then Keccak.hash (account world address).code else 0
        next (warmAddress world address) {frame with gas := frame.gas - charge} (value :: rest)
    | 0x35 =>
      if frame.gas < info.base then stepExhausted world
      else next world {frame with gas := frame.gas - info.base}
        (readWord frame.environment.input a.toNat :: rest)
    | 0x3c =>
      let owner := a.setWidth 160
      if cfg.unknownCode == some owner then .error "MIR root runtime code is unknown" else
      let count := (values[3]?.getD 0).toNat
      let base := if cfg.fork.atLeast .berlin && world.warmAddresses.contains owner then 100 else info.base
      -- The EXTCODE gas class reflects account access; copying also pays the
      -- same per-word price as CALLDATACOPY (Yellow Paper W_copy).
      let copyWord := (available cfg 0x37).dynamic
      withMemory world frame (base + copyWord * ((count+31)/32)) b.toNat count fun frame =>
        let bytes := readBytes (account world owner).code c.toNat count
        next (warmAddress world owner) {frame with memory := writeBytes frame.memory b.toNat bytes} rest
    | 0x37 | 0x39 | 0x3e =>
      if opcode = 0x3e && b.toNat + c.toNat > frame.returnData.length then stepFailed world
      else withMemory world frame (info.base + info.dynamic * ((c.toNat + 31) / 32)) a.toNat c.toNat fun frame =>
        let source := if opcode = 0x37 then frame.environment.input
          else if opcode = 0x39 then frame.code else frame.returnData
        let memory := writeBytes frame.memory a.toNat (readBytes source b.toNat c.toNat)
        next world {frame with memory} rest
    | 0x50 =>
      if frame.gas < info.base then stepExhausted world
      else next world {frame with gas := frame.gas - info.base} rest
    | 0x51 | 0x52 | 0x53 => withMemory world frame info.base a.toNat (if opcode = 0x53 then 1 else 32) fun frame =>
      if opcode = 0x51 then next world frame (readWord frame.memory a.toNat :: rest)
      else
        let bytes := if opcode = 0x53 then [b.setWidth 8] else wordBytes b
        next world {frame with memory := writeBytes frame.memory a.toNat bytes} rest
    | 0x54 | 0x55 | 0x5c | 0x5d =>
      let owner := frame.environment.address
      let old := account world owner
      let transient := opcode = 0x5c || opcode = 0x5d
      let store := opcode = 0x55 || opcode = 0x5d
      let current := slotsRead (if transient then old.transient else old.storage) a
      let original := slotsRead ((world.original.find? (fun x => x.address == owner)).getD {address := owner}).storage a
      let price := if transient then Storage.Price.mk 100 0
        else if store then Storage.writePrice cfg.fork (world.warmSlots.contains (owner, a)) original current b
        else Storage.Price.mk (Storage.readPrice cfg.fork (world.warmSlots.contains (owner, a))) 0
      if store && frame.environment.isStatic then stepFailed world
      else if opcode = 0x55 && cfg.fork.atLeast .istanbul && frame.gas ≤ 2300 then stepExhausted world
      else if frame.gas < price.gas then stepExhausted world else
        let world := if transient then world else warmSlot world owner a
        let world := if !store then world else
          putAccount {world with refund := world.refund + price.refund}
            (if transient then {old with transient := slotsWrite old.transient a b}
             else {old with storage := slotsWrite old.storage a b})
        next world {frame with gas := frame.gas - price.gas} (if store then rest else current :: rest)
    | 0x56 | 0x57 =>
      if frame.gas < info.base then stepExhausted world
      else if opcode = 0x57 && b == 0 then next world {frame with gas := frame.gas - info.base} rest
      else if !validJump frame.code a then stepFailed world
      else .ok (.next world {frame with stack := rest, pc := a.toNat, gas := frame.gas - info.base})
    | 0x5b =>
      if frame.gas < info.base then stepExhausted world
      else next world {frame with gas := frame.gas - info.base} rest
    | 0x5e =>
      let charge := info.base + info.dynamic * ((c.toNat + 31) / 32)
      let sourceGrowth := memoryCost (max (requiredWords frame.memory b.toNat c.toNat)
        (requiredWords frame.memory a.toNat c.toNat)) - memoryCost (requiredWords frame.memory a.toNat c.toNat)
      withMemory world frame (charge + sourceGrowth) a.toNat c.toNat fun frame => do
        let memory ← expand frame.memory b.toNat c.toNat
        let bytes := readBytes memory b.toNat c.toNat
        next world {frame with memory := writeBytes memory a.toNat bytes} rest
    | 0xf3 | 0xfd => withMemory world frame info.base a.toNat b.toNat fun frame =>
      .ok (.done ⟨if opcode = 0xfd then .reverted else .success,
        readBytes frame.memory a.toNat b.toNat, world, frame.gas, 0⟩)
    | 0xf1 | 0xf2 | 0xf4 | 0xfa =>
      let kind := if opcode = 0xf1 then Calls.Kind.call else if opcode = 0xf2 then .callcode
        else if opcode = 0xf4 then .delegatecall else .staticcall
      let explicitValue := opcode = 0xf1 || opcode = 0xf2
      let value := if explicitValue then c else 0
      let inputOffset := (values[if explicitValue then 3 else 2]?.getD 0).toNat
      let inputSize := (values[if explicitValue then 4 else 3]?.getD 0).toNat
      let outOffset := (values[if explicitValue then 5 else 4]?.getD 0).toNat
      let outSize := (values[if explicitValue then 6 else 5]?.getD 0).toNat
      let destination := b.setWidth 160
      let base := if cfg.fork.atLeast .berlin && world.warmAddresses.contains destination then 100 else info.base
      let valueCharge := if explicitValue && value != 0 then 9000 else 0
      let newAccount := if kind == .call && dead world destination &&
          (!cfg.fork.atLeast .spuriousDragon || value != 0) then 25000 else 0
      let (code, resolution, entered) := executionCode cfg.fork world destination
      if cfg.unknownCode == some code.address then .error "MIR root runtime code is unknown" else
      if frame.environment.isStatic && kind == .call && value != 0 then stepFailed world else
        withMemory world frame (base + valueCharge + newAccount + resolution) inputOffset inputSize fun frame =>
          withMemory world frame 0 outOffset outSize fun frame =>
            .ok (.call ⟨kind, destination, value, readBytes frame.memory inputOffset inputSize⟩
              outOffset outSize a.toNat code entered {frame with stack := rest, pc := frame.pc + 1})
    | 0xf0 | 0xf5 =>
      let size := c.toNat
      if frame.environment.isStatic then stepFailed world
      else if cfg.fork.atLeast .shanghai && size > 49152 then stepExhausted world
      else
        let perWord := (if cfg.fork.atLeast .shanghai then 2 else 0) + if opcode = 0xf5 then 6 else 0
        withMemory world frame (info.base + perWord * ((size + 31) / 32)) b.toNat size fun frame =>
          .ok (.create (if opcode = 0xf5 then some (values[3]?.getD 0) else none) a
            (readBytes frame.memory b.toNat size) world {frame with stack := rest, pc := frame.pc + 1})
    | 0xff =>
      let beneficiary := a.setWidth 160
      let charge := destructionPrice cfg.fork world frame.environment.address beneficiary
      if frame.environment.isStatic then stepFailed world
      else if frame.gas < charge then stepExhausted world
      else .ok (.done ⟨.success, [], destroy cfg.fork world frame.environment.address beneficiary,
        frame.gas - charge, 0⟩)
    | opcode =>
      if 0xa0 ≤ opcode ∧ opcode ≤ 0xa4 then
        if frame.environment.isStatic then stepFailed world else
          withMemory world frame (info.base + info.dynamic * b.toNat) a.toNat b.toNat fun frame =>
            let log := World.Log.mk frame.environment.address (values.drop 2) (readBytes frame.memory a.toNat b.toNat)
            next {world with logs := world.logs ++ [log]} frame rest
      else .error s!"unmodeled world opcode {opcode}"

theorem onByte (cfg : Config) (world : Journal) (frame : Frame) :
    instruction cfg world frame =
      if frame.pc ≥ frame.code.length then .ok (.done ⟨.success, [], world, frame.gas, 0⟩)
      else
        let b := frame.code[frame.pc]?.getD 0
        fetched cfg world frame b (available cfg b.toNat) := by rfl
end SolarTV.EVM.State

end

section

namespace SolarTV.EVM.State
open EvmRules
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

def other (cfg : Config) (world : Journal) (frame : Frame) (op : Byte) (info : Opcode) : Action :=
  let opcode := op.toNat
  if 0x80 ≤ opcode ∧ opcode ≤ 0x9f then
    let op := if opcode < 0x90 then EVM.Op.dup ⟨opcode - 0x80, by omega⟩
      else EVM.Op.swap ⟨opcode - 0x90, by omega⟩
    if frame.gas < info.base then stepExhausted world else
      match EVM.step ⟨0, 0⟩ op frame.stack with
      | none => stepFailed world
      | some stack => next world {frame with gas := frame.gas - info.base} stack
  else
    let values := frame.stack.take info.inputs
    let rest := frame.stack.drop info.inputs
    let a := values[0]?.getD 0
    let b := values[1]?.getD 0
    let c := values[2]?.getD 0
    match opcode with
    | 0x00 => .ok (.done ⟨.success, [], world, frame.gas, 0⟩)
    | 0xfe => stepFailed world
    | 0x40 | 0x41 | 0x42 | 0x43 | 0x44 | 0x45 | 0x46 | 0x48 | 0x49 | 0x4a | 0x4b =>
      if frame.gas < info.base then stepExhausted world
      else next world {frame with gas := frame.gas - info.base}
        (environmentValue cfg opcode a :: rest)
    | 0x20 => withMemory world frame (info.base + info.dynamic * ((b.toNat + 31) / 32)) a.toNat b.toNat fun frame =>
          next world frame (Keccak.hash (readBytes frame.memory a.toNat b.toNat) :: rest)
    | 0x30 | 0x32 | 0x33 | 0x34 | 0x36 | 0x38 | 0x3a | 0x3d | 0x47 | 0x58 | 0x59 | 0x5a | 0x5f =>
      if frame.gas < info.base then stepExhausted world else
        let value := match opcode with
          | 0x30 => frame.environment.address.setWidth 256
          | 0x32 => frame.environment.origin.setWidth 256
          | 0x33 => frame.environment.caller.setWidth 256
          | 0x34 => frame.environment.value
          | 0x36 => BitVec.ofNat 256 frame.environment.input.length
          | 0x38 => BitVec.ofNat 256 frame.code.length
          | 0x3a => frame.environment.gasPrice
          | 0x3d => BitVec.ofNat 256 frame.returnData.length
          | 0x47 => (account world frame.environment.address).balance
          | 0x58 => BitVec.ofNat 256 frame.pc
          | 0x59 => BitVec.ofNat 256 frame.memory.length
          | 0x5a => BitVec.ofNat 256 (frame.gas - info.base)
          | _ => 0
        next world {frame with gas := frame.gas - info.base} (value :: rest)
    | 0x31 | 0x3b | 0x3f =>
      let address := a.setWidth 160
      if opcode != 0x31 && cfg.unknownCode == some address then
        .error "MIR root runtime code is unknown" else
      let charge := if cfg.fork.atLeast .berlin && world.warmAddresses.contains address then 100 else info.base
      if frame.gas < charge then stepExhausted world else
        let value := if opcode = 0x31 then (account world address).balance
          else if opcode = 0x3b then BitVec.ofNat 256 (account world address).code.length
          else if world.accounts.any (fun a => a.address == address) then Keccak.hash (account world address).code else 0
        next (warmAddress world address) {frame with gas := frame.gas - charge} (value :: rest)
    | 0x35 =>
      if frame.gas < info.base then stepExhausted world
      else next world {frame with gas := frame.gas - info.base}
        (readWord frame.environment.input a.toNat :: rest)
    | 0x3c =>
      let owner := a.setWidth 160
      if cfg.unknownCode == some owner then .error "MIR root runtime code is unknown" else
      let count := (values[3]?.getD 0).toNat
      let base := if cfg.fork.atLeast .berlin && world.warmAddresses.contains owner then 100 else info.base
      -- The EXTCODE gas class reflects account access; copying also pays the
      -- same per-word price as CALLDATACOPY (Yellow Paper W_copy).
      let copyWord := (available cfg 0x37).dynamic
      withMemory world frame (base + copyWord * ((count+31)/32)) b.toNat count fun frame =>
        let bytes := readBytes (account world owner).code c.toNat count
        next (warmAddress world owner) {frame with memory := writeBytes frame.memory b.toNat bytes} rest
    | 0x37 | 0x39 | 0x3e =>
      if opcode = 0x3e && b.toNat + c.toNat > frame.returnData.length then stepFailed world
      else withMemory world frame (info.base + info.dynamic * ((c.toNat + 31) / 32)) a.toNat c.toNat fun frame =>
        let source := if opcode = 0x37 then frame.environment.input
          else if opcode = 0x39 then frame.code else frame.returnData
        let memory := writeBytes frame.memory a.toNat (readBytes source b.toNat c.toNat)
        next world {frame with memory} rest
    | 0x50 =>
      if frame.gas < info.base then stepExhausted world
      else next world {frame with gas := frame.gas - info.base} rest
    | 0x51 | 0x52 | 0x53 => withMemory world frame info.base a.toNat (if opcode = 0x53 then 1 else 32) fun frame =>
      if opcode = 0x51 then next world frame (readWord frame.memory a.toNat :: rest)
      else
        let bytes := if opcode = 0x53 then [b.setWidth 8] else wordBytes b
        next world {frame with memory := writeBytes frame.memory a.toNat bytes} rest
    | 0x54 | 0x55 | 0x5c | 0x5d =>
      let owner := frame.environment.address
      let old := account world owner
      let transient := opcode = 0x5c || opcode = 0x5d
      let store := opcode = 0x55 || opcode = 0x5d
      let current := slotsRead (if transient then old.transient else old.storage) a
      let original := slotsRead ((world.original.find? (fun x => x.address == owner)).getD {address := owner}).storage a
      let price := if transient then Storage.Price.mk 100 0
        else if store then Storage.writePrice cfg.fork (world.warmSlots.contains (owner, a)) original current b
        else Storage.Price.mk (Storage.readPrice cfg.fork (world.warmSlots.contains (owner, a))) 0
      if store && frame.environment.isStatic then stepFailed world
      else if opcode = 0x55 && cfg.fork.atLeast .istanbul && frame.gas ≤ 2300 then stepExhausted world
      else if frame.gas < price.gas then stepExhausted world else
        let world := if transient then world else warmSlot world owner a
        let world := if !store then world else
          putAccount {world with refund := world.refund + price.refund}
            (if transient then {old with transient := slotsWrite old.transient a b}
             else {old with storage := slotsWrite old.storage a b})
        next world {frame with gas := frame.gas - price.gas} (if store then rest else current :: rest)
    | 0x56 | 0x57 =>
      if frame.gas < info.base then stepExhausted world
      else if opcode = 0x57 && b == 0 then next world {frame with gas := frame.gas - info.base} rest
      else if !validJump frame.code a then stepFailed world
      else .ok (.next world {frame with stack := rest, pc := a.toNat, gas := frame.gas - info.base})
    | 0x5b =>
      if frame.gas < info.base then stepExhausted world
      else next world {frame with gas := frame.gas - info.base} rest
    | 0x5e =>
      let charge := info.base + info.dynamic * ((c.toNat + 31) / 32)
      let sourceGrowth := memoryCost (max (requiredWords frame.memory b.toNat c.toNat)
        (requiredWords frame.memory a.toNat c.toNat)) - memoryCost (requiredWords frame.memory a.toNat c.toNat)
      withMemory world frame (charge + sourceGrowth) a.toNat c.toNat fun frame => do
        let memory ← expand frame.memory b.toNat c.toNat
        let bytes := readBytes memory b.toNat c.toNat
        next world {frame with memory := writeBytes memory a.toNat bytes} rest
    | 0xf3 | 0xfd => withMemory world frame info.base a.toNat b.toNat fun frame =>
      .ok (.done ⟨if opcode = 0xfd then .reverted else .success,
        readBytes frame.memory a.toNat b.toNat, world, frame.gas, 0⟩)
    | 0xf1 | 0xf2 | 0xf4 | 0xfa =>
      let kind := if opcode = 0xf1 then Calls.Kind.call else if opcode = 0xf2 then .callcode
        else if opcode = 0xf4 then .delegatecall else .staticcall
      let explicitValue := opcode = 0xf1 || opcode = 0xf2
      let value := if explicitValue then c else 0
      let inputOffset := (values[if explicitValue then 3 else 2]?.getD 0).toNat
      let inputSize := (values[if explicitValue then 4 else 3]?.getD 0).toNat
      let outOffset := (values[if explicitValue then 5 else 4]?.getD 0).toNat
      let outSize := (values[if explicitValue then 6 else 5]?.getD 0).toNat
      let destination := b.setWidth 160
      let base := if cfg.fork.atLeast .berlin && world.warmAddresses.contains destination then 100 else info.base
      let valueCharge := if explicitValue && value != 0 then 9000 else 0
      let newAccount := if kind == .call && dead world destination &&
          (!cfg.fork.atLeast .spuriousDragon || value != 0) then 25000 else 0
      let (code, resolution, entered) := executionCode cfg.fork world destination
      if cfg.unknownCode == some code.address then .error "MIR root runtime code is unknown" else
      if frame.environment.isStatic && kind == .call && value != 0 then stepFailed world else
        withMemory world frame (base + valueCharge + newAccount + resolution) inputOffset inputSize fun frame =>
          withMemory world frame 0 outOffset outSize fun frame =>
            .ok (.call ⟨kind, destination, value, readBytes frame.memory inputOffset inputSize⟩
              outOffset outSize a.toNat code entered {frame with stack := rest, pc := frame.pc + 1})
    | 0xf0 | 0xf5 =>
      let size := c.toNat
      if frame.environment.isStatic then stepFailed world
      else if cfg.fork.atLeast .shanghai && size > 49152 then stepExhausted world
      else
        let perWord := (if cfg.fork.atLeast .shanghai then 2 else 0) + if opcode = 0xf5 then 6 else 0
        withMemory world frame (info.base + perWord * ((size + 31) / 32)) b.toNat size fun frame =>
          .ok (.create (if opcode = 0xf5 then some (values[3]?.getD 0) else none) a
            (readBytes frame.memory b.toNat size) world {frame with stack := rest, pc := frame.pc + 1})
    | 0xff =>
      let beneficiary := a.setWidth 160
      let charge := destructionPrice cfg.fork world frame.environment.address beneficiary
      if frame.environment.isStatic then stepFailed world
      else if frame.gas < charge then stepExhausted world
      else .ok (.done ⟨.success, [], destroy cfg.fork world frame.environment.address beneficiary,
        frame.gas - charge, 0⟩)
    | opcode =>
      if 0xa0 ≤ opcode ∧ opcode ≤ 0xa4 then
        if frame.environment.isStatic then stepFailed world else
          withMemory world frame (info.base + info.dynamic * b.toNat) a.toNat b.toNat fun frame =>
            let log := World.Log.mk frame.environment.address (values.drop 2) (readBytes frame.memory a.toNat b.toNat)
            next {world with logs := world.logs ++ [log]} frame rest
      else .error s!"unmodeled world opcode {opcode}"

def decodeHead (cfg : Config) (world : Journal) (frame : Frame) (op : Byte) (info : Opcode) : Action :=
  let opcode := op.toNat
  if let some op := pureOp opcode then
    let dynamic := if opcode = 0x0a then
      info.dynamic * ((256 - (frame.stack[1]?.getD 0).clz.toNat + 7) / 8) else 0
    if frame.gas < info.base + dynamic then stepExhausted world else
    match EVM.step ⟨BitVec.ofNat 256 frame.environment.input.length,
        BitVec.ofNat 256 frame.returnData.length⟩ op frame.stack with
    | none => stepFailed world
    | some stack => next world {frame with gas := frame.gas - info.base - dynamic} stack
  else if 0x60 ≤ opcode ∧ opcode ≤ 0x7f then
    if frame.gas < info.base then stepExhausted world else
      .ok (.next world {frame with
        pc := frame.pc + 1 + (opcode - 0x5f)
        stack := pushValue frame.code frame.pc (opcode - 0x5f) :: frame.stack
        gas := frame.gas - info.base})
  else other cfg world frame op info

theorem splitDecoder (cfg : Config) (world : Journal) (frame : Frame) (op : Byte) (info : Opcode) :
    fetched cfg world frame op info = (
  let opcode := op.toNat
  if !info.available then stepFailed world
  -- Amsterdam's environment/memory fragment is admitted independently of the
  -- two-resource gas model. Account, storage and call operations remain errors.
  else if cfg.fork.atLeast .amsterdam &&
      ([0x31,0x3b,0x3c,0x3f,0x47,0x54,0x55,0x5c,0x5d,0xf0,0xf1,0xf2,0xf4,0xf5,0xfa,0xff].contains opcode ||
        (0xa0 ≤ opcode && opcode ≤ 0xa4)) then
    .error "Amsterdam state/account/call gas is not modeled"
  else if frame.stack.length < info.inputs || frame.stack.length - info.inputs + info.outputs > 1024 then
    stepFailed world
  else decodeHead cfg world frame op info) := by rfl

end SolarTV.EVM.State

end
