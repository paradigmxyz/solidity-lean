import Certified.c3_trace.Witness.Runner
import Certified.c3_trace.gen.StrategyVault.Bytecode

/-!
# The witness environment for StrategyVault

* `codeB`: a strategy `B` written by hand. `harvest()` (`4641257d`) writes the calldata of
  `setStrategy(address)` (`33a100ca`) with the fixed word `0x4000` to memory, CALLs its caller (the
  vault) with it and no value, requires success, and returns the word 7. `withdraw(uint256)`
  (`2e1a7d4d`) returns the word 5. Any other selector reverts. No log, no storage.
* `codeB0`: the same strategy without the callback (`harvest()` returns 7 at once).
* `env`: `B` at `0x3000` and a second account `C` at `0x4000` with `B`'s code (the strategy the
  callback installs). `env0`: `B` without the callback at `0x3000`, `C` at `0x4000`. `envR`: a
  strategy at `0x3000` that reverts on every call.
* `call`: `harvestAndWithdraw()` (`a261541f`), no value, from the storage whose slot 0 (`strategy`,
  the first state variable; `stage0` reads it with `sload 0`) holds `0x3000`.

The kernel cannot evaluate `keccak256` of the contract's 330 bytes cheaply (seconds and gigabytes,
again at every comparison of the code map's keys), so the runs are evaluated from
`preStateInH Hl`, the same state with each code hash given by a table keyed by code size;
`preStateIn_env` and the others prove it is `Shapes.Target.preStateIn` (each hash checked once).
-/

namespace C3Witness

open SolarTV SolidCore.Refinement SolidCore.Refinement.Shapes
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State

/-- StrategyVault's runtime bytecode, defined exactly as `Slice1.code` (330 bytes); this module does
not import `Slice1` so that it does not depend on the trace chain, which changes more often. -/
def code : ByteArray := ⟨(SolarTV.Export.c3_trace.StrategyVault.bytecode.map UInt8.ofNat).toArray⟩

/-- The strategy `B`, with the callback. -/
def codeB : ByteArray := ⟨#[
  0x5f, 0x35, 0x60, 0xe0, 0x1c,                    -- 0x00: selector = calldataload(0) >> 224
  0x80, 0x63, 0x46, 0x41, 0x25, 0x7d, 0x14, 0x60, 0x24, 0x57,  -- 0x05: harvest() -> 0x24
  0x63, 0x2e, 0x1a, 0x7d, 0x4d, 0x14, 0x60, 0x1b, 0x57,        -- 0x0f: withdraw(uint256) -> 0x1b
  0x5f, 0x5f, 0xfd,                                -- 0x18: revert(0, 0)
  0x5b, 0x60, 0x05, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,        -- 0x1b: return word 5
  0x5b, 0x63, 0x33, 0xa1, 0x00, 0xca, 0x60, 0xe0, 0x1b, 0x5f, 0x52,  -- 0x24: mstore(0, 33a100ca << 224)
  0x61, 0x40, 0x00, 0x60, 0x04, 0x52,              -- 0x2f: mstore(4, 0x4000)
  0x5f, 0x5f, 0x60, 0x24, 0x5f, 0x5f, 0x33, 0x5a, 0xf1,        -- 0x35: call(gas, caller, 0, 0, 36, 0, 0)
  0x60, 0x44, 0x57, 0x5f, 0x5f, 0xfd,              -- 0x3e: require success
  0x5b, 0x60, 0x07, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩       -- 0x44: return word 7

/-- The strategy without the callback: `harvest()` returns 7 at once. -/
def codeB0 : ByteArray := ⟨#[
  0x5f, 0x35, 0x60, 0xe0, 0x1c,
  0x80, 0x63, 0x46, 0x41, 0x25, 0x7d, 0x14, 0x60, 0x24, 0x57,
  0x63, 0x2e, 0x1a, 0x7d, 0x4d, 0x14, 0x60, 0x1b, 0x57,
  0x5f, 0x5f, 0xfd,
  0x5b, 0x60, 0x05, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
  0x5b, 0x60, 0x07, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩

/-- A strategy that reverts on every call. -/
def codeR : ByteArray := ⟨#[0x5f, 0x5f, 0xfd]⟩

/-- The addresses of `B` and `C`. -/
def addrB : Nat := 0x3000
def addrC : Nat := 0x4000

/-- `B` (with the callback) at `0x3000`, `C` (B's code) at `0x4000`. -/
def env : TargetEnv :=
  [{ addr := addrB, code := codeB, storage := [], balance := 0, nonce := 1 },
   { addr := addrC, code := codeB, storage := [], balance := 0, nonce := 1 }]

/-- `env` with `B` making no callback. -/
def env0 : TargetEnv :=
  [{ addr := addrB, code := codeB0, storage := [], balance := 0, nonce := 1 },
   { addr := addrC, code := codeB, storage := [], balance := 0, nonce := 1 }]

/-- A strategy at `0x3000` that reverts. -/
def envR : TargetEnv :=
  [{ addr := addrB, code := codeR, storage := [], balance := 0, nonce := 1 }]

/-- `harvestAndWithdraw()` with no value, `strategy = B`. -/
def call : Call :=
  { calldata := ⟨#[0xa2, 0x61, 0x54, 0x1f]⟩, callvalue := 0, storage := [(0, addrB)] }

/-- The gas of the witness runs. -/
def gas : Nat := 200000

theorem env_wf : env.WF := by
  refine ⟨by decide, fun a ha => ?_⟩
  simp only [env, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> refine ⟨by decide, ?_, ?_⟩ <;> simp [addrB, addrC, selfAddress, callerAddress]

theorem env0_wf : env0.WF := by
  refine ⟨by decide, fun a ha => ?_⟩
  simp only [env0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> refine ⟨by decide, ?_, ?_⟩ <;> simp [addrB, addrC, selfAddress, callerAddress]

theorem envR_wf : envR.WF := by
  refine ⟨by decide, fun a ha => ?_⟩
  simp only [envR, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha; refine ⟨by decide, ?_, ?_⟩ <;> simp [addrB, selfAddress, callerAddress]

/-! ## The state with given code hashes -/

/-- One account of the environment added to the state, with the code hash `H` gives. -/
def envStep (H : ByteArray → Hash32) (s : State) (a : EnvAccount) : State :=
  let h := H a.code
  { accounts := s.accounts.insert (SolidCore.Refinement.Target.address a.addr)
      { nonce := a.nonce, balance := BitVec.ofNat 256 a.balance, codeHash := h },
    storage := s.storage.insert (SolidCore.Refinement.Target.address a.addr)
      (a.storage.foldl (fun m kv =>
        m.insert (SolidCore.Refinement.Target.storageKey kv.1) (BitVec.ofNat 256 kv.2)) ∅),
    code := s.code.insert h a.code }

/-- `Shapes.Target.preStateIn` with the code hashes `H` gives. -/
def preStateInH (H : ByteArray → Hash32) (env : TargetEnv) (code : ByteArray) (call : Call) :
    TransactionState :=
  let hash := H code
  let storage : Std.ExtTreeMap Bytes32 U256 :=
    call.storage.foldl (fun m kv =>
      m.insert (SolidCore.Refinement.Target.storageKey kv.1) (BitVec.ofNat 256 kv.2)) ∅
  let accounts0 : Std.ExtTreeMap Address Account :=
    ((∅ : Std.ExtTreeMap Address Account).insert (SolidCore.Refinement.Target.address selfAddress)
        { nonce := 1, balance := 0, codeHash := hash }).insert
        (SolidCore.Refinement.Target.address callerAddress)
        { nonce := 0, balance := BitVec.ofNat 256 call.callvalue, codeHash := H .empty }
  let storage0 : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256) :=
    (∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).insert
      (SolidCore.Refinement.Target.address selfAddress) storage
  let code0 : Std.ExtTreeMap Hash32 ByteArray := (∅ : Std.ExtTreeMap Hash32 ByteArray).insert hash code
  TransactionState.ofBlock
    { preState := env.foldl (envStep H) { accounts := accounts0, storage := storage0, code := code0 },
      accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }

theorem preStateIn_eq (env : TargetEnv) (code : ByteArray) (call : Call) :
    Target.preStateIn env code call =
      preStateInH EthLib.Cryptography.Hash.Keccak.keccak256 env code call := rfl

theorem foldl_congr_mem {α β : Type} {f g : β → α → β} :
    ∀ (l : List α) (b : β), (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..) b]
    exact foldl_congr_mem l _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The state depends on `H` only through the hashes of the codes it holds. -/
theorem preStateInH_congr {H H' : ByteArray → Hash32} {env : TargetEnv} {code : ByteArray}
    {call : Call} (hc : H code = H' code) (he : H .empty = H' .empty)
    (ha : ∀ a ∈ env, H a.code = H' a.code) :
    preStateInH H env code call = preStateInH H' env code call := by
  unfold preStateInH
  simp only [hc, he]
  rw [foldl_congr_mem env _ (fun a h s => by unfold envStep; rw [ha a h])]
  rfl

/-! ## The code hashes, checked once -/

def hV : Hash32 := #v[15, 200, 166, 66, 126, 8, 2, 252, 236, 64, 66, 200, 93, 35, 138, 198, 49, 149,
  39, 252, 99, 76, 49, 12, 231, 25, 162, 58, 48, 199, 8, 110]
def hB : Hash32 := #v[90, 68, 152, 39, 174, 152, 193, 5, 221, 0, 156, 202, 156, 225, 118, 12, 111,
  216, 218, 54, 84, 54, 188, 117, 90, 77, 197, 211, 159, 75, 139, 231]
def hB0 : Hash32 := #v[158, 16, 124, 35, 66, 37, 76, 97, 192, 8, 36, 219, 197, 152, 247, 57, 172,
  163, 91, 246, 111, 38, 161, 181, 187, 181, 200, 84, 212, 212, 34, 161]
def hR : Hash32 := #v[36, 81, 68, 93, 228, 70, 210, 120, 81, 47, 241, 238, 221, 230, 247, 205, 253,
  106, 1, 177, 109, 10, 13, 227, 93, 47, 96, 233, 110, 21, 40, 15]
def hE : Hash32 := #v[197, 210, 70, 1, 134, 247, 35, 60, 146, 126, 125, 178, 220, 199, 3, 192, 229,
  0, 182, 83, 202, 130, 39, 59, 123, 250, 216, 4, 93, 133, 164, 112]

set_option maxRecDepth 100000 in
theorem keccak_code : (EthLib.Cryptography.Hash.Keccak.keccak256 code : Vector UInt8 32) = hV := by
  have h : (EthLib.Cryptography.Hash.Keccak.keccak256 code).toList = hV.toList := by decide +kernel
  exact Vector.toList_inj.mp h
set_option maxRecDepth 100000 in
theorem keccak_codeB : (EthLib.Cryptography.Hash.Keccak.keccak256 codeB : Vector UInt8 32) = hB := by
  have h : (EthLib.Cryptography.Hash.Keccak.keccak256 codeB).toList = hB.toList := by decide +kernel
  exact Vector.toList_inj.mp h
set_option maxRecDepth 100000 in
theorem keccak_codeB0 : (EthLib.Cryptography.Hash.Keccak.keccak256 codeB0 : Vector UInt8 32) = hB0 := by
  have h : (EthLib.Cryptography.Hash.Keccak.keccak256 codeB0).toList = hB0.toList := by decide +kernel
  exact Vector.toList_inj.mp h
set_option maxRecDepth 100000 in
theorem keccak_codeR : (EthLib.Cryptography.Hash.Keccak.keccak256 codeR : Vector UInt8 32) = hR := by
  have h : (EthLib.Cryptography.Hash.Keccak.keccak256 codeR).toList = hR.toList := by decide +kernel
  exact Vector.toList_inj.mp h
set_option maxRecDepth 100000 in
theorem keccak_empty : (EthLib.Cryptography.Hash.Keccak.keccak256 .empty : Vector UInt8 32) = hE := by
  have h : (EthLib.Cryptography.Hash.Keccak.keccak256 .empty).toList = hE.toList := by decide +kernel
  exact Vector.toList_inj.mp h

/-- The code hashes by code size (330, 77, 45, 3 bytes; anything else is taken as empty). -/
def Hl (b : ByteArray) : Hash32 :=
  if b.size = 330 then hV else if b.size = 77 then hB else if b.size = 45 then hB0
  else if b.size = 3 then hR else hE

theorem Hl_code : Hl code = hV := by decide +kernel
theorem Hl_codeB : Hl codeB = hB := by decide +kernel
theorem Hl_codeB0 : Hl codeB0 = hB0 := by decide +kernel
theorem Hl_codeR : Hl codeR = hR := by decide +kernel
theorem Hl_empty : Hl .empty = hE := by decide +kernel

theorem preStateIn_env : Target.preStateIn env code call = preStateInH Hl env code call := by
  rw [preStateIn_eq]
  refine preStateInH_congr (by rw [keccak_code, Hl_code]) (by rw [keccak_empty, Hl_empty]) ?_
  intro a ha
  simp only [env, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact (keccak_codeB.trans Hl_codeB.symm)

theorem preStateIn_env0 : Target.preStateIn env0 code call = preStateInH Hl env0 code call := by
  rw [preStateIn_eq]
  refine preStateInH_congr (by rw [keccak_code, Hl_code]) (by rw [keccak_empty, Hl_empty]) ?_
  intro a ha
  simp only [env0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact keccak_codeB0.trans Hl_codeB0.symm
  · exact keccak_codeB.trans Hl_codeB.symm

theorem preStateIn_envR : Target.preStateIn envR code call = preStateInH Hl envR code call := by
  rw [preStateIn_eq]
  refine preStateInH_congr (by rw [keccak_code, Hl_code]) (by rw [keccak_empty, Hl_empty]) ?_
  intro a ha
  simp only [envR, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  exact keccak_codeR.trans Hl_codeR.symm

end C3Witness
