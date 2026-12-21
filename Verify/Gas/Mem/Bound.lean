import SolidCore.Refinement.Solar.AssembleGasLoop

/-!
# The memory bound of a copy tied to a storage length

A contract that returns a storage string (OpenZeppelin's `name()` and `symbol()`) copies it to
memory at offsets that grow with its length, so no constant bounds its memory. The length is a word
the call reads from storage: Solidity keeps a `string` or `bytes` value at a slot as one word, `2 n`
for a value of `n < 32` bytes stored in place and `2 n + 1` for a longer one stored at the slot's
hash (`bytesLen` reads `n` back). Over every slot of `slots` the call reads, `lenOf` is the longest.

`MemBound` is the untrusted certificate of the route with bounded memory: the memory a run of the
call reaches is at most `memTop` bytes, `base` plus `perWord` bytes per word of the length, and it
ends within `blockFuel` blocks, `entry + words * body + exit`. The gas of a call is then the loop
checker's bound (`AssembleLoop.gasBoundL`) at that fuel with the memory bound set to `memTop`
(`callGasM_eq`): 22100 per item of the largest block, per block, and memory's price up to `memTop`.

* `callGasM_mono`: a longer string never costs less.
* `Fits` and `Past`: the calls whose own gas is below `2 ^ 64`, and the others; `fits_or_past`.
* `past_of_len`: a slot whose length's gas is at least `2 ^ 64` puts the call past the fit (the
  refusing control: no gas bound is claimed there), with `past_of_len_nonvacuous`.

Nothing here names a contract or a program.
-/

namespace Verify.Gas.Mem

open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts

/-- The memory bound: the slots whose words encode the copied lengths, the bytes below the copy
and per word of the length, the blocks whose memory accesses it covers, and the block fuel. -/
structure MemBound where
  slots : List Nat
  base : Nat
  perWord : Nat
  blocks : List Nat
  entry : Nat
  body : Nat
  exit : Nat
  deriving Repr, DecidableEq

/-- The length a storage word of a Solidity `string` or `bytes` value encodes. -/
def bytesLen (v : Nat) : Nat := if v % 2 = 1 then v / 2 else (v / 2) % 128

/-- The words of `n` bytes. -/
def words (n : Nat) : Nat := (n + 31) / 32

/-- The longest length the call's storage holds at the bound's slots. -/
def lenOf (m : MemBound) (call : SolarTV.Call) : Nat :=
  (m.slots.map fun s => bytesLen (SolarTV.slotValue call.storage s)).foldl max 0

/-- The memory of a length `n`. -/
def topAt (m : MemBound) (n : Nat) : Nat := m.base + m.perWord * words n

/-- The block fuel of a length `n`. -/
def fuelAt (m : MemBound) (n : Nat) : Nat := m.entry + words n * m.body + m.exit

/-- The gas of a length `n`: `gasBoundL` at `fuelAt` with the memory bound `topAt`. -/
def gasAt (c : Cert) (m : MemBound) (n : Nat) : Nat :=
  22100 * (fuelAt m n * bmax c) + memoryGasCost (topAt m n)

def memTop (m : MemBound) (call : SolarTV.Call) : Nat := topAt m (lenOf m call)

def blockFuel (m : MemBound) (call : SolarTV.Call) : Nat := fuelAt m (lenOf m call)

/-- **The gas of a call.** -/
def callGasM (c : Cert) (m : MemBound) (call : SolarTV.Call) : Nat := gasAt c m (lenOf m call)

/-- The gas of a call is the loop checker's bound at the call's fuel, with the call's memory. -/
theorem callGasM_eq (c : Cert) (m : MemBound) (call : SolarTV.Call) :
    callGasM c m call = gasBoundL { c with top := memTop m call } (blockFuel m call) := rfl

theorem words_mono {a b : Nat} (h : a ≤ b) : words a ≤ words b := by
  unfold words; omega

theorem topAt_mono (m : MemBound) {a b : Nat} (h : a ≤ b) : topAt m a ≤ topAt m b :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (words_mono h)) _

theorem fuelAt_mono (m : MemBound) {a b : Nat} (h : a ≤ b) : fuelAt m a ≤ fuelAt m b :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (words_mono h)) _) _

/-- **A longer string never costs less.** -/
theorem gasAt_mono (c : Cert) (m : MemBound) {a b : Nat} (h : a ≤ b) : gasAt c m a ≤ gasAt c m b :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (fuelAt_mono m h)))
    (memoryGasCost_mono (topAt_mono m h))

theorem foldl_max_ge (l : List Nat) (a x : Nat) (h : x ∈ l ∨ x ≤ a) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simpa using h
  | cons y l ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _))

/-- Every slot's length is at most the call's. -/
theorem len_le_lenOf {m : MemBound} {s : Nat} (hs : s ∈ m.slots) (call : SolarTV.Call) :
    bytesLen (SolarTV.slotValue call.storage s) ≤ lenOf m call :=
  foldl_max_ge _ 0 _ (Or.inl (List.mem_map.2 ⟨s, hs, rfl⟩))

/-- **A longer string never costs less**, call by call. -/
theorem callGasM_mono (c : Cert) (m : MemBound) {call call' : SolarTV.Call}
    (h : lenOf m call ≤ lenOf m call') : callGasM c m call ≤ callGasM c m call' :=
  gasAt_mono c m h

/-- The valid calls whose own gas is below `2 ^ 64`. -/
def Fits (V : SolarTV.Call → Prop) (c : Cert) (m : MemBound) (call : SolarTV.Call) : Prop :=
  V call ∧ callGasM c m call < 2 ^ 64

/-- The valid calls past the fit: their own gas is at least `2 ^ 64`, and no bound is claimed. -/
def Past (V : SolarTV.Call → Prop) (c : Cert) (m : MemBound) (call : SolarTV.Call) : Prop :=
  V call ∧ 2 ^ 64 ≤ callGasM c m call

theorem fits_or_past {V : SolarTV.Call → Prop} (c : Cert) (m : MemBound) {call : SolarTV.Call}
    (hv : V call) : Fits V c m call ∨ Past V c m call := by
  rcases Nat.lt_or_ge (callGasM c m call) (2 ^ 64) with h | h
  · exact Or.inl ⟨hv, h⟩
  · exact Or.inr ⟨hv, h⟩

theorem not_fits_of_past {V : SolarTV.Call → Prop} {c : Cert} {m : MemBound} {call : SolarTV.Call}
    (h : Past V c m call) : ¬ Fits V c m call := fun hf => absurd hf.2 (Nat.not_lt.2 h.2)

/-- **The refusing control: a length past the fit.** A slot of the bound whose length's gas is at
least `2 ^ 64` puts every call with that word in storage past the fit, so none of them is claimed a
gas bound. -/
theorem past_of_len {V : SolarTV.Call → Prop} {c : Cert} {m : MemBound} {call : SolarTV.Call}
    {s : Nat} (hs : s ∈ m.slots) (hv : V call)
    (hg : 2 ^ 64 ≤ gasAt c m (bytesLen (SolarTV.slotValue call.storage s))) :
    Past V c m call :=
  ⟨hv, Nat.le_trans hg (gasAt_mono c m (len_le_lenOf hs call))⟩

/-! ## Non-vacuity -/

/-- A bound of the shape OpenZeppelin's string getters give: slots 3 and 4, memory `0xe0` and 32
bytes per word, eight blocks and one per word. -/
def ozStrings : MemBound :=
  { slots := [3, 4], base := 0xe0, perWord := 32, blocks := [7, 14], entry := 8, body := 1, exit := 0 }

/-- A certificate whose largest block has 60 items. -/
def cert60 : Cert := { offsets := [], needs := [], top := 0, turned := [], costs := [60] }

/-- A call whose slot 3 holds a `2 ^ 45`-byte string. -/
def longCall : SolarTV.Call := { calldata := ByteArray.empty, callvalue := 0, storage := [(3, 2 * 2 ^ 45 + 1)] }

/-- A call whose slot 3 holds a 1000-byte string. -/
def shortCall : SolarTV.Call := { calldata := ByteArray.empty, callvalue := 0, storage := [(3, 2 * 1000 + 1)] }

theorem longCall_len : bytesLen (SolarTV.slotValue longCall.storage 3) = 2 ^ 45 := by decide +kernel

theorem shortCall_len : lenOf ozStrings shortCall = 1000 := by decide +kernel

/-- `past_of_len` with every hypothesis instantiated: the `2 ^ 45`-byte string is past the fit. -/
theorem past_of_len_nonvacuous : Past (fun _ => True) cert60 ozStrings longCall :=
  past_of_len (s := 3) (by decide) trivial (by rw [longCall_len]; decide +kernel)

/-- The 1000-byte string fits, at its own gas. -/
theorem shortCall_fits : Fits (fun _ => True) cert60 ozStrings shortCall := ⟨trivial, by decide +kernel⟩

/-- `callGasM_mono` with every hypothesis instantiated. -/
theorem callGasM_mono_nonvacuous : callGasM cert60 ozStrings shortCall ≤ callGasM cert60 ozStrings longCall :=
  callGasM_mono cert60 ozStrings (by
    rw [shortCall_len]
    exact Nat.le_trans (by decide) (len_le_lenOf (s := 3) (by decide) longCall))

/-- info: 'Verify.Gas.Mem.past_of_len_nonvacuous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms past_of_len_nonvacuous

end Verify.Gas.Mem
