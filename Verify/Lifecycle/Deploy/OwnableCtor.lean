import Verify.Lifecycle.Deploy.CtorsAll

/-!
# Constructors that read storage, emit a log and revert, for every argument word

Creation codes the symbolic creation frame steps through SLOAD, LOG0 to LOG4 and a JUMPI whose
one side reaches REVERT (`Creation.Sym.SR.branch`), each proved for every argument word by one
kernel evaluation, with a kernel-checked instance (non-vacuity) and controls that must refuse.

* `Small`: a hand-assembled Ownable constructor. It copies its address word, jumps past a
  `PUSH0 PUSH0 REVERT` when the word is not zero (so the side that falls through reverts and the
  run takes the jump), reads slot 0, writes the word there and emits
  `OwnershipTransferred(old, new)` with LOG3 and no data. `small_deploys` and `small_logs` hold
  for every nonzero word; a zero word reverts (`small_zero`).
* `BothRevert`: both sides of the symbolic JUMPI revert, so no side returns and the check refuses.
* `LogData`: LOG1 with the argument word as its 32 bytes of data.
* `MyContract`: OpenZeppelin v5.0.2's `MyContract is Ownable` (c6/runs/sub-gen/box3 on
  c6/notes 0160e9e88, `mycontract_961ccfbe.sol`), compiled by solar -Ogas --evm-version osaka
  (solar 370d9282, whose creation bytes have the sha256 125cb3f8…ec3e2 the C6 probe recorded, with
  the runtime bytes of that run's `bytecode.hex` at byte 132). `myContract_deploys` and
  `myContract_logs` hold for every clean nonzero address word; a zero or dirty word reverts.
-/

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open SolidCore.Refinement SolidCore.Refinement.Evm
open Verify.Lifecycle.Creation Verify.Lifecycle.Creation.Sym Verify.Lifecycle.Deploy.CtorsAll

namespace Verify.Lifecycle.Deploy.OwnableCtor

/-- Steps enough for each creation. -/
def fuel : Nat := 512

/-- keccak256 of `OwnershipTransferred(address,address)`, the event's first topic. -/
def sig : U256 := 0x8be0079c531659141344cd1fd0a4f28419497f9722a3daafe3b4186f6b6457e0#256

namespace Small

/-- `PUSH1 32 PUSH1 70 PUSH0 CODECOPY PUSH0 MLOAD DUP1 PUSH1 15 JUMPI PUSH0 PUSH0 REVERT JUMPDEST
PUSH0 SLOAD DUP2 PUSH0 SSTORE PUSH32 sig PUSH0 PUSH0 LOG3 PUSH1 3 PUSH1 67 PUSH0 CODECOPY PUSH1 3
PUSH0 RETURN`, then the runtime code `PUSH0 PUSH0 RETURN`. -/
def init : ByteArray := NatCode.ofNat 1417100321019970868577950676806646013957766530125679070277454423936797823611471068401875927851428586961006168155871150700594552502450512225055670812368929718985138593779 70

/-- The runtime code it installs. -/
def runtime : ByteArray := NatCode.ofNat 0x5f5ff3 3

/-- The path condition of the side that returns: the word is not zero. -/
def pre : List E := [.un .iszero (.arg 0)]

set_option maxRecDepth 100000 in
theorem check_eq : symCheck fuel init 1 pre (plain runtime) [(0, .arg 0)] = true := by
  decide +kernel

theorem pre_ok {a : U256} (ha : a ≠ 0) : ∀ e ∈ pre, e.eval [a] = 0 := by
  intro e he
  simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  simp only [E.eval, unOf, List.getD_cons_zero, isZero]
  rw [if_neg ha]

/-- **The small Ownable constructor, created with any nonzero word `a`, installs its runtime code
and leaves slot 0 holding `a`.** -/
theorem small_deploys (a : U256) (ha : a ≠ 0) :
    Deploys (initArgs init [a.toNat]) runtime [(0, a.toNat)] := by
  have h := deploys_all check_eq [a] rfl (pre_ok ha)
  rw [codeOf_plain] at h
  simpa [storeOf, E.eval] using h

set_option maxRecDepth 100000 in
theorem allArgs_eq : allArgsCheck fuel init 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem specPre_eq : specPre fuel init 1 = pre := by decide +kernel

set_option maxRecDepth 100000 in
theorem specLogs_eq : specLogs fuel init 1 = [([.c sig, .c 0, .arg 0], [])] := by decide +kernel

/-- **…and emits exactly one log, `OwnershipTransferred(0, a)`: the topics `sig`, 0 and `a`, no
data.** -/
theorem small_logs (a : U256) (ha : a ≠ 0) :
    ∃ obs, ethLib.run (initArgs init [a.toNat]) deployCall = some obs ∧
      obs.logs = [([sig.toNat, 0, a.toNat], [])] := by
  have h := logs_allArgs allArgs_eq [a] rfl (by rw [specPre_eq]; exact pre_ok ha)
  rw [specLogs_eq] at h
  simpa [obsLogs, lgOf, E.eval, bytesOf, ba, toList_eq_data_toList'] using h

/-! ### Non-vacuity: the premises hold, and the concrete evaluator agrees -/

/-- The headline at the word 0x2000. -/
theorem small_deploys_2000 : Deploys (initArgs init [0x2000]) runtime [(0, 0x2000)] :=
  small_deploys 0x2000#256 (by decide)

set_option maxRecDepth 100000 in
/-- The same creation by the concrete evaluator, which steps SLOAD and LOG3 on concrete words. -/
theorem small_deploys_concrete : Deploys (initArgs init [0x2000]) runtime [(0, 0x2000)] :=
  deploys_of_check fuel (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The concrete evaluator records the same log. -/
theorem small_logs_concrete :
    (run (initArgs init [0x2000]) fuel initCfg).map (fun r => obsLogs r.2.2.2) =
      some [([sig.toNat, 0, 0x2000], [])] := by
  decide +kernel

/-- The creation emits a log: no run of it shows none. -/
theorem small_emits :
    ¬ ∃ obs, ethLib.run (initArgs init [0x2000]) deployCall = some obs ∧ obs.logs = [] := by
  rintro ⟨obs, hr, hl⟩
  obtain ⟨obs', hr', hl'⟩ := small_logs 0x2000#256 (by decide)
  rw [show (0x2000#256 : U256).toNat = 0x2000 from rfl, hr] at hr'
  cases hr'
  rw [hl] at hl'
  simp at hl'

/-! ### Controls: the zero owner reverts -/

set_option maxRecDepth 100000 in
/-- **A zero word reverts**: the creation deploys no runtime code and no storage. -/
theorem small_zero (code : ByteArray) (s : List (Nat × Nat)) :
    ¬ Deploys (initArgs init [0]) code s :=
  not_deploys_of_revCheck fuel (by decide +kernel) code s

set_option maxRecDepth 100000 in
/-- The symbolic route refuses the zero word: it does not meet the path condition. -/
theorem small_zero_refused :
    atArgsCheck fuel init 1 [0#256] [0] runtime [(0, 0)] = false := by decide +kernel

set_option maxRecDepth 100000 in
/-- The concrete evaluator refuses the zero word. -/
theorem small_zero_check : check fuel (initArgs init [0]) runtime [(0, 0)] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The revert check is not vacuous: a nonzero word does not revert. -/
theorem small_nonzero_no_revert : revCheck fuel (initArgs init [0x2000]) = false := by
  decide +kernel

end Small

namespace BothRevert

/-- `PUSH1 32 PUSH1 18 PUSH0 CODECOPY PUSH0 MLOAD PUSH1 14 JUMPI PUSH0 PUSH0 REVERT JUMPDEST PUSH0
PUSH0 REVERT`: both sides of the JUMPI on the argument word revert. -/
def init : ByteArray := NatCode.ofNat 8373796186470766931520176325420849595113469 18

set_option maxRecDepth 100000 in
/-- **Refused**: neither side returns, so the symbolic check gives no deployment. -/
theorem refused : allArgsCheck fuel init 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem zero_reverts (code : ByteArray) (s : List (Nat × Nat)) :
    ¬ Deploys (initArgs init [0]) code s :=
  not_deploys_of_revCheck fuel (by decide +kernel) code s

set_option maxRecDepth 100000 in
theorem one_reverts (code : ByteArray) (s : List (Nat × Nat)) :
    ¬ Deploys (initArgs init [1]) code s :=
  not_deploys_of_revCheck fuel (by decide +kernel) code s

end BothRevert

namespace LogData

/-- `PUSH1 32 PUSH1 15 PUSH0 CODECOPY PUSH1 7 PUSH1 32 PUSH0 LOG1 PUSH0 PUSH0 RETURN`: one log with
the topic 7 and the argument word as its data, and no runtime code. -/
def init : ByteArray := NatCode.ofNat 499117146187655721660883739359535091 15

set_option maxRecDepth 100000 in
theorem allArgs_eq : allArgsCheck fuel init 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem specLogs_eq :
    specLogs fuel init 1 = [([.c 7], (List.range 32).map (B.part (.arg 0)))] := by decide +kernel

/-- **Every creation shows one log with the topic 7 and the argument word's 32 bytes as data.** -/
theorem logData_logs (a : U256) :
    ∃ obs, ethLib.run (initArgs init [a.toNat]) deployCall = some obs ∧
      obs.logs = [([7], (wordBytes a).toList.map (·.toNat))] := by
  have h := logs_allArgs allArgs_eq [a] rfl (by
    have : specPre fuel init 1 = [] := by decide +kernel
    rw [this]; intro e he; cases he)
  rw [specLogs_eq] at h
  have hw : bytesOf [a] ((List.range 32).map (B.part (.arg 0))) = wordBytes a := wbytes_eval [a] (.arg 0)
  simpa [obsLogs, lgOf, E.eval, hw] using h

end LogData

namespace MyContract

/-- solar's creation code of `MyContract` (362 bytes, the runtime code from byte 132), read
big-endian. -/
def init : ByteArray := NatCode.ofNat 22983912364388756552496234352495819160568210966180757048134611141269344196977502199491639541075483679816766400468615417465450004393670327691747761054484412078834353740906419402717168160161200823669127236012886859802400577612149794529075585021159608018745544437632258325174473423386961048926368259601294822117446742221477541175167038421010359280515046797161119369757572958969057075170193102049650956403509393048675726095856409131652685008445590860115468404822306229354998292053380416278375386115906902196952136934399821948945456482888563704757743368165192066624205868925135073287036250176617845239374374493344928418528750536112669760998571316230035340243615482973983900356309118476996345461280726029948626326073019069599236970641745189752632422172850361438773672718043061207757841548155628200287580937345423158700030398790437805127535643016654664422749101274259431331254614 362

/-- solar's runtime code of `MyContract`, the C6 run's `bytecode.hex`. -/
def runtime : ByteArray := NatCode.ofNat 16072506147677074928612717666294074470034445602822161511144332612791551158422097859756269072183609343185364074869580972442566670491575907396336626960823519198343353088951437269269871771649977740336140995851092939937911117610811796027016924153560416873009298242434523753570837134155957620303805000607310066496419671571474244384566211755297359584916893461226261897920554272076050158656333509750347766099504986260982637485272968865594510627591161246084527701836176445892417547626124396528487829174443847689181464413830156676267800165418268443249003160719702 230

/-- The path conditions of the side that returns: no bit above the address (`shr(160, a) = 0`), then
a nonzero owner (`iszero(a) = 0`). -/
def pre : List E := [.bin .shr (.c 0xa0#256) (.arg 0), .un .iszero (.arg 0)]

set_option maxRecDepth 100000 in
theorem check_eq : symCheck fuel init 1 pre (plain runtime) [(0, .arg 0)] = true := by
  decide +kernel

theorem pre_ok {a : U256} (ha : a.toNat < 2 ^ 160) (h0 : a ≠ 0) : ∀ e ∈ pre, e.eval [a] = 0 := by
  intro e he
  simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simp only [E.eval, binOf, List.getD_cons_zero]
    exact shr160_eq_zero ha
  · simp only [E.eval, unOf, List.getD_cons_zero, isZero]
    rw [if_neg h0]

/-- **`MyContract`, created with any clean nonzero address word `a`, installs solar's runtime code
and leaves slot 0 (`_owner`) holding `a`.** -/
theorem myContract_deploys (a : U256) (ha : a.toNat < 2 ^ 160) (h0 : a ≠ 0) :
    Deploys (initArgs init [a.toNat]) runtime [(0, a.toNat)] := by
  have h := deploys_all check_eq [a] rfl (pre_ok ha h0)
  rw [codeOf_plain] at h
  simpa [storeOf, E.eval] using h

set_option maxRecDepth 100000 in
theorem allArgs_eq : allArgsCheck fuel init 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem specPre_eq : specPre fuel init 1 = pre := by decide +kernel

set_option maxRecDepth 100000 in
theorem specLogs_eq : specLogs fuel init 1 = [([.c sig, .c 0, .arg 0], [])] := by decide +kernel

/-- **…and emits exactly the constructor's `OwnershipTransferred(address(0), a)`.** -/
theorem myContract_logs (a : U256) (ha : a.toNat < 2 ^ 160) (h0 : a ≠ 0) :
    ∃ obs, ethLib.run (initArgs init [a.toNat]) deployCall = some obs ∧
      obs.logs = [([sig.toNat, 0, a.toNat], [])] := by
  have h := logs_allArgs allArgs_eq [a] rfl (by rw [specPre_eq]; exact pre_ok ha h0)
  rw [specLogs_eq] at h
  simpa [obsLogs, lgOf, E.eval, bytesOf, ba, toList_eq_data_toList'] using h

/-! ### Non-vacuity -/

/-- The headline at the owner 0x2000, the word the C6 probe constructed. -/
theorem myContract_deploys_2000 : Deploys (initArgs init [0x2000]) runtime [(0, 0x2000)] :=
  myContract_deploys 0x2000#256 (by decide) (by decide)

/-- The creation emits a log. -/
theorem myContract_emits :
    ¬ ∃ obs, ethLib.run (initArgs init [0x2000]) deployCall = some obs ∧ obs.logs = [] := by
  rintro ⟨obs, hr, hl⟩
  obtain ⟨obs', hr', hl'⟩ := myContract_logs 0x2000#256 (by decide) (by decide)
  rw [show (0x2000#256 : U256).toNat = 0x2000 from rfl, hr] at hr'
  cases hr'
  rw [hl] at hl'
  simp at hl'

/-! ### Controls: a zero or dirty owner reverts -/

set_option maxRecDepth 100000 in
/-- **The zero owner reverts** (`OwnableInvalidOwner(address(0))`): no deployment. -/
theorem myContract_zero (code : ByteArray) (s : List (Nat × Nat)) :
    ¬ Deploys (initArgs init [0]) code s :=
  not_deploys_of_revCheck fuel (by decide +kernel) code s

set_option maxRecDepth 100000 in
/-- A word with a bit above the address reverts. -/
theorem myContract_dirty (code : ByteArray) (s : List (Nat × Nat)) :
    ¬ Deploys (initArgs init [2 ^ 160]) code s :=
  not_deploys_of_revCheck fuel (by decide +kernel) code s

set_option maxRecDepth 100000 in
theorem myContract_zero_refused :
    atArgsCheck fuel init 1 [0#256] [0] runtime [(0, 0)] = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem myContract_nonzero_no_revert : revCheck fuel (initArgs init [0x2000]) = false := by
  decide +kernel

end MyContract

/-- info: 'Verify.Lifecycle.Deploy.OwnableCtor.MyContract.myContract_deploys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MyContract.myContract_deploys

/-- info: 'Verify.Lifecycle.Deploy.OwnableCtor.MyContract.myContract_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MyContract.myContract_logs

/-- info: 'Verify.Lifecycle.Deploy.OwnableCtor.MyContract.myContract_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MyContract.myContract_zero

/-- info: 'Verify.Lifecycle.Deploy.OwnableCtor.Small.small_deploys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small.small_deploys

/-- info: 'Verify.Lifecycle.Deploy.OwnableCtor.Small.small_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small.small_logs

/-- info: 'Verify.Lifecycle.Deploy.OwnableCtor.Small.small_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small.small_zero

/-- info: 'Verify.Lifecycle.Deploy.OwnableCtor.LogData.logData_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogData.logData_logs

end Verify.Lifecycle.Deploy.OwnableCtor
