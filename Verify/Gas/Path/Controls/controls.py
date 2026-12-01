#!/usr/bin/env python3
"""The controls of the library modules of Verify/Gas/Path (Budget, W4, W4Value, Nonvacuous, W4Paths,
PriceCheck): positive controls, mutations each refused with its expected diagnostic in the
declaration it changes (every other error listed as allowed, with why), and three controls of the harness itself (a syntax error, an unknown
identifier, and an error under an imported sibling's path, none counted as a refusal). See harness.py.

controls.py ROOT OUT_DIR [--only NAME...]: ROOT is the solidity-lean checkout.
"""

import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from harness import Control, Diagnostic, main

W4 = "Verify/Gas/Path/W4.lean"
BUDGET = "Verify/Gas/Path/Budget.lean"
W4VALUE = "Verify/Gas/Path/W4Value.lean"
NONVAC = "Verify/Gas/Path/Nonvacuous.lean"
W4PATHS = "Verify/Gas/Path/W4Paths.lean"
PRICES = "Verify/Gas/Path/PriceCheck.lean"
DECIDE_FALSE = r"Tactic .decide. proved that the proposition\s+"
DOWNSTREAM = "downstream: a later declaration uses the mutated statement, which no longer fits its use"


def allow(decl, message, why=DOWNSTREAM):
    """An error in the mutant's own file this control tolerates."""
    return Diagnostic("mutant", decl, message, why)

CONTROLS = [
    Control("positive-w4", W4, None, None, "accepted", "the module as committed"),
    Control("positive-budget", BUDGET, None, None, "accepted", "the module as committed"),
    Control("positive-w4value", W4VALUE, None, None, "accepted", "the module as committed"),
    Control("positive-nonvacuous", NONVAC, None, None, "accepted", "the module as committed"),
    Control("positive-w4paths", W4PATHS, None, None, "accepted", "the module as committed"),
    Control("positive-pricecheck", PRICES, None, None, "accepted", "the module as committed"),
    Control("required-one-less", W4,
            "(hreq : required (slot0 σ) v ≤ gas) :\n    Final.Target.runWith gas code (setCall v σ) = some (setObs v σ)",
            "(hreq : required (slot0 σ) v - 1 ≤ gas) :\n    Final.Target.runWith gas code (setCall v σ) = some (setObs v σ)",
            "refused", "success claimed from required - 1 on",
            "runWith_high", r"omega could not prove the goal.*0 ≤ a ≤ 2377",
            allowed=(allow("runWith_high", r"omega could not prove the goal.*a ≥ 2302",
                           "the same refusal in runWith_high's second omega (hC), from the weakened hreq"),
                     allow("resources", r"has type\s+required \(slot0 σ\) v ≤ gas\s+but is expected to have type\s+required \(slot0 σ\) v - 1 ≤ gas"))),
    Control("charged-swapped-with-required", W4,
            "evm.1.gas = gas - charged (slot0 σ) v := by",
            "evm.1.gas = gas - required (slot0 σ) v := by",
            "refused", "the frame's gas left claimed as gas - required",
            "processMessage_exact", r"is not definitionally equal to the right-hand side\s+gas - required \(slot0 σ\) v"),
    Control("sstore-min-is-cost-required", W4,
            "def required (o v : U256) : Nat := 77 + max 2301 (sstoreCost .fusaka o o v true)",
            "def required (o v : U256) : Nat := 77 + sstoreCost .fusaka o o v true",
            "refused", "SSTORE's admission taken as its price (2300 sentry ignored) in required",
            "required_eq", r"77 \+ 2200\s+is not definitionally equal to the right-hand side\s+2378",
            allowed=(allow("required_debits", r"omega could not prove the goal.*0 ≤ a ≤ 2300"),
                     allow("runWith_high", r"omega could not prove the goal.*0 ≤ a ≤ 2377.*a - b ≥ 77"),
                     allow("processMessage_exact", r"omega could not prove the goal.*0 ≤ a ≤ 2377.*a - b ≥ 77"))),
    Control("sstore-min-is-cost-spec", W4,
            "(g : Nat) (hB : 2378 ≤ g) (hC : 77 + price msg v st cold ≤ g) :\n    SpecG",
            "(g : Nat) (hB : 77 ≤ g) (hC : 77 + price msg v st cold ≤ g) :\n    SpecG",
            "refused", "the write path specified from 77 + price alone, without the sentry's 2301",
            "set_spec", r"omega could not prove the goal.*≤ 2300.*price msg v st cold",
            allowed=(allow("frame_exact", r"Application type mismatch: The argument\s+hB\s+has type\s+2378 ≤ g\s+but is expected to have type\s+77 ≤ g"),
                     allow("runWith_high", r"Application type mismatch: The argument\s+hB\s+has type\s+2378 ≤ gas\s+but is expected to have type\s+77 ≤ gas"),
                     allow("processMessage_exact", r"Application type mismatch: The argument\s+hB\s+has type\s+2378 ≤ gas\s+but is expected to have type\s+77 ≤ gas"))),
    Control("sstore-min-is-cost-debit", W4,
            "⟨max 2301 (sstoreCost .fusaka o o v true), sstoreCost .fusaka o o v true⟩, ⟨0, 0⟩]",
            "⟨sstoreCost .fusaka o o v true, sstoreCost .fusaka o o v true⟩, ⟨0, 0⟩]",
            "refused", "SSTORE's debit with its price as its minimum",
            "required_debits", r"omega could not prove the goal.*≤ 2300.*sstoreCost Fork\.fusaka o o v true"),
    Control("noop-succeeds-at-charged", W4,
            "      Final.Target.runWith 2378 code (setCall (slot0 σ) σ) = some (setObs (slot0 σ) σ) := by\n  refine ⟨fun obs h => (runWith_low _ σ 2277 (by rw [required_eq]; simp) obs h).1,\n    runWith_high _ σ 2378 (by rw [required_eq]; simp)⟩",
            "      Final.Target.runWith 2277 code (setCall (slot0 σ) σ) = some (setObs (slot0 σ) σ) := by\n  refine ⟨fun obs h => (runWith_low _ σ 2277 (by rw [required_eq]; simp) obs h).1,\n    runWith_high _ σ 2277 (by rw [required_eq]; simp)⟩",
            "refused", "the no-op rewrite claimed to succeed at its charged 2277",
            "noop_boundary", r"unsolved goals.*⊢ False"),
    Control("state-unchanged-frame", W4,
            "s.gas = g - (77 + price msg v st cold) ∧ s.state = st' ∧ s.substate = written msg v st ss := by",
            "s.gas = g - (77 + price msg v st cold) ∧ s.state = st ∧ s.substate = written msg v st ss := by",
            "refused", "the frame's state claimed unchanged across the write",
            "frame_exact", r"has type\s+s\.state = st'\s+but is expected to have type\s+s\.state = st\s"),
    Control("state-unchanged-spec", W4,
            "(Halted false .empty (g - (77 + price msg v st cold)) st' (written msg v st ss)) := by",
            "(Halted false .empty (g - (77 + price msg v st cold)) st (written msg v st ss)) := by",
            "refused", "the write path's halt claimed with the state before the write",
            "set_spec", r"has type\s+e\.state = st'\s+but is expected to have type\s+e\.state = st\s",
            allowed=(allow("frame_exact", r"has type\s+s\.state = st\s+but is expected to have type\s+s\.state = st'"),
                     allow("runWith_high", r"Tactic .rewrite. failed: Did not find an occurrence of the pattern\s+\(writeOf"))),
    Control("required-eq-charged", W4,
            "theorem required_ne_charged (o : U256) : required o o ≠ charged o o := by",
            "theorem required_ne_charged (o : U256) : required o o = charged o o := by",
            "refused", "required claimed equal to charged on the no-op rewrite",
            "required_ne_charged", r"unsolved goals.*⊢ False"),
    Control("value-path-19", W4VALUE,
            "def valueRequired : Nat := 20",
            "def valueRequired : Nat := 19",
            "refused", "the value path's required gas one less",
            "frame_value", r"unsolved goals.*hg : 19 ≤ g.*At code msg 34 \[0#256\] ByteArray\.empty \(g - 18\)"),
    Control("iff-claimed", BUDGET,
            "theorem not_outOfGas_iff_below_required (frame : EthFrame) : ¬ OutOfGasIffBelowRequired := by",
            "theorem not_outOfGas_iff_below_required (frame : EthFrame) : OutOfGasIffBelowRequired := by",
            "refused", "the refuted claim, out of gas iff below required, in place of its negation: the refutation's proof does not prove it",
            "not_outOfGas_iff_below_required", r"Function expected at\s+claim",
            allowed=(allow("not_outOfGas_iff_below_required", r"unsolved goals\s+frame claim : EthFrame",
                           "the same refusal: the refutation's proof, now of the claim, leaves its goal open"),)),
    Control("halted-not-out-of-gas", BUDGET,
            "      (observe {halted with gas}).stop = .outOfGas := by",
            "      (observe {halted with gas}).stop ≠ .outOfGas := by",
            "refused", "the halted frame at or above required claimed not out of gas (the counterexample to the iff)",
            "halted_path_outOfGas", r"Application type mismatch: The argument\s+rfl\s.*\.stop ≠\s+Stop\.outOfGas",
            allowed=(allow("not_outOfGas_iff_below_required", r"Application type mismatch: The argument\s+stop\s"),)),
    Control("nonvac-runWith-high-2^256", NONVAC,
            "required (slot0 σ) v ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 22177",
            "2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 22177",
            "refused", "runWith_high's companion with required replaced by 2 ^ 256: no gas fits",
            "runWith_high_nonvacuous", DECIDE_FALSE + r"2 \^ 256 ≤ 22177\s+is false"),
    Control("nonvac-processMessage-2^256", NONVAC,
            "required (slot0 σ) v ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 2378",
            "2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 2378",
            "refused", "processMessage_exact's companion with required replaced by 2 ^ 256",
            "processMessage_exact_nonvacuous", DECIDE_FALSE + r"2 \^ 256 ≤ 2378\s+is false"),
    Control("nonvac-frame-value-2^256", NONVAC,
            "msg.value ≠ 0 ∧ valueRequired ≤ g ∧ g < 2 ^ 64 ∧ g = 20",
            "msg.value ≠ 0 ∧ 2 ^ 256 ≤ g ∧ g < 2 ^ 64 ∧ g = 20",
            "refused", "frame_value's companion with valueRequired replaced by 2 ^ 256",
            "frame_value_nonvacuous", DECIDE_FALSE + r"2 \^ 256 ≤ 20\s+is false"),
    Control("nonvac-runWith-value-2^256", NONVAC,
            "v ≠ 0 ∧ v < 2 ^ 256 ∧ valueRequired ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 20",
            "v ≠ 0 ∧ v < 2 ^ 256 ∧ 2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 20",
            "refused", "runWith_value's companion with valueRequired replaced by 2 ^ 256",
            "runWith_value_nonvacuous", DECIDE_FALSE + r"2 \^ 256 ≤ 20\s+is false"),
    Control("nonvac-resources-G-2^256", NONVAC,
            "∃ call, SetCalls call ∧ G0 call < 2 ^ 64 ∧ G call < 2 ^ 64 ∧ G call = 2378 :=",
            "∃ call, SetCalls call ∧ G0 call < 2 ^ 64 ∧ 2 ^ 256 ≤ G call ∧ G call < 2 ^ 64 :=",
            "refused", "resources' companion with a call whose G is at least 2 ^ 256 and below 2 ^ 64",
            "resources_nonvacuous", DECIDE_FALSE + r"2 \^ 256 ≤ 2378\s+is false",
            allowed=(allow("resources_nonvacuous",
                           r"has type\s+G \(setCall 0#256 \[\]\) = 2378\s+but is expected to have type\s+G \(setCall 0#256 \[\]\) < 2 \^ 64",
                           "the same refusal: the witness's next field moves to the slot the mutation shifted"),)),
    Control("nonvac-resources-of-exact-2^256", NONVAC,
            "∃ call, Valid call ∧ G' call = 2378 :=",
            "∃ call, Valid call ∧ 2 ^ 256 ≤ G' call :=",
            "refused", "resources_of_exact's companion with a valid call at G at least 2 ^ 256 (hG bounds G below 2 ^ 64)",
            "resources_of_exact_nonvacuous", r"expected to have type\s+2 \^ 256 ≤ G \(setCall 0#256 \[\]\)"),
    Control("nonvac-runWith-low-at-required", NONVAC,
            "gas < required (slot0 σ) v ∧ Final.Target.runWith gas code (setCall v σ) = some obs ∧",
            "required (slot0 σ) v ≤ gas ∧ Final.Target.runWith gas code (setCall v σ) = some obs ∧",
            "refused", "runWith_low's companion with its gas claimed at or above required: 2377 is below 2378",
            "runWith_low_nonvacuous", DECIDE_FALSE + r"required \(slot0 \[\]\) 0#256 ≤ 2377\s+is false"),
    Control("nonvac-unsat-claimed", NONVAC,
            "theorem no_gas_from_2_256_below_2_64 : ¬ ∃ gas : Nat, 2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 := by",
            "theorem no_gas_from_2_256_below_2_64 : ∃ gas : Nat, 2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 := by",
            "refused", "the unsatisfiable hypothesis claimed satisfiable",
            "no_gas_from_2_256_below_2_64", r"⊢ ∃ gas, 2 \^ 256 ≤ gas ∧ gas < 2 \^ 64"),
    # The harness itself: mutants that fail for an unrelated reason are not credited as refusals.
    Control("meta-syntax-error", NONVAC,
            "required (slot0 σ) v ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 22177",
            "required (slot0 σ) v ≤ gas ∧ ∧ gas < 2 ^ 64 ∧ gas = 22177",
            "not-credited", "a syntax error in runWith_high_nonvacuous is no refusal of its claim",
            "runWith_high_nonvacuous", DECIDE_FALSE + r"2 \^ 256 ≤ 22177\s+is false",
            reason=r"unexpected token '∧'; expected term", reason_decl="runWith_high_nonvacuous"),
    Control("meta-imported-sibling-error", NONVAC,
            "import Verify.Gas.Path.W4Value\n",
            "import Verify.Gas.Path.W4Value\nimport Verify.Gas.Path.Controls.MetaSibling\n",
            "not-credited",
            "the mutant imports a sibling module whose compile fails with runWith_high_nonvacuous's own "
            "refusal (same lines, same message) under the sibling's path: no refusal of the mutant's claim",
            "runWith_high_nonvacuous", DECIDE_FALSE + r"2 \^ 256 ≤ 22177\s+is false",
            sibling=("required (slot0 σ) v ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 22177",
                     "2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 22177"),
            reason=r"object file '[^']*/Verify/Gas/Path/Controls/MetaSibling\.olean' of module "
                   r"Verify\.Gas\.Path\.Controls\.MetaSibling does not exist"),
    Control("meta-unknown-identifier", NONVAC,
            "⟨BitVec.ofNat 256 1, [], 22177, by decide +kernel, by decide, rfl, by decide +kernel⟩",
            "⟨BitVec.ofNat 256 1, [], noSuchGas, by decide +kernel, by decide, rfl, by decide +kernel⟩",
            "not-credited", "an unknown identifier in runWith_high_nonvacuous's witness is no refusal of its claim",
            "runWith_high_nonvacuous", DECIDE_FALSE + r"2 \^ 256 ≤ 22177\s+is false",
            reason=r"Unknown identifier .noSuchGas.", reason_decl="runWith_high_nonvacuous"),
]

if __name__ == "__main__":
    main(CONTROLS, sys.argv[1:])
