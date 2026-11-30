#!/usr/bin/env python3
"""Controls for Verify/Gas/Path: each mutation is one textual change to a module, compiled alone
against the unmutated dependencies, proofs unchanged. A mutation must be refused (lean exits 1
with an error at the mutated claim); a positive control must compile.

controls.py ROOT OUT_DIR: ROOT is the solidity-lean checkout, OUT_DIR gets one .lean and one .log
per control and summary.json. Each compile runs as "lake env lean" inside the caller's memory cap.
"""
import json, pathlib, subprocess, sys

W4 = "Verify/Gas/Path/W4.lean"
BUDGET = "Verify/Gas/Path/Budget.lean"
W4PUB = "Verify/Gas/Path/W4Published.lean"
W4VALUE = "Verify/Gas/Path/W4Value.lean"
NONVAC = "Verify/Gas/Path/Nonvacuous.lean"
PUBNONVAC = "Verify/Gas/Path/W4PublishedNonvacuous.lean"

CONTROLS = [
    # (name, file, old, new, expect_refused, why)
    ("positive-w4", W4, None, None, False, "the module as committed"),
    ("positive-budget", BUDGET, None, None, False, "the module as committed"),
    ("required-one-less", W4,
     "(hreq : required (slot0 σ) v ≤ gas) :\n    Final.Target.runWith gas code (setCall v σ) = some (setObs v σ)",
     "(hreq : required (slot0 σ) v - 1 ≤ gas) :\n    Final.Target.runWith gas code (setCall v σ) = some (setObs v σ)",
     True, "success claimed from required - 1 on"),
    ("charged-swapped-with-required", W4,
     "evm.1.gas = gas - charged (slot0 σ) v := by",
     "evm.1.gas = gas - required (slot0 σ) v := by",
     True, "the frame's gas left claimed as gas - required"),
    ("sstore-min-is-cost-required", W4,
     "def required (o v : U256) : Nat := 77 + max 2301 (sstoreCost .fusaka o o v true)",
     "def required (o v : U256) : Nat := 77 + sstoreCost .fusaka o o v true",
     True, "SSTORE's admission taken as its price (2300 sentry ignored) in required"),
    ("sstore-min-is-cost-spec", W4,
     "(g : Nat) (hB : 2378 ≤ g) (hC : 77 + price msg v st cold ≤ g) :\n    SpecG",
     "(g : Nat) (hB : 77 ≤ g) (hC : 77 + price msg v st cold ≤ g) :\n    SpecG",
     True, "the write path specified from 77 + price alone, without the sentry's 2301"),
    ("sstore-min-is-cost-debit", W4,
     "⟨max 2301 (sstoreCost .fusaka o o v true), sstoreCost .fusaka o o v true⟩, ⟨0, 0⟩]",
     "⟨sstoreCost .fusaka o o v true, sstoreCost .fusaka o o v true⟩, ⟨0, 0⟩]",
     True, "SSTORE's debit with its price as its minimum"),
    ("noop-succeeds-at-charged", W4,
     "      Final.Target.runWith 2378 code (setCall (slot0 σ) σ) = some (setObs (slot0 σ) σ) := by\n  refine ⟨fun obs h => (runWith_low _ σ 2277 (by rw [required_eq]; simp) obs h).1,\n    runWith_high _ σ 2378 (by rw [required_eq]; simp)⟩",
     "      Final.Target.runWith 2277 code (setCall (slot0 σ) σ) = some (setObs (slot0 σ) σ) := by\n  refine ⟨fun obs h => (runWith_low _ σ 2277 (by rw [required_eq]; simp) obs h).1,\n    runWith_high _ σ 2277 (by rw [required_eq]; simp)⟩",
     True, "the no-op rewrite claimed to succeed at its charged 2277"),
    ("state-unchanged-frame", W4,
     "s.gas = g - (77 + price msg v st cold) ∧ s.state = st' ∧ s.substate = written msg v st ss := by",
     "s.gas = g - (77 + price msg v st cold) ∧ s.state = st ∧ s.substate = written msg v st ss := by",
     True, "the frame's state claimed unchanged across the write"),
    ("state-unchanged-spec", W4,
     "(Halted false .empty (g - (77 + price msg v st cold)) st' (written msg v st ss)) := by",
     "(Halted false .empty (g - (77 + price msg v st cold)) st (written msg v st ss)) := by",
     True, "the write path's halt claimed with the state before the write"),
    ("required-eq-charged", W4,
     "theorem required_ne_charged (o : U256) : required o o ≠ charged o o := by",
     "theorem required_ne_charged (o : U256) : required o o = charged o o := by",
     True, "required claimed equal to charged on the no-op rewrite"),
    ("positive-w4published", W4PUB, None, None, False, "the module as committed"),
    ("positive-w4value", W4VALUE, None, None, False, "the module as committed"),
    ("compiled-one-below", W4PUB,
     "theorem compiled_exact : ∃ c, Lowering.contract? = .ok c ∧ Compiled S c Shape.code Valid G := by",
     "theorem compiled_exact : ∃ c, Lowering.contract? = .ok c ∧\n    Compiled S c Shape.code Valid (fun call => G call - 1) := by",
     True, "the published w4's Compiled claimed at G - 1"),
    ("resources-one-below", W4PUB,
     "theorem resources_exact : ∃ c, Lowering.contract? = .ok c ∧ Resources S c Shape.code Valid G := by",
     "theorem resources_exact : ∃ c, Lowering.contract? = .ok c ∧\n    Resources S c Shape.code Valid (fun call => G call - 1) := by",
     True, "the published w4's Resources claimed at G - 1"),
    ("refutation-at-G", W4PUB,
     "    ¬ Resources S c Shape.code Valid (fun call => G call - 1) := by",
     "    ¬ Resources S c Shape.code Valid G := by",
     True, "Resources claimed to fail at G itself"),
    ("value-path-19", W4VALUE,
     "def valueRequired : Nat := 20",
     "def valueRequired : Nat := 19",
     True, "the value path's required gas one less"),
    ("positive-nonvacuous", NONVAC, None, None, False, "the module as committed"),
    ("positive-published-nonvacuous", PUBNONVAC, None, None, False, "the module as committed"),
    ("nonvac-runWith-high-2^256", NONVAC,
     "required (slot0 σ) v ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 22177",
     "2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 22177",
     True, "runWith_high's companion with required replaced by 2 ^ 256: no gas fits"),
    ("nonvac-processMessage-2^256", NONVAC,
     "required (slot0 σ) v ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 2378",
     "2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 2378",
     True, "processMessage_exact's companion with required replaced by 2 ^ 256"),
    ("nonvac-frame-value-2^256", NONVAC,
     "msg.value ≠ 0 ∧ valueRequired ≤ g ∧ g < 2 ^ 64 ∧ g = 20",
     "msg.value ≠ 0 ∧ 2 ^ 256 ≤ g ∧ g < 2 ^ 64 ∧ g = 20",
     True, "frame_value's companion with valueRequired replaced by 2 ^ 256"),
    ("nonvac-runWith-value-2^256", NONVAC,
     "v ≠ 0 ∧ v < 2 ^ 256 ∧ valueRequired ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 20",
     "v ≠ 0 ∧ v < 2 ^ 256 ∧ 2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 20",
     True, "runWith_value's companion with valueRequired replaced by 2 ^ 256"),
    ("nonvac-resources-G-2^256", NONVAC,
     "∃ call, SetCalls call ∧ G0 call < 2 ^ 64 ∧ G call < 2 ^ 64 ∧ G call = 2378 :=",
     "∃ call, SetCalls call ∧ G0 call < 2 ^ 64 ∧ 2 ^ 256 ≤ G call ∧ G call < 2 ^ 64 :=",
     True, "resources' companion with a call whose G is at least 2 ^ 256 and below 2 ^ 64"),
    ("nonvac-resources-of-exact-2^256", NONVAC,
     "∃ call, Valid call ∧ G' call = 2378 :=",
     "∃ call, Valid call ∧ 2 ^ 256 ≤ G' call :=",
     True, "resources_of_exact's companion with a valid call at G at least 2 ^ 256 (hG bounds G below 2 ^ 64)"),
    ("nonvac-unsat-claimed", NONVAC,
     "theorem no_gas_from_2_256_below_2_64 : ¬ ∃ gas : Nat, 2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 := by",
     "theorem no_gas_from_2_256_below_2_64 : ∃ gas : Nat, 2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 := by",
     True, "the unsatisfiable hypothesis claimed satisfiable"),
    ("nonvac-compiled-gas-2^256", PUBNONVAC,
     "theorem compiled_exact_nonvacuous :\n    ∃ (c : SolidCore.Solidity.TypeCheck.CheckedContract) (call call' call'' : Call)\n      (gas gas' gas'' : Nat),\n      Lowering.contract? = .ok c ∧\n      Valid call ∧ G call < 2 ^ 64 ∧ G call ≤ gas ∧ gas < 2 ^ 256 ∧ gas = 2378 ∧",
     "theorem compiled_exact_nonvacuous :\n    ∃ (c : SolidCore.Solidity.TypeCheck.CheckedContract) (call call' call'' : Call)\n      (gas gas' gas'' : Nat),\n      Lowering.contract? = .ok c ∧\n      Valid call ∧ G call < 2 ^ 64 ∧ 2 ^ 256 ≤ gas ∧ gas < 2 ^ 256 ∧ gas = 2378 ∧",
     True, "compiled_exact's companion with G replaced by 2 ^ 256: no gas below 2 ^ 256 fits"),
    ("nonvac-compiled-invalid-value", PUBNONVAC,
     "theorem compiled_exact_nonvacuous :\n    ∃ (c : SolidCore.Solidity.TypeCheck.CheckedContract) (call call' call'' : Call)\n      (gas gas' gas'' : Nat),\n      Lowering.contract? = .ok c ∧\n      Valid call ∧ G call < 2 ^ 64 ∧ G call ≤ gas ∧ gas < 2 ^ 256 ∧ gas = 2378 ∧\n      Valid call' ∧ G call' < 2 ^ 64 ∧ G call' ≤ gas' ∧ gas' < 2 ^ 256 ∧ gas' = 22177 ∧\n      Valid call'' ∧ call''.callvalue ≠ 0 ∧",
     "theorem compiled_exact_nonvacuous :\n    ∃ (c : SolidCore.Solidity.TypeCheck.CheckedContract) (call call' call'' : Call)\n      (gas gas' gas'' : Nat),\n      Lowering.contract? = .ok c ∧\n      Valid call ∧ G call < 2 ^ 64 ∧ G call ≤ gas ∧ gas < 2 ^ 256 ∧ gas = 2378 ∧\n      Valid call' ∧ G call' < 2 ^ 64 ∧ G call' ≤ gas' ∧ gas' < 2 ^ 256 ∧ gas' = 22177 ∧\n      Valid call'' ∧ 2 ^ 256 ≤ call''.callvalue ∧",
     True, "compiled_exact's companion with a value the published Valid excludes (v < 2 ^ 256)"),
    ("iff-claimed", BUDGET,
     "theorem not_outOfGas_iff_below_required (frame : EthFrame) : ¬ OutOfGasIffBelowRequired := by",
     "theorem not_outOfGas_iff_below_required (frame : EthFrame) : OutOfGasIffBelowRequired := by",
     True, "the refuted claim: out of gas iff below required"),
]


def main():
    root, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    results = []
    for name, rel, old, new, refused, why in CONTROLS:
        text = (root / rel).read_text()
        if old is not None:
            if text.count(old) != 1:
                results.append({"name": name, "error": "mutation site not found exactly once"})
                continue
            text = text.replace(old, new)
        src = out / f"{name}.lean"
        src.write_text(text)
        p = subprocess.run(["lake", "env", "lean", str(src.resolve())], cwd=root,
                           capture_output=True, text=True)
        log = p.stdout + p.stderr
        (out / f"{name}.log").write_text(log)
        errors = [l for l in log.splitlines() if ": error" in l]
        ok = (p.returncode != 0 and errors) if refused else p.returncode == 0
        results.append({"name": name, "file": rel, "why": why, "expect": "refused" if refused else "accepted",
                        "exit": p.returncode, "first_error": errors[0] if errors else None,
                        "errors": len(errors), "pass": bool(ok)})
        print(name, "exit", p.returncode, "PASS" if ok else "FAIL", (errors[0] if errors else "")[:160])
    (out / "summary.json").write_text(json.dumps(results, indent=1) + "\n")
    bad = [r for r in results if not r.get("pass")]
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
