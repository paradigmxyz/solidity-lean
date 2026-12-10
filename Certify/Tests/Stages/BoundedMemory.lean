import Certify.Tests.Stages.Support
import Certify.Tests.Stages.KnownMemSupport
import SolidCore.Refinement.Solar.AssembleCtxMemExample

/-! # The execution route with bounded memory (`boundedMemory`)

`AssembleCtxMemExample.prog` stores at the offset its first calldata word names, an offset no
constant fixes, so its one block is in the memory bound's blocks. The route's assembly half
(`memAssembly`, what `certify_execution` runs on the final EVM IR before it composes the stages read
backwards) runs on the example's own certificate (`AssembleCtxMemExample.cx` and `kn`, written here as
the document `Ex.doc`, with the bound `Ex.mem`: slot 0, 96 bytes, block 0, block fuel 1), and on the
per-call premise `Ex.mem_runs`, proved here for every oracle and every call without calldata, storage
or value (its run ends within one block and reaches 96 bytes, as `AssembleCtxMemExample.reach_eq`
says of the call whose offset is 64): `check_ok`, `assembly` (every such call whose memory bound is
within `2 ^ 32` bytes runs the bytecode to SolarTV's result from its own gas
`callGasM cx.base mem call` on) and its non-vacuity companion. The companion searches the candidates
`runContexts` also searches (`nvCandidates`: here no ABI, so `nvCalls`) and keeps the first of the
premise's class, within `2 ^ 32` bytes, that succeeds within the bound's block fuel: the call without
value or data.

Refused: the route without its premise, a premise of another bound (the bound's base 128), a bound
that leaves block 0 out (the kernel's evaluation of `checkXM` is `false`, as
`AssembleCtxMemExample.outside_fails` says), a premise whose class no candidate is in although the
candidates succeed, and a program that reverts every call, on Counter's ABI (`vacuity`). -/

namespace Certify.Tests.Stages.BoundedMemory

open Lean Elab Command

/-- `certify_mem_assembly_of G p in N cert D (abi req)? (premise P)?`: `certify_mem_assembly` on the
`asm_cert` document `D`, a constant of type `Certify.Stages.AsmCertDoc`, rather than a file. -/
syntax (name := certifyMemAssemblyOf) "certify_mem_assembly_of " ident ident " in " ident &" cert " ident
  (&" abi " str)? (&" premise " ident)? : command

@[command_elab certifyMemAssemblyOf] def elabMemAssemblyOf : CommandElab := fun stx => do
  let `(certify_mem_assembly_of $gen $p in $ns cert $d $[abi $req?]? $[premise $prem?]?) := stx
    | throwUnsupportedSyntax
  let doc ← Certify.Stages.evalIn Certify.Stages.AsmCertDoc d.getId
  unless doc.route == .boundedMemory do
    Certify.Stages.refuse { kind := "input", message := "asm_cert: not the route boundedMemory" }
  let cands ← match req? with
    | some r => Certify.Stages.requestCalls r.getString
    | none => pure []
  Certify.Stages.memAssembly gen.getId ns.getId (gen.getId ++ p.getId) doc cands (prem?.map (·.getId))

end Certify.Tests.Stages.BoundedMemory

namespace Certify.Tests.Stages.BoundedMemory.Ex

open SolidCore.Refinement.Solar

/-- The example's program, as the final EVM IR. -/
def prog : SolarTV.EVM.Program.Program := AssembleCtxMemExample.prog

/-- Its bytecode, `AssembleCtxMemExample.code`. -/
def bytecode : List Nat := AssembleCtxMemExample.code.data.toList.map (·.toNat)

/-- The memory bound: slot 0, 96 bytes and 32 per word, block 0, one block of fuel. -/
def mem : Verify.Gas.Mem.MemBound :=
  { slots := [0], base := 96, perWord := 32, blocks := [0], entry := 1, body := 0, exit := 0 }

/-- The example's certificate (`AssembleCtxMemExample.cx`, `kn`) and `mem`, as an `asm_cert`
document of the route `boundedMemory`. -/
def doc : Certify.Stages.AsmCertDoc :=
  { route := .boundedMemory, calls := false, creates := false,
    cert := { offsets := [0], needs := [], top := some 96, turned := [], costs := [7], types := [],
              rets := [], env := false, reads := false, maxs := [0], knowns := some [[]] },
    ctxs := some [[{ need := 0, max := 0, types := [], labs := [], succ := [], rets := [] }]],
    mem := some mem }

/-- The calls without calldata, storage or value of value `v`. -/
def Vat (v : Nat) (call : SolarTV.Call) : Prop :=
  call.calldata.size = 0 ∧ call.storage.isEmpty = true ∧ call.callvalue = v

instance (v : Nat) : DecidablePred (Vat v) := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The premise's class: no calldata, storage or value. -/
def V (call : SolarTV.Call) : Prop := Vat 0 call

instance : DecidablePred V := fun c => inferInstanceAs (Decidable (Vat 0 c))

/-- **The per-call premise**, for every oracle: a call of `V` runs `prog` to its end within the
bound's block fuel and reaches at most its `memTop`, 96 bytes. -/
theorem mem_runs (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (h : V call) :
    Certify.Stages.MemRoute.MemRuns o call prog mem := by
  -- The call is the one without calldata or storage of the literal value, on which prog's run,
  -- for every oracle, ends within the bound's block fuel and reaches 96 bytes: both evaluate.
  rcases call with ⟨⟨cd⟩, w, s⟩
  obtain ⟨h1, h2, h3⟩ := h
  have hc : cd = #[] := Array.eq_empty_of_size_eq_zero h1
  have hs : s = [] := List.isEmpty_iff.mp h2
  subst hc hs h3
  exact ⟨⟨_, rfl⟩, Nat.le_of_ble_eq_true rfl⟩

/-- A bound of another `memTop`, 128 bytes: `mem_runs` does not state it. (Another block fuel
would not do: `prog` halts in its first block, so every fuel from 1 on gives the same `MemRuns`.) -/
def doc128 : Certify.Stages.AsmCertDoc := { doc with mem := some { mem with base := 128 } }

/-- A bound that leaves block 0, the store at a calldata offset, out. -/
def memOut : Verify.Gas.Mem.MemBound := { mem with blocks := [] }

def docOut : Certify.Stages.AsmCertDoc := { doc with mem := some memOut }

/-- The premise at `memOut`, whose block fuel and `memTop` are `mem`'s. -/
theorem mem_runs_out (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (h : V call) :
    Certify.Stages.MemRoute.MemRuns o call prog memOut :=
  mem_runs o call h

/-- A class no candidate is in: no calldata or storage, and the value 5. -/
def V5 (call : SolarTV.Call) : Prop := Vat 5 call

instance : DecidablePred V5 := fun c => inferInstanceAs (Decidable (Vat 5 c))

theorem mem_runs5 (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (h : V5 call) :
    Certify.Stages.MemRoute.MemRuns o call prog mem := by
  -- The call is the one without calldata or storage of the literal value, on which prog's run,
  -- for every oracle, ends within the bound's block fuel and reaches 96 bytes: both evaluate.
  rcases call with ⟨⟨cd⟩, w, s⟩
  obtain ⟨h1, h2, h3⟩ := h
  have hc : cd = #[] := Array.eq_empty_of_size_eq_zero h1
  have hs : s = [] := List.isEmpty_iff.mp h2
  subst hc hs h3
  exact ⟨⟨_, rfl⟩, Nat.le_of_ble_eq_true rfl⟩

end Certify.Tests.Stages.BoundedMemory.Ex

certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Ex prog in BM.X
  cert Certify.Tests.Stages.BoundedMemory.Ex.doc
  premise Certify.Tests.Stages.BoundedMemory.Ex.mem_runs

certify_axioms BM.X.check_ok

certify_axioms BM.X.premise

certify_axioms BM.X.assembly

certify_axioms BM.X.assembly_nonvacuous

certify_axioms SolidCore.Refinement.Solar.AssembleCtxMemExample.forward_of_checkXM_nonvacuous

-- The route read the bound and its block, its certificate is the example's, and the companion's
-- call is the first of nvCalls in the premise's class, without value or data.
example : BM.X.mem = Certify.Tests.Stages.BoundedMemory.Ex.mem := rfl
example : BM.X.D = [0] := rfl
example : BM.X.cx = SolidCore.Refinement.Solar.AssembleCtxMemExample.cx := rfl
example : BM.X.kn = SolidCore.Refinement.Solar.AssembleCtxMemExample.kn := rfl
#guard BM.X.nv_call.callvalue == 0 && BM.X.nv_call.calldata.size == 0
-- The test has something to test: block 0 stores at an offset no constant fixes, so the same
-- program and certificate are refused when no block may reach dynamic memory.
example : SolidCore.Refinement.Solar.AssembleCtxMem.checkXM [] SolidCore.Refinement.Solar.AssembleCtxMemExample.prog
    SolidCore.Refinement.Solar.AssembleCtxMemExample.code SolidCore.Refinement.Solar.AssembleCtxMemExample.cx
    SolidCore.Refinement.Solar.AssembleCtxMemExample.kn = false :=
  SolidCore.Refinement.Solar.AssembleCtxMemExample.outside_fails

certify_expect_failure "the route boundedMemory needs its per-call premise" in
certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Ex prog in BMNeg1.X
  cert Certify.Tests.Stages.BoundedMemory.Ex.doc

certify_expect_failure "does not have the type" in
certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Ex prog in BMNeg2.X
  cert Certify.Tests.Stages.BoundedMemory.Ex.doc128
  premise Certify.Tests.Stages.BoundedMemory.Ex.mem_runs

certify_expect_failure "checkXM" in
certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Ex prog in BMNeg3.X
  cert Certify.Tests.Stages.BoundedMemory.Ex.docOut
  premise Certify.Tests.Stages.BoundedMemory.Ex.mem_runs_out

-- The premise's class bites: the call without value or data succeeds within the bound's block fuel
-- and its memory bound is within 2 ^ 32 bytes, but the class asks for the value 5, which no candidate
-- has: no companion.
#guard
  let call := Certify.Stages.candCall 0 []
  Certify.Stages.endsWithSuccess Certify.Tests.Stages.BoundedMemory.Ex.prog call
      (Verify.Gas.Mem.blockFuel Certify.Tests.Stages.BoundedMemory.Ex.mem call) &&
    decide (Verify.Gas.Mem.memTop Certify.Tests.Stages.BoundedMemory.Ex.mem call ≤ 2 ^ 32)

-- `maxs` restates the contexts' maxima (here `[0]`), also for a document built here rather than read:
-- an empty list and a higher maximum are refused before the checker runs.
namespace Certify.Tests.Stages.BoundedMemory.Ex

def docMaxsEmpty : Certify.Stages.AsmCertDoc := { doc with cert := { doc.cert with maxs := [] } }

def docMaxsHigh : Certify.Stages.AsmCertDoc := { doc with cert := { doc.cert with maxs := [1] } }

end Certify.Tests.Stages.BoundedMemory.Ex

certify_expect_failure "maxs [] is not each block's largest context max [0]" in
certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Ex prog in BMNegMaxs0.X
  cert Certify.Tests.Stages.BoundedMemory.Ex.docMaxsEmpty
  premise Certify.Tests.Stages.BoundedMemory.Ex.mem_runs

certify_expect_failure "maxs [1] is not each block's largest context max [0]" in
certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Ex prog in BMNegMaxs1.X
  cert Certify.Tests.Stages.BoundedMemory.Ex.docMaxsHigh
  premise Certify.Tests.Stages.BoundedMemory.Ex.mem_runs

certify_expect_failure "asm_cert: the route boundedMemory: no candidate call" in
certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Ex prog in BMNeg4.X
  cert Certify.Tests.Stages.BoundedMemory.Ex.doc
  premise Certify.Tests.Stages.BoundedMemory.Ex.mem_runs5

-- A program that reverts every call, with solar's boundedMemory example as its certificate and a
-- premise about it, and Counter's ABI calls as the candidates. The search asks the premise's class
-- only of a call that succeeds, and none does here.
namespace Certify.Tests.Stages.BoundedMemory.Tiny

def bytecode : List Nat := [0x5f, 0x5f, 0xfd]

def evm1 : SolarTV.EVM.Program.Program :=
  { blocks := [[.op (.stack (.push 0)), .op (.stack (.push 0)), .revert]] }

/-- Solar's example bound. -/
def mem0 : Verify.Gas.Mem.MemBound :=
  { slots := [3], base := 128, perWord := 32, blocks := [1], entry := 3, body := 1, exit := 0 }

/-- A premise over the calls with empty calldata. -/
theorem empty_runs (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (h : call.calldata.size = 0 ∧ False) :
    Certify.Stages.MemRoute.MemRuns o call evm1 mem0 := h.2.elim

-- The program's manifest: the stage and the bytecode a certificate for it names.
namespace Manifest

def stages : List (String × String × String × String) :=
  [("Evm1", "evm1", "test", String.ofList (List.replicate 64 '1'))]

def bytecodeHex : String := "5f5ffd"

def bytecodeSha256 : String := Certify.Sha256.hexDigest ⟨#[0x5f, 0x5f, 0xfd]⟩

end Manifest

-- Solar's boundedMemory example, restated for the program's stage and the bytecode.
#eval Certify.Tests.Stages.KnownMem.retarget "Certify/Tests/fixtures/v2.5/asm_cert_bounded_memory.json"
  ".lake/build/certify-tests/bounded-memory-tiny/evm1.json" "Evm1.json"
  (String.ofList (List.replicate 64 '1')) bytecode

end Certify.Tests.Stages.BoundedMemory.Tiny

certify_expect_failure "asm_cert: the route boundedMemory: no candidate call" in
certify_mem_assembly Certify.Tests.Stages.BoundedMemory.Tiny evm1 in BMV.X
  from ".lake/build/certify-tests/bounded-memory-tiny/evm1.json"
  abi "Certify/Tests/Stages/fixtures/counter_request_run_contexts.json"
  premise Certify.Tests.Stages.BoundedMemory.Tiny.empty_runs

-- The premise's call class is decided on whatever form the premise's type gives it. A program that
-- stops at once, on every call: its run ends in its first block and reaches no memory, so the premise
-- holds of every call, and each class below that the candidates are in gives the companion.
namespace Certify.Tests.Stages.BoundedMemory.Stop

open SolidCore.Refinement.Solar

/-- STOP. -/
def prog : SolarTV.EVM.Program.Program := { blocks := [[.stop]] }

/-- Its bytecode is empty: the code's implicit final STOP. -/
def bytecode : List Nat := []

/-- Slot 0, 96 bytes, block 0, one block of fuel. -/
def mem : Verify.Gas.Mem.MemBound :=
  { slots := [0], base := 96, perWord := 32, blocks := [0], entry := 1, body := 0, exit := 0 }

/-- Its certificate: one block at offset 0, one item, one context. -/
def doc : Certify.Stages.AsmCertDoc :=
  { route := .boundedMemory, calls := false, creates := false,
    cert := { offsets := [0], needs := [], top := some 96, turned := [], costs := [1], types := [],
              rets := [], env := false, reads := false, maxs := [0], knowns := some [[]] },
    ctxs := some [[{ need := 0, max := 0, types := [], labs := [], succ := [], rets := [] }]],
    mem := some mem }

theorem fuel_one (call : SolarTV.Call) : Verify.Gas.Mem.blockFuel mem call = 1 := by
  simp [Verify.Gas.Mem.blockFuel, Verify.Gas.Mem.fuelAt, mem]

/-- Every call, for every oracle, stops in the first block and reaches no memory. -/
theorem runs (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) :
    Certify.Stages.MemRoute.MemRuns o call prog mem := by
  unfold Certify.Stages.MemRoute.MemRuns
  rw [fuel_one]
  exact ⟨⟨_, rfl⟩, Nat.le_trans (Nat.le_of_eq (show _ = 0 from rfl)) (Nat.zero_le _)⟩

/-- The class written inline as a lambda. -/
theorem runs_lambda : ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call), (fun _ => True) call →
    Certify.Stages.MemRoute.MemRuns o call prog mem := fun o call _ => runs o call

/-- The class the literal proposition `True`. -/
theorem runs_true : ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call), True →
    Certify.Stages.MemRoute.MemRuns o call prog mem := fun o call _ => runs o call

/-- The same class, named. -/
def Good (_ : SolarTV.Call) : Prop := True

theorem runs_good : ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call), Good call →
    Certify.Stages.MemRoute.MemRuns o call prog mem := fun o call _ => runs o call

/-- An equality: no value (the first candidate, with value, is not in it). -/
theorem runs_eq : ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call), call.callvalue = 0 →
    Certify.Stages.MemRoute.MemRuns o call prog mem := fun o call _ => runs o call

/-- A conjunction: no value and no data. -/
theorem runs_and : ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call),
    call.callvalue = 0 ∧ call.calldata.size = 0 → Certify.Stages.MemRoute.MemRuns o call prog mem :=
  fun o call _ => runs o call

/-- A named class no call is in. -/
def NoCall (_ : SolarTV.Call) : Prop := False

theorem runs_none : ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call), NoCall call →
    Certify.Stages.MemRoute.MemRuns o call prog mem := fun _ _ h => h.elim

/-- A class with no decidable form: a statement about every number. -/
theorem runs_undecidable : ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call),
    (∀ n : Nat, n + call.callvalue = call.callvalue + n) → Certify.Stages.MemRoute.MemRuns o call prog mem :=
  fun o call _ => runs o call

end Certify.Tests.Stages.BoundedMemory.Stop

certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Stop prog in BMT.Lambda
  cert Certify.Tests.Stages.BoundedMemory.Stop.doc
  premise Certify.Tests.Stages.BoundedMemory.Stop.runs_lambda

certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Stop prog in BMT.True
  cert Certify.Tests.Stages.BoundedMemory.Stop.doc
  premise Certify.Tests.Stages.BoundedMemory.Stop.runs_true

certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Stop prog in BMT.Good
  cert Certify.Tests.Stages.BoundedMemory.Stop.doc
  premise Certify.Tests.Stages.BoundedMemory.Stop.runs_good

certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Stop prog in BMT.Eq
  cert Certify.Tests.Stages.BoundedMemory.Stop.doc
  premise Certify.Tests.Stages.BoundedMemory.Stop.runs_eq

certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Stop prog in BMT.And
  cert Certify.Tests.Stages.BoundedMemory.Stop.doc
  premise Certify.Tests.Stages.BoundedMemory.Stop.runs_and

certify_axioms BMT.Lambda.assembly_nonvacuous

certify_axioms BMT.True.assembly_nonvacuous

certify_axioms BMT.Good.assembly_nonvacuous

certify_axioms BMT.Eq.assembly_nonvacuous

certify_axioms BMT.And.assembly_nonvacuous

-- The classes of every call take the first candidate, with value 1 and no data; the equality and the
-- conjunction skip it and take the call without value or data.
#guard BMT.Lambda.nv_call.callvalue == 1 && BMT.True.nv_call.callvalue == 1 &&
  BMT.Good.nv_call.callvalue == 1
#guard BMT.Eq.nv_call.callvalue == 0 && BMT.Eq.nv_call.calldata.size == 0 &&
  BMT.And.nv_call.callvalue == 0 && BMT.And.nv_call.calldata.size == 0

-- A named class that no candidate is in is still refused as vacuous.
certify_expect_failure "asm_cert: the route boundedMemory: no candidate call" in
certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Stop prog in BMT.None
  cert Certify.Tests.Stages.BoundedMemory.Stop.doc
  premise Certify.Tests.Stages.BoundedMemory.Stop.runs_none

-- A class that cannot be decided is the premise's refusal, not vacuity.
certify_expect_failure "call class cannot be decided at the candidate call" in
certify_mem_assembly_of Certify.Tests.Stages.BoundedMemory.Stop prog in BMT.Undecidable
  cert Certify.Tests.Stages.BoundedMemory.Stop.doc
  premise Certify.Tests.Stages.BoundedMemory.Stop.runs_undecidable
