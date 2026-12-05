import SolidCore.Refinement.KernelRfl
import SolidCore.Refinement.KernelTable
import SolidCore.Refinement.Solar.AssembleTraceCreateWitness
import SolidCore.Solidity.Checked
import SolidCore.Solidity.Interface

/-!
# Factory.make's checked core, from the pinned Solidity AST

`AssembleTraceCreateWitness.make_witness_real` takes the checked contract as a parameter, with
premises on its `make` function. Here they are discharged for the contract SolidCore's checker
builds from the pinned fixture, so the witness speaks of the real source.

* `CreateFactory2.importedSourceUnit` is solidity-lean's importer output
  (`scripts/solc_ast_to_lean_source.py --body-only`, solc 0.8.35) for the fixture `Factory2.sol`,
  verbatim but for its namespace (`Generated` is `CreateFactory2`).
* `contract?` is the certify pipeline's checked contract (`TypeCheck.CheckedInput.contract`,
  as the corpus modules build it): type checking, source type resolution and lowering.
* The checker and the lowering recurse by well-founded recursion, which the kernel does not unfold
  by reduction. `kernel_rfl` (`SolidCore.Refinement.KernelRfl`) rewrites every such definition
  `d` the term reaches by its copy, with `d = d.kclone` proved from `WellFounded.fix_eq` (the
  fixpoint's equation, by `Kernel.fix_eq_unroll`) and congruence, and the kernel evaluates the
  copy. The two selectors the checker hashes come from a table (`selector_eq`), each checked by
  Keccak-256 in the kernel on its own (`selMake_eq`, `selSeven_eq`).
* `shape_eq`: the checked contract exists and its core is `coreLit`; `execCore_eq`: the
  unchecked lowering `Executable.SourceUnit.toCoreContract?` gives the same core;
  `accepted_eq`: the importer's own acceptance flag is `true`.
* `make_fn`: in that core, `make(uint256)`'s selector `0x516517ab` finds a function with
  every premise of `make_witness_real`.
* `make_witness_real_src` (headline): `make_witness_real` on the checked core, no premises left.
-/

open SolidCore.Solidity

namespace SolidCore
namespace Solidity
namespace SolcAstImport
namespace CreateFactory2

def importedSourceName : String := "Factory2.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Child"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "seven",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.literal (Literal.number "7")))]) })] }

def importedContractDecl1 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Factory"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "make",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "s", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.address false, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.callWithOptions (Expr.newExpr (Ty.user ({ segments := ["Child"] })) []) [CallOption.named "salt" (Expr.call (Expr.typeName (Ty.bytesN 32)) [Arg.positional (Expr.ident "s")])] [])]))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl1

def importedContracts : List ContractDecl :=
  [importedContractDecl0, importedContractDecl1]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.0", SourceItem.contract importedContractDecl0, SourceItem.contract importedContractDecl1] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end CreateFactory2
end SolcAstImport
end Solidity
end SolidCore

namespace SolidCore.Refinement.Solar.AssembleTraceCreateSource

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm SolidCore.Refinement.Evm.Logic
open SolidCore.Refinement.Solar.AssembleTraceCreateBytes
open SolidCore.Refinement.Solar.AssembleTraceCreateEnd
open SolidCore.Refinement.Solar.AssembleTraceCreateConcrete
open SolidCore.Refinement.Solar.AssembleTraceCreateWitness
open SolidCore.Solidity.Source (byteArrayToBytes u256ToWord)
open SolidCore.Refinement.TraceCreate
open SolidCore.Solidity.Source (Contract Context FunctionDef BindingDecl buildCreateRequest)
open EvmCompiler.Simulation
open SolidCore.Refinement.Solar.AssembleTraceCreateCompose (makeCall)

/-! ## The selectors -/

/-- `make(uint256)`'s selector, by Keccak-256 of its signature. -/
def selMake : SolidCore.Solidity.Shared.Word :=
  SolidCore.Solidity.Source.ABI.selectorFromSignature "make(uint256)"

kernel_rfl selMake_eq selMake 0x516517ab

/-- `seven()`'s selector (Child's one function), by Keccak-256 of its signature. -/
def selSeven : SolidCore.Solidity.Shared.Word :=
  SolidCore.Solidity.Source.ABI.selectorFromSignature "seven()"

kernel_rfl selSeven_eq selSeven 0x78710d37

/-- `ABI.selectorFromSignature`, with the fixture's two signatures by table. -/
def selectorTable : String → SolidCore.Solidity.Shared.Word :=
  SolidCore.Refinement.KernelTable.tableOr SolidCore.Solidity.Source.ABI.selectorFromSignature
    [("make(uint256)", 0x516517ab), ("seven()", 0x78710d37)]

theorem selector_eq : SolidCore.Solidity.Source.ABI.selectorFromSignature = selectorTable :=
  SolidCore.Refinement.KernelTable.eq_tableOr ⟨selMake_eq, selSeven_eq, trivial⟩

/-! ## The checked core -/

/-- SolidCore's core of `Factory`, as `#eval` prints it: `make` and its internal twin. -/
def coreLit : Contract :=
  { storageFields := [],
    immutableFields := [],
    eventDecls := [],
    errorDecls := [],
    functions := [{ name := "make",
                    selector? := some 1365579691,
                    payable := false,
                    params := [{ name := "s", ty := .uint256, isStorageRef := false }],
                    paramAbiCleanups := [.uint 256],
                    returns := [{ name := "_ret0", ty := .address, isStorageRef := false }],
                    body := .block
                      [.assign (.var "s") (.castOp .uintCleanup 256 (.var "s")),
                       .skip,
                       .block [.returnValues [.contractCreate "Child" (.encode .plain none [] [] [])
                         (.word 0) (some (.castOp (.fixedBytes 32) 32 (.var "s"))) true]]],
                    dispatchId? := none },
                  { name := "__internal_make(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                    selector? := none,
                    payable := false,
                    params := [{ name := "s", ty := .uint256, isStorageRef := false }],
                    paramAbiCleanups := [.uint 256],
                    returns := [{ name := "_ret0", ty := .address, isStorageRef := false }],
                    body := .block
                      [.assign (.var "s") (.castOp .uintCleanup 256 (.var "s")),
                       .skip,
                       .block [.returnValues [.contractCreate "Child" (.encode .plain none [] [] [])
                         (.word 0) (some (.castOp (.fixedBytes 32) 32 (.var "s"))) true]]],
                    dispatchId? := none }] }

/-- SolidCore's checked `Factory` of the fixture, as the certify pipeline builds it. -/
def contract? : Except SolidCore.Solidity.TypeCheck.TypeError SolidCore.Solidity.TypeCheck.CheckedContract :=
  SolidCore.Solidity.TypeCheck.CheckedInput.contract
    SolidCore.Solidity.SolcAstImport.CreateFactory2.importedSourceUnit "Factory"

/-- The checked contract's core, when `Factory` type checks. -/
def shape? : Option Contract :=
  match contract? with
  | .ok c => some c.core
  | .error _ => none

-- `shape_eq : shape? = some coreLit`: `Factory` type checks and its checked core is `coreLit`.
kernel_rfl shape_eq shape? (some coreLit) using selector_eq

/-- The unchecked lowering of `Factory`. -/
def execCore? : Option Contract :=
  SolidCore.Solidity.Executable.SourceUnit.toCoreContract?
    SolidCore.Solidity.SolcAstImport.CreateFactory2.importedSourceUnit "Factory"

-- `execCore_eq : execCore? = some coreLit`.
kernel_rfl execCore_eq execCore? (some coreLit) using selector_eq

-- `accepted_eq : importedContractAccepted = true`: the importer's acceptance flag.
kernel_rfl accepted_eq SolidCore.Solidity.SolcAstImport.CreateFactory2.importedContractAccepted true
  using selector_eq

/-- `Factory` type checks. -/
theorem contract_ok : ∃ c, contract? = .ok c := by
  have h := shape_eq
  unfold shape? at h
  cases hc : contract? with
  | ok c => exact ⟨c, rfl⟩
  | error _ => rw [hc] at h; simp at h

/-- The checked contract's core is `coreLit`. -/
theorem core_of {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c) :
    c.core = coreLit := by
  have h := shape_eq
  unfold shape? at h
  rw [hc] at h
  exact Option.some.inj h

/-- `coreLit`'s function by `make(uint256)`'s selector is `makeFn`. -/
theorem coreLit_find : coreLit.findFunctionBySelector? 0x516517ab = some makeFn := by
  simp [coreLit, Contract.findFunctionBySelector?, makeFn, SolidCore.Solidity.Source.wordEq,
    createFnBody2]

/-- **make's checked function.** The checked core of the fixture's `Factory` dispatches
`make(uint256)`'s selector to a function whose body is the word-salt creation of `Child`, whose
one parameter is the `uint256` `s` with cleanup `uint 256` and whose one return is an
`address`: every premise of `make_witness_real`. -/
theorem make_fn : ∃ c, contract? = .ok c ∧ ∃ fn,
    c.core.findFunctionBySelector? 0x516517ab = some fn ∧
    fn.body = createFnBody2 "Child" "s" true ∧
    fn.params = [{ name := "s", ty := .uint256 }] ∧
    fn.paramAbiCleanups = [.uint 256] ∧
    ∃ r : BindingDecl, fn.returns = [r] ∧ r.ty = .address := by
  obtain ⟨c, hc⟩ := contract_ok
  exact ⟨c, hc, makeFn, by rw [core_of hc]; exact coreLit_find, rfl, rfl, rfl, makeRet, rfl, rfl⟩

/-! ## The witness on the checked core -/

/-- **Factory.make(7), source = MIR = bytes, on the fixture's checked core.**
`make_witness_real` with `core` the checked core of the pinned fixture's `Factory` (`contract?`),
for every base context and entry state: no premise left. -/
theorem make_witness_real_src : ∃ c, contract? = .ok c ∧ c.core = coreLit ∧
    ∀ (base : Context) (st0 : SolidCore.Solidity.Source.State),
        cMsg.data = Abi.calldata 0x516517ab [7] ∧
        (makeCall 7).calldata = Abi.calldata 0x516517ab [7] ∧
        (makeCall 7).calldata.data.toList.map (·.toNat) = makeCalldata 7 ∧
        ∃ fin caller cmsg child,
          runFrame (step .fusaka) (step_decreases .fusaka) cMsg.gas (processRunner .fusaka cMsg.gas)
            (startFrame cMsg emptyTx Substate.empty cMsg.gas) cWithin = .ok fin ∧
          RealCallee caller cmsg child ∧
          Sent cMsg emptyTx Substate.empty (BitVec.ofNat 256 7) (cMsg.gas - 131) caller cmsg child ∧
          MakeHaltS cMsg caller child fin ∧
          (fin.running, fin.error, fin.output) =
            (false, none, wordBytes 0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843#256) ∧
          (fin.error.isNone, byteArrayToBytes fin.output, bytesStore cMsg emptyTx fin) =
            (true, byteArrayToBytes (wordBytes 0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843#256),
              fun _ => 0) ∧
          (∃ ev, (SolarTV.MIR.Lowered.Module.run (bytesOracleS cMsg caller child)
              AssembleTraceCreateMir2.stage0 (makeCall 7) 7).map (fun r => r.2.world) = some [ev] ∧
            SameCreate
              (Trace.TReq.ofCreate (buildCreateRequest (makeCtx c.core base 7) "Child" [] 0 (some 7)))
              ev cMsg.currentTarget cmsg) ∧
          (SolarTV.MIR.Lowered.Module.run (bytesOracleS cMsg caller child)
              AssembleTraceCreateMir2.stage0 (makeCall 7) 7).map
              (fun r => ((SolarTV.Machine.observe (makeCall 7) r.2 r.1).success,
                (SolarTV.Machine.observe (makeCall 7) r.2 r.1).output,
                (SolarTV.Machine.observe (makeCall 7) r.2 r.1).storage)) =
            some (fin.error.isNone, byteArrayToBytes fin.output, bytesStore cMsg emptyTx fin) ∧
          ∀ f : Nat,
            (SolidCore.Refinement.Source.ABI.Oracle.callCalldata
                (Trace.ansOf (σOfS cMsg child default)) (f + 3) c.core base st0 selfAddress
                callerAddress 0 (makeCalldata 7)).map
                (fun res => ((SolidCore.Refinement.Source.observe (makeCall 7) res).success,
                  (SolidCore.Refinement.Source.observe (makeCall 7) res).output,
                  (SolidCore.Refinement.Source.observe (makeCall 7) res).storage)) =
              some (fin.error.isNone, byteArrayToBytes fin.output, bytesStore cMsg emptyTx fin) := by
  obtain ⟨c, hc⟩ := contract_ok
  have hfind : c.core.findFunctionBySelector? 0x516517ab = some makeFn := by
    rw [core_of hc]; exact coreLit_find
  exact ⟨c, hc, core_of hc, fun base st0 =>
    make_witness_real (base := base) (st0 := st0) hfind rfl rfl rfl rfl rfl⟩


/-- **Non-vacuity of `make_witness_real_src`**: on the fixture's checked core, from the empty state,
SolidCore's call of `make(7)` under the real run's strategy succeeds. -/
example : ∃ c, contract? = .ok c ∧ ∃ child,
    (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf (σOfS cMsg child default)) 3
        c.core c.core.context SolidCore.Solidity.Source.State.empty selfAddress callerAddress 0
        (makeCalldata 7)).map (fun res => (SolidCore.Refinement.Source.observe (makeCall 7) res).success) =
      some true := by
  obtain ⟨c, hc, -, h⟩ := make_witness_real_src
  obtain ⟨-, -, -, fin, caller, cmsg, child, -, -, -, -, -, hobs, -, -, hsrc⟩ :=
    h c.core.context SolidCore.Solidity.Source.State.empty
  refine ⟨c, hc, child, ?_⟩
  have h0 := congrArg (Option.map Prod.fst) (hsrc 0)
  rw [hobs] at h0
  simpa [Option.map_map, Function.comp_def] using h0

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.selMake_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms selMake_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.selSeven_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms selSeven_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.selector_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selector_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.shape_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shape_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.execCore_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms execCore_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.accepted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms accepted_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.contract_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contract_ok

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.core_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms core_of

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.coreLit_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coreLit_find

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.make_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_fn

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateSource.make_witness_real_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_witness_real_src

end SolidCore.Refinement.Solar.AssembleTraceCreateSource
