import Certify.Loop.ResourcesCore

/-!
# `certify_loop_spec_args_statement`: the constructor-argument spec statement

The command form of solar's `loop_final.py` `spec_args_modules` statement module
(`NAME.SpecArgs.Statement`): this run's expected loop statement, and for every constructor word
`A0 < 2 ^ 256` the creation (solar's init code with the encoded word deploys the runtime bytes with
the storage `creationStore A0`) and the whole exported spec of the contract SolidCore's constructor
leaves on `[A0]`, on every connected function's calls from storage covering `creationStore A0`.

The Python copied `fn_<f>` and the body of `validArgs` out of `NAME.LoopSpecArgs`'s text (the
statement module imports no proof module, so it restates them as data). Here they come in as the
same data, structured: each connected function's scope, in the order of `validArgs`' disjunction (a
stage scope `SolidCore.Verify.VC.stageScope fn_<f>` with `fn_<f> = ⟨sel, List.replicate n (.uint 256)⟩`,
or the loop's `TreeLoop.loopScope sel widths`), with the creation's storage in place of the
constructor's, as the Python's text replacement wrote it.

The module that holds the command imports what the Python's statement module imported, never the
proof module. The proof and the final are `Certify.Loop.SpecArgsProof`'s.
-/

namespace Certify.Loop.SpecArgs

open Lean Elab Command
open Certify.Loop

set_option hygiene false

def num (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- `_root_.<s>`, an identifier resolved from the root namespace. -/
def rootId (s : String) : Ident := mkIdent (`_root_ ++ s.toName)

/-- One connected function's valid calls in `validArgs`. -/
structure Scope where
  /-- A stage scope's function: `fn_<fid>`. None for the loop function's scope. -/
  fid : Option String := none
  sel : Nat
  /-- The stage function's number of uint256 parameters. -/
  nargs : Option Nat := none
  /-- The loop function's ABI widths (`TreeLoop.loopScope sel widths`). -/
  widths : Option (List Nat) := none
  deriving FromJson, Repr, Inhabited

/-- `certify_loop_spec_args_statement`'s input. -/
structure StatementInput where
  /-- The statement's namespace, `Certified.<name>.SpecArgs.Final`. -/
  ns : String
  contract : String
  /-- The statement's source unit, `Certified.<name>.Src.importedSourceUnit`. -/
  source : String
  /-- The export's bundle, `Certified.<name>.gen.<C>.Spec.<C>`. -/
  bundle : String
  /-- The exported bytecode's namespace, `SolarTV.Export.<name>.<C>`. -/
  exported : String
  /-- The loop final's expected statement, `Certified.<name>.Final.Statement`. -/
  statement : String
  /-- This run's runtime bytes, hex. -/
  runtimeHex : String
  /-- solar's init code, hex. -/
  initHex : String
  /-- The constructor's number of uint256 words. -/
  argc : Nat
  /-- The symbolic creation frame's steps (`CTOR_FRAME_FUEL`, 4096). -/
  frameFuel : Nat
  scopes : List Scope
  deriving FromJson, Repr, Inhabited

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The bytes of a hex string, or none when it is not one. -/
def bytesOfHex? : List Char → Option (List Nat)
  | [] => some []
  | a :: b :: rest => do
    let x ← hexDigit? a
    let y ← hexDigit? b
    return (x * 16 + y) :: (← bytesOfHex? rest)
  | [_] => none

/-- The big-endian number of bytes. -/
def natOfBytes (bs : List Nat) : Nat := bs.foldl (fun acc b => acc * 256 + b) 0

def runStatement (j : Json) : CommandElabM Unit := do
  let r : StatementInput ← decode "spec_args" j
  unless r.argc == 1 do
    refuseRecord "spec_args" "the statement covers constructors with one uint256 word"
  let some runtime := bytesOfHex? r.runtimeHex.toList | refuseRecord "spec_args" "the runtime bytes are not hex"
  let some init := bytesOfHex? r.initHex.toList | refuseRecord "spec_args" "the init code is not hex"
  if r.scopes.isEmpty then refuseRecord "spec_args" "validArgs has no function"
  if r.scopes.any (fun s => s.widths.isNone && s.fid.isNone) then
    refuseRecord "spec_args" "a scope names neither a function nor the loop's widths"
  let ns := r.ns
  let N (s : String) := rootId (ns ++ "." ++ s)
  let B := rootId r.bundle
  let specs := rootId (r.bundle ++ ".spec.specs")
  let src := rootId r.source
  let cname := Syntax.mkStrLit r.contract
  let stmt := rootId r.statement
  -- The proofs' recursion depth, never above the request's.
  let depthT := Syntax.mkNumLit (toString (← recDepthBudget 100000))
  let cmds : Array (String × Syntax) ← liftMacroM do
    let mut out : Array (String × Syntax) := #[]
    out := out.push ("runtimeHex", ← `(command| def runtimeHex : String :=
      $(Syntax.mkStrLit r.runtimeHex)))
    let bytes : Array Term := runtime.toArray.map num
    out := out.push ("runtimeBytes", ← `(command| def runtimeBytes : List Nat :=
      [$bytes,*]))
    out := out.push ("code", ← `(command| def code : ByteArray := ⟨($(rootId (r.exported ++ ".bytecode.map")) UInt8.ofNat).toArray⟩))
    out := out.push ("frameFuel", ← `(command| def frameFuel : Nat := $(num r.frameFuel)))
    out := out.push ("init", ← `(command| def init : ByteArray := _root_.EthLib.Execution.Evm.Logic.NatCode.ofNat $(num (natOfBytes init)) $(num init.length)))
    out := out.push ("creationStore", ← `(command| def creationStore (A0 : Nat) : List (Nat × Nat) :=
      _root_.Verify.Lifecycle.Creation.Sym.storeOf [BitVec.ofNat 256 A0] (_root_.Verify.Lifecycle.Creation.Sym.specStore frameFuel init 1)))
    -- each connected function's scope, from storage covering the creation's
    let mut parts : Array Term := #[]
    for s in r.scopes do
      match s.widths with
      | some ws =>
        let wsT : Array Term := ws.toArray.map num
        parts := parts.push (← `(_root_.SolidCore.Spec.TreeLoop.loopScope $(num s.sel) [$wsT,*] (creationStore A0) call))
      | none =>
        let f := s.fid.getD ""
        let fnId := mkIdent (Name.mkSimple s!"fn_{f}")
        out := out.push (s!"fn_{f}", ← `(command| def $fnId : _root_.SolidCore.Refinement.Abi.Fn := ⟨$(num s.sel), List.replicate $(num (s.nargs.getD 0)) (.uint 256)⟩))
        parts := parts.push (← `(SolidCore.Verify.VC.stageScope $(N s!"fn_{f}") (creationStore A0) call))
    let last := parts.back!
    let disj ← parts.pop.foldrM (fun p acc => `($p ∨ ($acc))) last
    out := out.push ("valid", ← `(command| def valid (A0 : Nat) : _root_.SolarTV.Call → Prop := fun call =>
      $disj))
    out := out.push ("Statement", ← `(command| def Statement : Prop :=
      $(N "code.data.toList.map") (·.toNat) = $(N "runtimeBytes") ∧
        $stmt ∧
        ∀ (A0 : Nat), A0 < 2 ^ 256 →
          _root_.SolidCore.Refinement.Deploys (_root_.Verify.Lifecycle.initArgs $(N "init") [A0]) $(N "code") ($(N "creationStore") A0) ∧
          ∃ c, _root_.SolidCore.Solidity.TypeCheck.CheckedInput.contract $src $cname = .ok c ∧
            _root_.SolidCore.Spec.Holds (_root_.SolidCore.Refinement.solidCoreFromArgs _root_.SolidCore.Refinement.callerAddress (2 ^ 256 + 8) [A0]) c
              ($(N "valid") A0) $B _root_.SolidCore.Refinement.Shapes.ctxOfCall _root_.SolidCore.Refinement.Shapes.idStep ∧
            ∃ call, $(N "valid") A0 call ∧ ∃ fs ∈ $specs, ∃ (args : List Int) (pre : _root_.SolidCore.Spec.State),
              _root_.SolidCore.Spec.Pre $B fs (_root_.SolidCore.Refinement.Shapes.ctxOfCall call) pre call args))
    out := out.push ("bound", ← `(command| set_option maxRecDepth $depthT in
      theorem bound : $(N "code.data.toList.map") (·.toNat) = $(N "runtimeBytes") :=
        @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel)))
    pure out
  let nsId := identOf ns
  elabCommand (← `(command| namespace $nsId))
  for (d, stx) in cmds do
    elabDecl "spec_args" d stx
  elabCommand (← `(command| end $nsId))

syntax (name := loopSpecArgsStatement) "certify_loop_spec_args_statement " (str <|> ident) : command

@[command_elab loopSpecArgsStatement]
def elabLoopSpecArgsStatement : CommandElab := fun stx => do runStatement (← jsonOfSource stx[1])

end Certify.Loop.SpecArgs
