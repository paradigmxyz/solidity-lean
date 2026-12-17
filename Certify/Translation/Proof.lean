import Certify.Translation.Probe
import Certify.Translation.Conversion
import Certify.Translation.Passes
import Certify.Translation.Parts
import Certify.Translation.Core
import Certify.Audit.Replay
import Verify.VC.KernelIdx
import SolidCore.Refinement.KernelCopies
import SolidCore.Refinement.KernelRfl
import SolidCore.Refinement.KernelTable

/-!
# Reflecting a request and obtaining its proof

Only data is reflected. Generate the theorem type from the fixed statement and prove it
by the universal theorem and kernel conversion. Neither a successful probe, nor a hash,
nor a report can stand in for a proof. Replay the resulting declarations, not a path a
producer may substitute between checking and replay.
-/

namespace Certify.Translation
open Lean Meta
open SolidCore.Refinement.Universal
open SolidCore.Refinement.Kernel

deriving instance ToExpr for SolidCore.Refinement.Solar.Assemble.Cert
deriving instance ToExpr for Assembly
deriving instance ToExpr for Row
deriving instance ToExpr for SolidCore.Refinement.Universal.Path
deriving instance ToExpr for Certificate
deriving instance ToExpr for Link.Plan

/-- Use the source front end's existing literal encoder. -/
def subjectExpr (s : Subject) : Expr :=
  let items := s.unit.items.map Frontend.Reflect.itemExpr
  let unit := mkApp (mkConst ``SolidCore.Solidity.SourceUnit.mk)
    (Frontend.Reflect.listLit (mkConst ``SolidCore.Solidity.SourceItem) items)
  let bytes := mkApp (mkConst ``ByteArray.mk) (toExpr s.bytes.data)
  mkApp6 (mkConst ``Subject.mk) unit (toExpr s.contract) (toExpr s.abi) (toExpr s.w) bytes (toExpr s.bound)

private def define (name : Name) (type value : Expr) : MetaM Unit := do
  addDecl (.defnDecl
    { name, levelParams := [], type, value,
      hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

private def prove (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })

/-- Check a closed Boolean or natural number by conversion. Any faster implementation
used during conversion must already have a proof that it equals the original. -/
def byConversion (root ns : Name) (ty term expected : Expr)
    (eqs : Array Name := #[]) : MetaM Expr := do
  let test := ns ++ `check
  define test ty term
  let result := mkApp2 (mkConst ``Eq.refl [1]) ty expected
  let kernel := root ++ `kernel
  let cloned ← if eqs.isEmpty then cloneRoot test kernel
    else cloneRootSubst test (kernel ++ `cached) kernel eqs
  let proof ← match cloned with
    | some (k, _) =>
      let eq := mkConst (eqName k.constName!)
      pure (mkAppN (mkConst ``Eq.trans [1]) #[ty, mkConst test, k, expected, eq, result])
    | none => pure result
  try
    prove (ns ++ `checked) (mkApp3 (mkConst ``Eq [1]) ty (mkConst test) expected) proof
  catch err =>
    throwError "kernel refused {ns}: {err.toMessageData}"
  return mkConst (ns ++ `checked)

/-- Hash each string once in a separate declaration. The table is total: other
strings fall back to the original function. Compose all row proofs, including the
ones for selectors that a particular path does not visit. -/
private def table (root ns f : Name) (entries : List (String × Nat)) : MetaM (Expr × Expr) := do
  let num := mkConst ``Nat
  let key := mkConst f
  if entries.isEmpty then return (key, ← mkEqRefl key)
  let rows := toExpr entries
  let mut proof := mkConst ``True.intro
  for (sig, value) in entries.reverse, i in [0:entries.length] do
    let fn := mkApp key (toExpr sig)
    let item ← byConversion root (ns.appendIndexAfter (i + 1)) num fn (toExpr value)
    proof ← mkAppM ``And.intro #[item, proof]
  let ty ← inferType key
  define ns ty (mkApp3 (mkConst ``SolidCore.Refinement.KernelTable.tableOr [0]) num key rows)
  let eq := ns ++ `eq
  prove eq (mkApp3 (mkConst ``Eq [1]) ty key (mkConst ns))
    (mkApp4 (mkConst ``SolidCore.Refinement.KernelTable.eq_tableOr [0]) num key rows proof)
  return (mkConst ns, mkConst eq)

/-- Name the proof so that uses of it do not repeat conversion. -/
def viaTables (ns : Name) (hashes ty term expected : Expr) : MetaM Expr := do
  let name := ns ++ `checked
  let proof ← Conversion.equality hashes ty term expected
  try
    prove name (mkApp3 (mkConst ``Eq [1]) ty term expected) proof
  catch err =>
    throwError "kernel refused {ns}: {err.toMessageData}"
  return mkConst name

def viaChecks (ns : Name) (hashes term : Expr) : MetaM Expr :=
  viaTables ns hashes (mkConst ``Bool) term (mkConst ``Bool.true)

private def checked (root ns : Name) (term : Expr) : MetaM Expr :=
  byConversion root ns (mkConst ``Bool) term (mkConst ``Bool.true)

/-- Construct the list proof over the literal ABI in the statement, not over a list
of successful checks. No single conversion retains every selector's reduction cache. -/
private def checkAll (ns : Name) (stage : Name) (test : Expr)
    (abi : List Subject.Key) (hashes : Option Expr := none) : MetaM Expr := do
  let mut acc := mkApp (mkConst ``Subject.startAll) test
  let mut tail := toExpr ([] : List (Nat × Nat))
  for k in abi.reverse, i in [0:abi.length] do
    let key := toExpr k
    let part := (ns ++ stage).appendIndexAfter (i + 1)
    let one ← match hashes with
      | some p => viaChecks part p (mkApp test key)
      | none => checked ns part (mkApp test key)
    acc := mkApp5 (mkConst ``Subject.pushAll) test key tail one acc
    tail := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Subject.Key) key tail
  return acc

open SolidCore.Solidity.TypeCheck in
/-- The type checker checks selector collisions throughout a source unit, including
unselected contracts. Generate hash-table hints from that same syntax. Missing
entries just cause normal reduction, and the kernel proves every table row. -/
private def allSignatures (u : SolidCore.Solidity.SourceUnit) : List String :=
  let contracts := u.items.filterMap SourceItem.contract?
  let source := TypeContext.empty.withSourceTypes contracts
    (u.items.filterMap SourceItem.freeStruct?) (u.items.filterMap SourceItem.freeEnum?)
    (u.items.filterMap SourceItem.freeUserValueType?)
  (contracts.flatMap fun decl =>
    let env := source.withContractTypes decl.name (decl.items.filterMap ContractItem.struct?)
      (decl.items.filterMap ContractItem.enum?) (decl.items.filterMap ContractItem.userValueType?)
    (ContractDecl.directExternalFunctionSigs env decl).filterMap fun sig => do
      guard sig.externallyCallable
      if decl.kind == .library then sig.libraryAbiSignature? env else sig.abiSignature? env).eraseDups

private def Signatures.complete (hints : Signatures) (s : Subject) : Signatures :=
  let rest := (allSignatures s.unit).filter fun sig => !hints.selectors.any (·.1 == sig)
  {hints with selectors := hints.selectors ++ rest.map fun sig =>
    (sig, SolidCore.Solidity.Source.ABI.selectorFromSignature sig)}

/-- Use direct evaluation when it is cheap. For larger interfaces and
sibling contracts share all checked hashes across every proof phase. -/
def signatureTables (ns : Name) (s : Subject) (hints : Signatures) : MetaM Expr := do
  let hints := hints.complete s
  if s.abi.length ≤ 2 && hints.selectors.length + hints.topics.length ≤ 2 then
    return mkConst ``Conversion.Hashes.direct
  let (a, ha) ← table ns (ns ++ `selectors)
    ``SolidCore.Solidity.Source.ABI.selectorFromSignature hints.selectors
  let (b, hb) ← table ns (ns ++ `topics)
    ``SolidCore.Solidity.Source.Keccak.digestWord hints.topics
  let name := ns ++ `hashes
  define name (mkConst ``Conversion.Hashes) (mkApp4 (mkConst ``Conversion.Hashes.mk) a b ha hb)
  return mkConst name

private def checkSubject (ns : Name) (s : Subject) (literal hashes : Expr) :
    MetaM Expr := do
  if hashes.isConstOf ``Conversion.Hashes.direct then
    return ← viaChecks ns hashes (mkApp (mkConst ``Subject.check) literal)
  define (ns ++ `input) (mkConst ``Subject) literal
  let v := mkConst (ns ++ `input)
  let .ok contract := SolidCore.Solidity.TypeCheck.CheckedInput.contract s.unit s.contract
    | throwError "type checking the source failed"
  let coreTy := mkConst ``SolidCore.Solidity.Source.Contract
  define (ns ++ `core) coreTy (toExpr contract.core)
  let core := mkConst (ns ++ `core)
  let head ← viaTables (ns ++ `header) hashes (mkApp (mkConst ``Option [0]) coreTy)
    (mkApp (mkConst ``Subject.checkedCore) v) (mkApp2 (mkConst ``Option.some [0]) coreTy core)
  let asm ← checked ns (ns ++ `assembly) (mkApp (mkConst ``Subject.assembly) v)
  let source ← checkAll ns `source (mkApp2 (mkConst ``Subject.loweringCore) v core) s.abi (some hashes)
  let path ← checkAll ns `path (mkApp (mkConst ``Subject.backend) v) s.abi
  return mkApp6 (mkConst ``Subject.of_checked_core) v core head source path asm

def creationExpr (x : CreationInput) : Expr :=
  let init := mkApp (mkConst ``ByteArray.mk) (toExpr x.init.data)
  mkApp2 (mkConst ``CreationInput.mk) init (toExpr x.words)

def creationOptionExpr : Option CreationInput → Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkConst ``CreationInput)
  | some x => mkApp2 (mkConst ``Option.some [0]) (mkConst ``CreationInput) (creationExpr x)

/-- The statement contains the literal source and rows, not merely a pointer to a definition
whose contents might change without changing the statement digest. -/
def emitProof (ns : Name) (subject proof : Expr) (creation : Option CreationInput)
    (hashes : Expr) : MetaM Unit := do
  let opt := creationOptionExpr creation
  define (ns ++ `Statement) (mkSort .zero) (mkApp2 (mkConst ``Subject.Claim) subject opt)
  define (ns ++ `Satisfiable) (mkSort .zero) (mkApp2 (mkConst ``Subject.Scope) subject opt)
  let value ← match creation with
    | none => pure (mkApp2 (mkConst ``Subject.runtimeClaim) subject proof)
    | some x => do
      let install := ns ++ `install
      let init := creationExpr x
      let test := mkApp2 (mkConst ``Subject.installCheck) subject init
      let ok ← viaChecks install hashes test
      pure (mkApp4 (mkConst ``Subject.creationClaim) subject init proof ok)
  prove (ns ++ `final) (mkConst (ns ++ `Statement)) value
  prove (ns ++ `satisfiable) (mkConst (ns ++ `Satisfiable))
    (mkApp3 (mkConst ``Subject.Claim.inhabited) subject opt (mkConst (ns ++ `final)))

def emit (ns : Name) (s : Subject) (hashes : Expr)
    (creation : Option CreationInput := none) : MetaM Unit := withOptions (Elab.async.set · false) do
  let subject := subjectExpr s
  let ok ← checkSubject ns s subject hashes
  emitProof ns subject (mkApp2 (mkConst ``Subject.checkedRuntime) subject ok) creation hashes

/-- Keep the raw IR path and template in the statement. The proof checks
the linked view internally, never an externally rewritten subject. -/
def emitLinked (ns : Name) (s : Subject) (x : CreationInput) (l : Link.Plan)
    (hashes : Expr) : MetaM Unit := withOptions (Elab.async.set · false) do
  let subject := subjectExpr s
  let plan := toExpr l
  let init := creationExpr x
  let opt := creationOptionExpr (some x)
  define (ns ++ `Statement) (mkSort .zero) (mkApp3 (mkConst ``Link.Statement) subject opt plan)
  define (ns ++ `Satisfiable) (mkSort .zero) (mkApp2 (mkConst ``Subject.Scope) subject opt)
  -- Propose writes in declaration order. The kernel checks the actual
  -- constructor result before using the lookup equations on this witness.
  let .ok c := SolidCore.Solidity.TypeCheck.CheckedInput.contract s.unit s.contract
    | throwError "link: source type check"
  let some (.returned d _) := x.source c | throwError "link: source deployment"
  let entries ← c.core.immutableFields.mapM fun f => do
    let some (.word n) := d.immutable? f.name | throwError "link: expected initialized word"
    return (f.name, n)
  let rows := toExpr entries.reverse
  let stored := mkApp2 (mkConst ``Link.installedMap) subject init
  let proposed := mkApp (mkConst ``Link.written) rows
  let ty := mkConst ``SolidCore.Solidity.Source.ImmutableMap
  let map := ns ++ `writes
  let agreement ← Conversion.agreement hashes ty stored proposed
  try
    prove map (mkApp3 (mkConst ``Eq [1]) ty stored proposed) agreement
  catch err =>
    throwError "kernel refused immutable writes {ns}: {err.toMessageData}"
  let ok ← viaChecks (ns ++ `link) hashes (mkApp4 (mkConst ``Link.check) subject init plan rows)
  prove (ns ++ `final) (mkConst (ns ++ `Statement))
    (mkApp6 (mkConst ``Link.sound) subject init plan rows (mkConst map) ok)
  prove (ns ++ `satisfiable) (mkConst (ns ++ `Satisfiable))
    (mkApp4 (mkConst ``Link.inhabited) subject opt plan (mkConst (ns ++ `final)))

end Certify.Translation
