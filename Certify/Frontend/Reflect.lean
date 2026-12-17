import Certify.Frontend.Translate
import Lean.Expr

/-!
# The translation as Lean terms

`toExpr` for SolidCore's syntax, in exactly the form Lean's elaborator gives the reference
translator's text: a field's type arguments (`@Option.some Name`, `@List.cons Parameter`) are the
field's declared types, numerals are `OfNat.ofNat` at the field's type (`Word` for
`Literal.address`), and a list literal of more than 32 elements is `%[…]`'s balanced `let` tree,
whose bound halves are elaborated without an expected type (so a string list's halves are
`List String`) and whose `let`s are non-dependent, as the elaborator makes them. The constants a module defines therefore have the same values, `Expr` for
`Expr`, as the reference module's.
-/

namespace Certify.Frontend.Reflect

open Lean (mkApp mkApp2 mkApp3 mkApp4 mkAppN mkStrLit mkRawNatLit levelZero)
open SolidCore.Solidity

private abbrev E := Lean.Expr

def c (n : Lean.Name) : E := .const n []
def tName : E := c ``SolidCore.Solidity.Name
def tString : E := c ``String
def tNat : E := c ``Nat
def tOpt (t : E) : E := mkApp (.const ``Option [levelZero]) t
def tList (t : E) : E := mkApp (.const ``List [levelZero]) t

def some' (t x : E) : E := mkApp2 (.const ``Option.some [levelZero]) t x
def none' (t : E) : E := mkApp (.const ``Option.none [levelZero]) t
def opt (t : E) (f : α → E) : Option α → E
  | some x => some' t (f x)
  | none => none' t

/-- A numeral elaborated at type `t` (whose `OfNat` instance is `Nat`'s). -/
def natAt (t : E) (n : Nat) : E :=
  mkApp3 (.const ``OfNat.ofNat [levelZero]) t (mkRawNatLit n) (mkApp (c ``instOfNatNat) (mkRawNatLit n))
def nat (n : Nat) : E := natAt tNat n
def str (s : String) : E := mkStrLit s
def bool (b : Bool) : E := if b then c ``Bool.true else c ``Bool.false

def cons (t x xs : E) : E := mkApp3 (.const ``List.cons [levelZero]) t x xs
def nil (t : E) : E := mkApp (.const ``List.nil [levelZero]) t

/-- `%[xs | k]`: fewer than 8 elements are a `List.cons` chain onto the tail; more are
`let y := %[second half | k]; %[first half | y]`, the bound half elaborated at `inferred` (no
expected type). The tail is the enclosing `let`'s variable (`some (.bvar 0)`) or the list's
`List.nil` (`none`), whose type argument is the element type where it stands. -/
def splitList (t inferred : E) (xs : Array E) (k : Option E) (fuel : Nat) : E :=
  let tail (t : E) : E := k.getD (nil t)
  match fuel with
  | 0 => xs.foldr (cons t) (tail t)
  | fuel + 1 =>
    if xs.size < 8 then xs.foldr (cons t) (tail t)
    else
      let m := xs.size / 2
      let value := splitList inferred inferred (xs.extract m xs.size) k fuel
      let body := splitList t inferred (xs.extract 0 m) (some (.bvar 0)) fuel
      .letE `y (tList inferred) value body true

/-- A list literal of element type `t`; `inferred` is the elements' type without an expected
type (`String` for names). -/
def listLit (t : E) (xs : List E) (inferred : E := t) : E :=
  if xs.length ≤ 32 then xs.foldr (cons t) (nil t)
  else splitList t inferred xs.toArray none xs.length

def names (xs : List String) : E := listLit tName (xs.map str) tString

def path (p : Path) : E := mkApp (c ``Path.mk) (names p.segments)

def visibility : Visibility → E
  | .public_ => c ``Visibility.public_ | .private_ => c ``Visibility.private_
  | .internal_ => c ``Visibility.internal_ | .external_ => c ``Visibility.external_
def stateMutability : StateMutability → E
  | .pure => c ``StateMutability.pure | .view => c ``StateMutability.view
  | .nonpayable => c ``StateMutability.nonpayable | .payable => c ``StateMutability.payable
def dataLocation : DataLocation → E
  | .storage => c ``DataLocation.storage | .memory => c ``DataLocation.memory
  | .calldata => c ``DataLocation.calldata
def contractKind : ContractKind → E
  | .contract => c ``ContractKind.contract | .interface => c ``ContractKind.interface
  | .library => c ``ContractKind.library
def functionKind : FunctionKind → E
  | .function => c ``FunctionKind.function | .constructor => c ``FunctionKind.constructor
  | .receive => c ``FunctionKind.receive | .fallback => c ``FunctionKind.fallback
def varMutability : VarMutability → E
  | .mutable => c ``VarMutability.mutable | .transient => c ``VarMutability.transient
  | .constant => c ``VarMutability.constant | .immutable => c ``VarMutability.immutable
def unitDenomination : UnitDenomination → E
  | .wei => c ``UnitDenomination.wei | .gwei => c ``UnitDenomination.gwei
  | .ether => c ``UnitDenomination.ether | .seconds => c ``UnitDenomination.seconds
  | .minutes => c ``UnitDenomination.minutes | .hours => c ``UnitDenomination.hours
  | .days => c ``UnitDenomination.days | .weeks => c ``UnitDenomination.weeks
def unaryOp : UnaryOp → E
  | .logicalNot => c ``UnaryOp.logicalNot | .bitNot => c ``UnaryOp.bitNot
  | .neg => c ``UnaryOp.neg | .delete => c ``UnaryOp.delete
  | .preIncrement => c ``UnaryOp.preIncrement | .preDecrement => c ``UnaryOp.preDecrement
  | .postIncrement => c ``UnaryOp.postIncrement | .postDecrement => c ``UnaryOp.postDecrement
def binaryOp : BinaryOp → E
  | .add => c ``BinaryOp.add | .sub => c ``BinaryOp.sub | .mul => c ``BinaryOp.mul
  | .div => c ``BinaryOp.div | .mod => c ``BinaryOp.mod | .exp => c ``BinaryOp.exp
  | .bitAnd => c ``BinaryOp.bitAnd | .bitOr => c ``BinaryOp.bitOr
  | .bitXor => c ``BinaryOp.bitXor | .shl => c ``BinaryOp.shl | .shr => c ``BinaryOp.shr
  | .sar => c ``BinaryOp.sar | .lt => c ``BinaryOp.lt | .gt => c ``BinaryOp.gt
  | .le => c ``BinaryOp.le | .ge => c ``BinaryOp.ge | .eq => c ``BinaryOp.eq
  | .ne => c ``BinaryOp.ne | .boolAnd => c ``BinaryOp.boolAnd | .boolOr => c ``BinaryOp.boolOr
def assignOp : AssignOp → E
  | .assign => c ``AssignOp.assign | .addAssign => c ``AssignOp.addAssign
  | .subAssign => c ``AssignOp.subAssign | .mulAssign => c ``AssignOp.mulAssign
  | .divAssign => c ``AssignOp.divAssign | .modAssign => c ``AssignOp.modAssign
  | .bitAndAssign => c ``AssignOp.bitAndAssign | .bitOrAssign => c ``AssignOp.bitOrAssign
  | .bitXorAssign => c ``AssignOp.bitXorAssign | .shlAssign => c ``AssignOp.shlAssign
  | .shrAssign => c ``AssignOp.shrAssign | .sarAssign => c ``AssignOp.sarAssign
def usingOperator : UsingOperator → E
  | .unary u => mkApp (c ``UsingOperator.unary) (unaryOp u)
  | .binary b => mkApp (c ``UsingOperator.binary) (binaryOp b)

def tTy : E := c ``SolidCore.Solidity.Ty
def tExpr : E := c ``SolidCore.Solidity.Expr
def tStmt : E := c ``SolidCore.Solidity.Stmt
def tLoc : E := c ``DataLocation

def optLocs (ls : List (Option DataLocation)) : E :=
  listLit (tOpt tLoc) (ls.map (opt tLoc dataLocation))

mutual
def ty : Ty → E
  | .bool => c ``Ty.bool
  | .address b => mkApp (c ``Ty.address) (bool b)
  | .uint n => mkApp (c ``Ty.uint) (nat n)
  | .int n => mkApp (c ``Ty.int) (nat n)
  | .fixed m n => mkApp2 (c ``Ty.fixed) (nat m) (nat n)
  | .ufixed m n => mkApp2 (c ``Ty.ufixed) (nat m) (nat n)
  | .bytesN n => mkApp (c ``Ty.bytesN) (nat n)
  | .bytes => c ``Ty.bytes
  | .string => c ``Ty.string
  | .fixedBytes n => mkApp (c ``Ty.fixedBytes) (nat n)
  | .array t n => mkApp2 (c ``Ty.array) (ty t) (opt tNat nat n)
  | .mapping k v => mkApp2 (c ``Ty.mapping) (ty k) (ty v)
  | .tuple ts => mkApp (c ``Ty.tuple) (listLit tTy (tys ts))
  | .struct p ts => mkApp2 (c ``Ty.struct) (path p) (listLit tTy (tys ts))
  | .user p => mkApp (c ``Ty.user) (path p)
  | .enum p n => mkApp2 (c ``Ty.enum) (path p) (nat n)
  | .functionWithLocations ps pl rs rl m v =>
    mkAppN (c ``Ty.functionWithLocations)
      #[listLit tTy (tys ps), optLocs pl, listLit tTy (tys rs), optLocs rl, stateMutability m, visibility v]
def tys : List Ty → List E
  | [] => []
  | t :: ts => ty t :: tys ts
end

def literal : Literal → E
  | .bool b => mkApp (c ``Literal.bool) (bool b)
  | .number s => mkApp (c ``Literal.number) (str s)
  | .unitNumber s u => mkApp2 (c ``Literal.unitNumber) (str s) (unitDenomination u)
  | .string s => mkApp (c ``Literal.string) (str s)
  | .hexString s => mkApp (c ``Literal.hexString) (str s)
  | .unicodeString s => mkApp (c ``Literal.unicodeString) (str s)
  | .address w => mkApp (c ``Literal.address) (natAt (c ``SolidCore.Solidity.Word) w)
  | .bytes bs => mkApp (c ``Literal.bytes)
      (listLit (c ``SolidCore.Solidity.Byte) (bs.map (natAt (c ``SolidCore.Solidity.Byte))) tNat)

mutual
def expr : Expr → E
  | .literal l => mkApp (c ``Expr.literal) (literal l)
  | .ident n => mkApp (c ``Expr.ident) (str n)
  | .typeName t => mkApp (c ``Expr.typeName) (ty t)
  | .member e n => mkApp2 (c ``Expr.member) (expr e) (str n)
  | .index a b => mkApp2 (c ``Expr.index) (expr a) (expr b)
  | .slice a s t => mkApp3 (c ``Expr.slice) (expr a) (optExpr s) (optExpr t)
  | .call f as => mkApp2 (c ``Expr.call) (expr f) (listLit (c ``Arg) (args as))
  | .callWithOptions f os as =>
    mkApp3 (c ``Expr.callWithOptions) (expr f) (listLit (c ``CallOption) (callOptions os))
      (listLit (c ``Arg) (args as))
  | .newExpr t as => mkApp2 (c ``Expr.newExpr) (ty t) (listLit (c ``Arg) (args as))
  | .tuple is => mkApp (c ``Expr.tuple) (listLit (c ``TupleItem) (tupleItems is))
  | .array es => mkApp (c ``Expr.array) (listLit tExpr (exprs es))
  | .enumFromUInt w e => mkApp2 (c ``Expr.enumFromUInt) (natAt (c ``SolidCore.Solidity.Word) w) (expr e)
  | .unary o e => mkApp2 (c ``Expr.unary) (unaryOp o) (expr e)
  | .binary o a b => mkApp3 (c ``Expr.binary) (binaryOp o) (expr a) (expr b)
  | .ternary a b d => mkApp3 (c ``Expr.ternary) (expr a) (expr b) (expr d)
  | .assign a o b => mkApp3 (c ``Expr.assign) (expr a) (assignOp o) (expr b)
  | .payableConversion e => mkApp (c ``Expr.payableConversion) (expr e)
def optExpr : Option Expr → E
  | some e => some' tExpr (expr e)
  | none => none' tExpr
def exprs : List Expr → List E
  | [] => []
  | e :: es => expr e :: exprs es
def args : List Arg → List E
  | [] => []
  | .positional e :: as => mkApp (c ``Arg.positional) (expr e) :: args as
  | .named n e :: as => mkApp2 (c ``Arg.named) (str n) (expr e) :: args as
def callOptions : List CallOption → List E
  | [] => []
  | .named n e :: os => mkApp2 (c ``CallOption.named) (str n) (expr e) :: callOptions os
def tupleItems : List TupleItem → List E
  | [] => []
  | .hole :: is => c ``TupleItem.hole :: tupleItems is
  | .value e :: is => mkApp (c ``TupleItem.value) (expr e) :: tupleItems is
end

/-! Inline assembly of the Yul fragment (`Stmt.yul`), in the elaborator's form of the frontend's
text (scripts/solc_ast_to_lean_source.py's yul_fragment): constructors applied to their fields,
numerals at `Nat`, list and option literals at the fields' declared types, pairs as
`@Prod.mk α β a b`. -/

def tYulExpr : E := c ``SolidCore.Solidity.Yul.Expr
def tYulStmt : E := c ``SolidCore.Solidity.Yul.Stmt
def tBool : E := c ``Bool

def pair (α β a b : E) : E := mkApp4 (.const ``Prod.mk [levelZero, levelZero]) α β a b
def tPair (α β : E) : E := mkApp2 (.const ``Prod [levelZero, levelZero]) α β

def yulOp : SolidCore.Solidity.Yul.Op → E
  | .add => c ``Yul.Op.add | .sub => c ``Yul.Op.sub | .mul => c ``Yul.Op.mul
  | .div => c ``Yul.Op.div | .mod => c ``Yul.Op.mod | .lt => c ``Yul.Op.lt | .gt => c ``Yul.Op.gt
  | .eq => c ``Yul.Op.eq | .iszero => c ``Yul.Op.iszero | .and => c ``Yul.Op.and
  | .or => c ``Yul.Op.or | .xor => c ``Yul.Op.xor | .not => c ``Yul.Op.not
  | .shl => c ``Yul.Op.shl | .shr => c ``Yul.Op.shr | .byte => c ``Yul.Op.byte
  | .sload => c ``Yul.Op.sload | .sstore => c ``Yul.Op.sstore | .mload => c ``Yul.Op.mload
  | .mstore => c ``Yul.Op.mstore | .keccak256 => c ``Yul.Op.keccak256
  | .calldataload => c ``Yul.Op.calldataload | .caller => c ``Yul.Op.caller
  | .sdiv => c ``Yul.Op.sdiv | .smod => c ``Yul.Op.smod | .slt => c ``Yul.Op.slt
  | .sgt => c ``Yul.Op.sgt | .sar => c ``Yul.Op.sar | .signextend => c ``Yul.Op.signextend
  | .addmod => c ``Yul.Op.addmod | .mulmod => c ``Yul.Op.mulmod

def yulExpr : SolidCore.Solidity.Yul.Expr → E
  | .lit n => mkApp (c ``Yul.Expr.lit) (nat n)
  | .var x => mkApp (c ``Yul.Expr.var) (str x)
  | .ext i => mkApp (c ``Yul.Expr.ext) (nat i)
  | .call op as => mkApp2 (c ``Yul.Expr.call) (yulOp op) (listLit tYulExpr (as.attach.map fun ⟨a, _⟩ => yulExpr a))

def yulTarget : SolidCore.Solidity.Yul.Target → E
  | .var x => mkApp (c ``Yul.Target.var) (str x)
  | .ext i => mkApp (c ``Yul.Target.ext) (nat i)

mutual
def yulStmt : SolidCore.Solidity.Yul.Stmt → E
  | .letVar x i => mkApp2 (c ``Yul.Stmt.letVar) (str x) (opt tYulExpr yulExpr i)
  | .assign t e => mkApp2 (c ``Yul.Stmt.assign) (yulTarget t) (yulExpr e)
  | .expr e => mkApp (c ``Yul.Stmt.expr) (yulExpr e)
  | .block b => mkApp (c ``Yul.Stmt.block) (listLit tYulStmt (yulStmts b))
  | .ifStmt e b => mkApp2 (c ``Yul.Stmt.ifStmt) (yulExpr e) (listLit tYulStmt (yulStmts b))
  | .switch e cs d =>
    mkApp3 (c ``Yul.Stmt.switch) (yulExpr e)
      (listLit (tPair tNat (tList tYulStmt)) (yulCases cs))
      (match d with
        | some b => some' (tList tYulStmt) (listLit tYulStmt (yulStmts b))
        | none => none' (tList tYulStmt))
  | .forLoop i e p b =>
    mkApp4 (c ``Yul.Stmt.forLoop) (listLit tYulStmt (yulStmts i)) (yulExpr e)
      (listLit tYulStmt (yulStmts p)) (listLit tYulStmt (yulStmts b))
  | .brk => c ``Yul.Stmt.brk
  | .cont => c ``Yul.Stmt.cont
def yulStmts : List SolidCore.Solidity.Yul.Stmt → List E
  | [] => []
  | s :: ss => yulStmt s :: yulStmts ss
def yulCases : List (Nat × List SolidCore.Solidity.Yul.Stmt) → List E
  | [] => []
  | (k, b) :: cs => pair tNat (tList tYulStmt) (nat k) (listLit tYulStmt (yulStmts b)) :: yulCases cs
end

def parameter (p : Parameter) : E :=
  mkApp3 (c ``Parameter.mk) (opt tName str p.name) (ty p.ty) (opt tLoc dataLocation p.location)
def parameters (ps : List Parameter) : E := listLit (c ``Parameter) (ps.map parameter)

def varBinding (b : VarBinding) : E :=
  mkApp3 (c ``VarBinding.mk) (opt tName str b.name) (opt tTy ty b.ty) (opt tLoc dataLocation b.location)

mutual
def stmt : Stmt → E
  | .empty => c ``Stmt.empty
  | .block ss => mkApp (c ``Stmt.block) (listLit tStmt (stmts ss))
  | .varDecl bs i => mkApp2 (c ``Stmt.varDecl) (listLit (c ``VarBinding) (bs.map varBinding)) (optExpr i)
  | .expr e => mkApp (c ``Stmt.expr) (expr e)
  | .ifElse e t f => mkApp3 (c ``Stmt.ifElse) (expr e) (stmt t) (optStmt f)
  | .whileLoop e b => mkApp2 (c ``Stmt.whileLoop) (expr e) (stmt b)
  | .doWhile b e => mkApp2 (c ``Stmt.doWhile) (stmt b) (expr e)
  | .forLoop i e p b => mkApp4 (c ``Stmt.forLoop) (optStmt i) (optExpr e) (optExpr p) (stmt b)
  | .tryCatch e cs => mkApp2 (c ``Stmt.tryCatch) (expr e) (listLit (c ``CatchClause) (catches cs))
  | .tryCatchReturns e ps b cs =>
    mkApp4 (c ``Stmt.tryCatchReturns) (expr e) (parameters ps) (stmt b) (listLit (c ``CatchClause) (catches cs))
  | .emitEvent e => mkApp (c ``Stmt.emitEvent) (expr e)
  | .revertCall e => mkApp (c ``Stmt.revertCall) (expr e)
  | .returnValues e => mkApp (c ``Stmt.returnValues) (optExpr e)
  | .break => c ``Stmt.break
  | .continue => c ``Stmt.continue
  | .unchecked s => mkApp (c ``Stmt.unchecked) (stmt s)
  | .inlineAssembly s => mkApp (c ``Stmt.inlineAssembly) (str s)
  | .assemblyCreate2 a b d e => mkApp4 (c ``Stmt.assemblyCreate2) (expr a) (expr b) (expr d) (expr e)
  | .yul refs body =>
    mkApp2 (c ``Stmt.yul)
      (listLit (tPair tExpr tBool) (refs.map fun (e, b) => pair tExpr tBool (expr e) (bool b)))
      (listLit tYulStmt (yulStmts body))
  | .modifierPlaceholder => c ``Stmt.modifierPlaceholder
def optStmt : Option Stmt → E
  | some s => some' tStmt (stmt s)
  | none => none' tStmt
def stmts : List Stmt → List E
  | [] => []
  | s :: ss => stmt s :: stmts ss
def catches : List CatchClause → List E
  | [] => []
  | .clause n ps b :: cs =>
    mkApp3 (c ``CatchClause.clause) (opt tName str n) (parameters ps) (stmt b) :: catches cs
end

def argsLit (as : List Arg) : E := listLit (c ``Arg) (args as)

def overrideSpecifier (o : Option OverrideSpecifier) : E :=
  opt (c ``OverrideSpecifier) (fun o => mkApp (c ``OverrideSpecifier.mk) (listLit (c ``Path) (o.bases.map path))) o

def modifierInvocation (m : ModifierInvocation) : E :=
  mkApp3 (c ``ModifierInvocation.mk) (path m.target) (argsLit m.args) (bool m.hasArgList)

def functionDecl (f : FunctionDecl) : E :=
  mkAppN (c ``FunctionDecl.mk)
    #[functionKind f.kind, opt tName str f.name, parameters f.params, parameters f.returns,
      opt (c ``Visibility) visibility f.visibility, stateMutability f.mutability, bool f.virtual,
      overrideSpecifier f.override?, listLit (c ``ModifierInvocation) (f.modifiers.map modifierInvocation),
      optStmt f.body]

def modifierDecl (m : ModifierDecl) : E :=
  mkAppN (c ``ModifierDecl.mk)
    #[str m.name, parameters m.params, bool m.virtual, overrideSpecifier m.override?, optStmt m.body,
      opt tName str m.declaringContract]

def stateVarDecl (v : StateVarDecl) : E :=
  mkAppN (c ``StateVarDecl.mk)
    #[str v.name, ty v.ty, opt (c ``Visibility) visibility v.visibility, varMutability v.mutability,
      overrideSpecifier v.override?, optExpr v.init]

def eventDecl (e : EventDecl) : E :=
  mkApp3 (c ``EventDecl.mk) (str e.name)
    (listLit (c ``EventParam) (e.params.map fun p =>
      mkApp3 (c ``EventParam.mk) (opt tName str p.name) (ty p.ty) (bool p.indexed)))
    (bool e.anonymous)

def errorDecl (e : ErrorDecl) : E := mkApp2 (c ``ErrorDecl.mk) (str e.name) (parameters e.params)

def structDecl (s : StructDecl) : E :=
  mkApp3 (c ``StructDecl.mk) (str s.name)
    (listLit (c ``StructField) (s.fields.map fun f => mkApp2 (c ``StructField.mk) (str f.name) (ty f.ty)))
    (opt tName str s.declScope?)

def enumDecl (e : EnumDecl) : E :=
  mkApp3 (c ``EnumDecl.mk) (str e.name) (names e.cases) (opt tName str e.declScope?)

def userValueTypeDecl (u : UserValueTypeDecl) : E :=
  mkApp2 (c ``UserValueTypeDecl.mk) (str u.name) (ty u.underlying)

def usingDecl (u : UsingDecl) : E :=
  mkApp4 (c ``UsingDecl.mk) (path u.library)
    (listLit (c ``UsingFunction) (u.functions.map fun f =>
      mkApp2 (c ``UsingFunction.mk) (path f.function) (opt (c ``UsingOperator) usingOperator f.operator?)))
    (opt tTy ty u.target) (bool u.global)

def contractItem : ContractItem → E
  | .stateVar v => mkApp (c ``ContractItem.stateVar) (stateVarDecl v)
  | .function f => mkApp (c ``ContractItem.function) (functionDecl f)
  | .modifierDecl m => mkApp (c ``ContractItem.modifierDecl) (modifierDecl m)
  | .eventDecl e => mkApp (c ``ContractItem.eventDecl) (eventDecl e)
  | .errorDecl e => mkApp (c ``ContractItem.errorDecl) (errorDecl e)
  | .structDecl s => mkApp (c ``ContractItem.structDecl) (structDecl s)
  | .enumDecl e => mkApp (c ``ContractItem.enumDecl) (enumDecl e)
  | .userValueTypeDecl u => mkApp (c ``ContractItem.userValueTypeDecl) (userValueTypeDecl u)
  | .usingDecl u => mkApp (c ``ContractItem.usingDecl) (usingDecl u)

def contractDecl (d : ContractDecl) : E :=
  mkAppN (c ``ContractDecl.mk)
    #[contractKind d.kind, str d.name, bool d.abstract, optExpr d.layoutBase,
      listLit (c ``BaseSpecifier) (d.bases.map fun b =>
        mkApp2 (c ``BaseSpecifier.mk) (path b.base) (argsLit b.args)),
      listLit (c ``ContractItem) (d.items.map contractItem)]

/-- A literal source item, including the whole declaration when it is a contract. -/
def itemExpr : SourceItem → E
  | .pragma n v => mkApp2 (c ``SourceItem.pragma) (str n) (str v)
  | .importPath p a => mkApp2 (c ``SourceItem.importPath) (str p) (opt tName str a)
  | .contract d => mkApp (c ``SourceItem.contract) (contractDecl d)
  | .freeFunction f => mkApp (c ``SourceItem.freeFunction) (functionDecl f)
  | .freeConstant v => mkApp (c ``SourceItem.freeConstant) (stateVarDecl v)
  | .freeEvent e => mkApp (c ``SourceItem.freeEvent) (eventDecl e)
  | .freeError e => mkApp (c ``SourceItem.freeError) (errorDecl e)
  | .freeStruct s => mkApp (c ``SourceItem.freeStruct) (structDecl s)
  | .freeEnum e => mkApp (c ``SourceItem.freeEnum) (enumDecl e)
  | .freeUserValueType u => mkApp (c ``SourceItem.freeUserValueType) (userValueTypeDecl u)
  | .usingDecl u => mkApp (c ``SourceItem.usingDecl) (usingDecl u)

/-- A source item; a contract is the constant that defines it. -/
def sourceItem (contractConst : Nat → E) : Item → E
  | .contract i => mkApp (c ``SourceItem.contract) (contractConst i)
  | .item x => itemExpr x

/-- A frozen import closure's identity, after `importedSourceName` (none for a single source):
`importedClosureSha256 : String` and `importedClosureSources : List (String × String)`, as the
reference's `lean_defs` writes them. -/
def closureConstants (ns : Lean.Name) (t : Translation) : List (Lean.Name × E × E) :=
  match t.closure with
  | none => []
  | some (digest, sources) =>
    let tPair := mkApp2 (.const ``Prod [levelZero, levelZero]) tString tString
    let pair (a b : String) : E := mkApp4 (.const ``Prod.mk [levelZero, levelZero]) tString tString (str a) (str b)
    [(ns ++ `importedClosureSha256, tString, str digest),
     (ns ++ `importedClosureSources, tList tPair, listLit tPair (sources.map fun (a, b) => pair a b))]

/-- The constants a source module defines in namespace `ns`, each with its type and value, in
the reference module's order (`importedContractAccepted`, which the command elaborates, aside). -/
def constants (ns : Lean.Name) (t : Translation) : List (Lean.Name × E × E) :=
  let declName (i : Nat) : Lean.Name := ns ++ Lean.Name.mkSimple s!"importedContractDecl{i}"
  let tDecl := c ``ContractDecl
  [(ns ++ `importedSourceName, tString, str t.sourceName)] ++
  closureConstants ns t ++
  (t.contracts.toList.zipIdx.map fun (d, i) => (declName i, tDecl, contractDecl d)) ++
  [(ns ++ `importedContract, tDecl, c (declName t.selected)),
   (ns ++ `importedContracts, tList tDecl, listLit tDecl ((List.range t.contracts.size).map (c ∘ declName))),
   (ns ++ `importedSourceUnit, c ``SourceUnit,
     mkApp (c ``SourceUnit.mk) (listLit (c ``SourceItem) (t.items.map (sourceItem (c ∘ declName)))))]

end Certify.Frontend.Reflect
