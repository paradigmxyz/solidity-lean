import Lean
import SolidCore.Solidity.Ast
import Verify.LoopSource.Proof.EraseLoopCall

/-!
# Loops of a closed trip count

The generic route unrolls a loop whose iterations are the same on every call
(Generic.checkL over Loop.eraseLoopCall, Verify/Generic/Unroll.lean). This module decides
which loops those are, over SolidCore's source AST (the importedSourceUnit of a run's
Source.lean), so the decision is a Lean function: classify is total and structural, and the
unroll_route command (Certify/Loop/UnrollCmd.lean) states its result as a theorem the kernel
checks by evaluation.

Nothing here is trusted: the classification only routes a contract to the generic route instead
of the loop cut-point route. A loop it admits that the kernel does not unroll is refused there
("source tree undefined").

A for loop is admitted when its counter starts at a literal, steps by a literal, is compared with
a literal (or with a modifier parameter every invocation of the modifier passes a literal for) and
is assigned nowhere in the body. Not admitted (the loop stays on the loop route): while and
do-while loops, break and continue anywhere in the body, a counter other than one uint256 local,
a condition other than counter CMP bound (<, <=, >, >=, !=), a step other than ++, --, += LIT or
-= LIT, a body that assigns the counter, more than Loop.unrollBudget iterations, and a counter
that would leave the word range.

Identifiers are compared by name (the source AST carries no declaration ids): a counter is the
local of that name the loop's holder declares.
-/

namespace Certify.Loop.Unroll

open SolidCore.Solidity

/-- The words: below 2 ^ 256. -/
def wordModulus : Nat := 2 ^ 256

/-- At most this many iterations are unrolled (Loop.unrollBudget). -/
abbrev budget : Nat := SolidCore.Refinement.Generic.Loop.unrollBudget

/-! ## Number literals -/

/-- The value of one digit in base b. -/
def digitVal (b : Nat) (c : Char) : Option Nat :=
  let v :=
    if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat + 10)
    else none
  match v with
  | some d => if d < b then some d else none
  | none => none

/-- The digits cs in base b, from the accumulator acc; none on a non-digit. -/
def digits (b : Nat) : Nat → List Char → Option Nat
  | acc, [] => some acc
  | acc, c :: cs => match digitVal b c with
    | some d => digits b (acc * b + d) cs
    | none => none

/-- A non-empty digit string in base b. -/
def digitsNE (b : Nat) : List Char → Option Nat
  | [] => none
  | cs => digits b 0 cs

/-- The integer a number literal's text denotes, read as Python's int(text, 0) reads it after
the digit separators are removed: 0x, 0o and 0b prefixes, and a decimal without leading zeros
(other than all zeros). Anything else (a decimal point, an exponent) is no word. -/
def parseLiteral (s : String) : Option Nat :=
  match (s.toList.filter (· ≠ '_')) with
  | '0' :: c :: cs =>
    if c = 'x' ∨ c = 'X' then digitsNE 16 cs
    else if c = 'o' ∨ c = 'O' then digitsNE 8 cs
    else if c = 'b' ∨ c = 'B' then digitsNE 2 cs
    else if (c :: cs).all (· = '0') then some 0
    else none
  | cs => digitsNE 10 cs

/-- The word of a plain number literal (no unit), or none. -/
def number : Expr → Option Nat
  | .literal (.number s) => match parseLiteral s with
    | some n => if n < wordModulus then some n else none
    | none => none
  | .literal (.address w) => if w < wordModulus then some w else none
  | _ => none

/-- A literal word, or a name env binds to one (a modifier parameter's literal). -/
def word (env : List (Name × Nat)) : Expr → Option Nat
  | .ident x => env.lookup x
  | e => number e

/-! ## Walking statements -/

mutual
/-- Every loop statement of a statement, outermost first, in source order. -/
def Stmt.loops : Stmt → List Stmt
  | .block ss => Stmt.loopsL ss
  | .ifElse _ t e => Stmt.loops t ++ Stmt.loopsO e
  | .whileLoop c b => .whileLoop c b :: Stmt.loops b
  | .doWhile b c => .doWhile b c :: Stmt.loops b
  | .forLoop i c p b => .forLoop i c p b :: (Stmt.loopsO i ++ Stmt.loops b)
  | .tryCatch _ cs => CatchClause.loopsL cs
  | .tryCatchReturns _ _ b cs => Stmt.loops b ++ CatchClause.loopsL cs
  | .unchecked b => Stmt.loops b
  | _ => []
def Stmt.loopsL : List Stmt → List Stmt
  | [] => []
  | s :: ss => Stmt.loops s ++ Stmt.loopsL ss
def Stmt.loopsO : Option Stmt → List Stmt
  | none => []
  | some s => Stmt.loops s
def CatchClause.loopsL : List CatchClause → List Stmt
  | [] => []
  | .clause _ _ b :: cs => Stmt.loops b ++ CatchClause.loopsL cs
end

mutual
/-- Whether a statement holds a break or continue anywhere. -/
def Stmt.jumps : Stmt → Bool
  | .break => true
  | .continue => true
  | .block ss => Stmt.jumpsL ss
  | .ifElse _ t e => Stmt.jumps t || Stmt.jumpsO e
  | .whileLoop _ b => Stmt.jumps b
  | .doWhile b _ => Stmt.jumps b
  | .unchecked b => Stmt.jumps b
  | .forLoop i _ _ b => Stmt.jumpsO i || Stmt.jumps b
  | .tryCatch _ cs => CatchClause.jumpsL cs
  | .tryCatchReturns _ _ b cs => Stmt.jumps b || CatchClause.jumpsL cs
  | _ => false
def Stmt.jumpsL : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.jumps s || Stmt.jumpsL ss
def Stmt.jumpsO : Option Stmt → Bool
  | none => false
  | some s => Stmt.jumps s
def CatchClause.jumpsL : List CatchClause → Bool
  | [] => false
  | .clause _ _ b :: cs => Stmt.jumps b || CatchClause.jumpsL cs
end

/-- Whether an operator of a unary expression writes its operand. -/
def writesOp : UnaryOp → Bool
  | .preIncrement => true
  | .postIncrement => true
  | .preDecrement => true
  | .postDecrement => true
  | .delete => true
  | _ => false

/-- Whether an expression is the name x. -/
def isName (x : Name) : Expr → Bool
  | .ident y => y == x
  | _ => false

mutual
/-- Whether an expression assigns the name x (an assignment to it, ++, -- or delete of it). -/
def Expr.assigns (x : Name) : Expr → Bool
  | .assign l _ r => isName x l || Expr.assigns x l || Expr.assigns x r
  | .unary op e => (writesOp op && isName x e) || Expr.assigns x e
  | .member e _ => Expr.assigns x e
  | .payableConversion e => Expr.assigns x e
  | .enumFromUInt _ e => Expr.assigns x e
  | .index a b => Expr.assigns x a || Expr.assigns x b
  | .binary _ a b => Expr.assigns x a || Expr.assigns x b
  | .slice a b c => Expr.assigns x a || Expr.assignsO x b || Expr.assignsO x c
  | .call f as => Expr.assigns x f || Arg.assignsL x as
  | .callWithOptions f os as => Expr.assigns x f || CallOption.assignsL x os || Arg.assignsL x as
  | .newExpr _ as => Arg.assignsL x as
  | .tuple ts => TupleItem.assignsL x ts
  | .array es => Expr.assignsL x es
  | .ternary a b c => Expr.assigns x a || Expr.assigns x b || Expr.assigns x c
  | _ => false
def Expr.assignsO (x : Name) : Option Expr → Bool
  | none => false
  | some e => Expr.assigns x e
def Expr.assignsL (x : Name) : List Expr → Bool
  | [] => false
  | e :: es => Expr.assigns x e || Expr.assignsL x es
def Arg.assignsL (x : Name) : List Arg → Bool
  | [] => false
  | .positional e :: as => Expr.assigns x e || Arg.assignsL x as
  | .named _ e :: as => Expr.assigns x e || Arg.assignsL x as
def CallOption.assignsL (x : Name) : List CallOption → Bool
  | [] => false
  | .named _ e :: os => Expr.assigns x e || CallOption.assignsL x os
def TupleItem.assignsL (x : Name) : List TupleItem → Bool
  | [] => false
  | .hole :: ts => TupleItem.assignsL x ts
  | .value e :: ts => Expr.assigns x e || TupleItem.assignsL x ts
end

mutual
/-- Whether a statement assigns the name x anywhere. -/
def Stmt.assigns (x : Name) : Stmt → Bool
  | .block ss => Stmt.assignsL x ss
  | .varDecl _ e => Expr.assignsO x e
  | .expr e => Expr.assigns x e
  | .emitEvent e => Expr.assigns x e
  | .revertCall e => Expr.assigns x e
  | .returnValues e => Expr.assignsO x e
  | .ifElse c t e => Expr.assigns x c || Stmt.assigns x t || Stmt.assignsO x e
  | .whileLoop c b => Expr.assigns x c || Stmt.assigns x b
  | .doWhile b c => Stmt.assigns x b || Expr.assigns x c
  | .forLoop i c p b =>
    Stmt.assignsO x i || Expr.assignsO x c || Expr.assignsO x p || Stmt.assigns x b
  | .tryCatch e cs => Expr.assigns x e || CatchClause.assignsL x cs
  | .tryCatchReturns e _ b cs => Expr.assigns x e || Stmt.assigns x b || CatchClause.assignsL x cs
  | .unchecked b => Stmt.assigns x b
  | _ => false
def Stmt.assignsL (x : Name) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.assigns x s || Stmt.assignsL x ss
def Stmt.assignsO (x : Name) : Option Stmt → Bool
  | none => false
  | some s => Stmt.assigns x s
def CatchClause.assignsL (x : Name) : List CatchClause → Bool
  | [] => false
  | .clause _ _ b :: cs => Stmt.assigns x b || CatchClause.assignsL x cs
end

/-- A local's declaration: its name, type and data location. -/
abbrev Decl := Name × Option Ty × Option DataLocation

/-- The declarations a parameter list makes. -/
def paramDecls (ps : List Parameter) : List Decl :=
  ps.filterMap fun p => p.name.map fun n => (n, some p.ty, p.location)

mutual
/-- The local declarations of a statement. -/
def Stmt.decls : Stmt → List Decl
  | .block ss => Stmt.declsL ss
  | .varDecl bs _ => bs.filterMap fun b => b.name.map fun n => (n, b.ty, b.location)
  | .ifElse _ t e => Stmt.decls t ++ Stmt.declsO e
  | .whileLoop _ b => Stmt.decls b
  | .doWhile b _ => Stmt.decls b
  | .unchecked b => Stmt.decls b
  | .forLoop i _ _ b => Stmt.declsO i ++ Stmt.decls b
  | .tryCatch _ cs => CatchClause.declsL cs
  | .tryCatchReturns _ ps b cs => paramDecls ps ++ Stmt.decls b ++ CatchClause.declsL cs
  | _ => []
def Stmt.declsL : List Stmt → List Decl
  | [] => []
  | s :: ss => Stmt.decls s ++ Stmt.declsL ss
def Stmt.declsO : Option Stmt → List Decl
  | none => []
  | some s => Stmt.decls s
def CatchClause.declsL : List CatchClause → List Decl
  | [] => []
  | .clause _ ps b :: cs => paramDecls ps ++ Stmt.decls b ++ CatchClause.declsL cs
end

/-- A uint256 local: type uint256, no data location. -/
def isUint256Local : Option Ty × Option DataLocation → Bool
  | (some (.uint 256), none) => true
  | _ => false

/-! ## Trip counts -/

/-- The counter of a for loop's initialization and its first word: a declaration of one uint256
local (a literal, or none: 0), or an assignment of a literal to a uint256 local the holder
declares (decls). -/
def counterInit (decls : List Decl) : Option Stmt → Option (Name × Nat)
  | some (.varDecl [b] v) =>
    match b.name with
    | none => none
    | some x =>
      if !isUint256Local (b.ty, b.location) then none else
      match v with
      | none => some (x, 0)
      | some e => (number e).map fun n => (x, n)
  | some (.expr (.assign (.ident x) .assign r)) =>
    match number r with
    | none => none
    | some n =>
      let ds := decls.filter (·.1 == x)
      if ds.isEmpty || !ds.all (fun d => isUint256Local d.2) then none else some (x, n)
  | _ => none

/-- Whether a comparison the condition may make holds; none for other operators. -/
def cmp : BinaryOp → Option (Int → Int → Bool)
  | .lt => some fun a b => decide (a < b)
  | .le => some fun a b => decide (a ≤ b)
  | .gt => some fun a b => decide (a > b)
  | .ge => some fun a b => decide (a ≥ b)
  | .ne => some fun a b => a != b
  | _ => none

/-- The operator with its operands swapped. -/
def flip : BinaryOp → BinaryOp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | o => o

/-- The counter's step, as the integer added per iteration. -/
def step (x : Name) : Option Expr → Option Int
  | some (.unary op (.ident y)) =>
    if y != x then none else
    match op with
    | .preIncrement => some 1
    | .postIncrement => some 1
    | .preDecrement => some (-1)
    | .postDecrement => some (-1)
    | _ => none
  | some (.assign (.ident y) op r) =>
    if y != x then none else
    match op, number r with
    | .addAssign, some n => some (n : Int)
    | .subAssign, some n => some (-(n : Int))
    | _, _ => none
  | _ => none

/-- Runs the counter from v while test v holds, adding d each iteration: the count, or none past
budget iterations or out of the word range. fuel bounds the iterations. -/
def count (test : Int → Bool) (d : Int) : Nat → Int → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, v, n =>
    if test v then
      if n + 1 > budget ∨ v + d < 0 ∨ v + d ≥ (wordModulus : Int) then none
      else count test d fuel (v + d) (n + 1)
    else some n

/-- The bound a condition compares the counter x with, and the comparison with x on the left. -/
def boundOf (env : List (Name × Nat)) (x : Name) : Option Expr → Option (Nat × BinaryOp)
  | some (.binary op l r) =>
    if isName x l then (word env r).map fun b => (b, op)
    else if isName x r then (word env l).map fun b => (b, flip op)
    else none
  | _ => none

/-- The iterations of the loop s on every call, or none when its count is not closed. decls are
its holder's locals, env the literal words of a modifier's parameters. -/
def tripCount (decls : List Decl) (env : List (Name × Nat)) : Stmt → Option Nat
  | .forLoop init cond post body =>
    if Stmt.jumps body then none else
    match counterInit decls init with
    | none => none
    | some (x, v) =>
      match boundOf env x cond with
      | none => none
      | some (bound, op) =>
        match cmp op, step x post with
        | some test, some d =>
          if Stmt.assigns x body then none
          else count (fun w => test w bound) d (budget + 2) v 0
        | _, _ => none
  | _ => none

/-! ## Contracts -/

/-- A loop's classification: its holder, its position among the holder's loops in source order,
its kind and its iterations when its count is closed on every invocation. -/
structure LoopClass where
  holder : String
  index : Nat
  kind : String
  iterations : Option Nat
  deriving DecidableEq, Repr, Lean.ToExpr

instance : Lean.ToJson LoopClass where
  toJson c := Lean.Json.mkObj [("holder", Lean.toJson c.holder), ("index", Lean.toJson c.index),
    ("kind", Lean.toJson c.kind), ("iterations", Lean.toJson c.iterations)]

/-- The kind of a loop statement. -/
def loopKind : Stmt → String
  | .forLoop .. => "for"
  | .whileLoop .. => "while"
  | .doWhile .. => "doWhile"
  | _ => "other"

/-- A function kind's name. -/
def kindName : FunctionKind → String
  | .function => "function"
  | .constructor => "constructor"
  | .receive => "receive"
  | .fallback => "fallback"

/-- A function's name, or its kind for one without a name. -/
def fnName (f : FunctionDecl) : String :=
  match f.name with
  | some n => if n.isEmpty then kindName f.kind else n
  | none => kindName f.kind

/-- The contracts of a source unit. -/
def contracts (u : SourceUnit) : List ContractDecl :=
  u.items.filterMap fun
    | .contract c => some c
    | _ => none

/-- The last segment of a path. -/
def pathLast (p : Path) : Name := p.segments.getLast?.getD ""

/-- Breadth-first closure of contract names over their bases, each once. -/
def closeBases (cs : List ContractDecl) : Nat → List Name → List Name → List Name
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, n :: rest, seen =>
    if seen.contains n then closeBases cs fuel rest seen else
    match cs.find? (·.name == n) with
    | some c => closeBases cs fuel (rest ++ c.bases.map fun b => pathLast b.base) (seen ++ [n])
    | none => closeBases cs fuel rest seen

/-- The contract name and every contract of the source unit it inherits from (the members of its
linearization), each once. -/
def linearization (u : SourceUnit) (name : Name) : List ContractDecl :=
  let cs := contracts u
  let fuel := (cs.length + 1) * (cs.length + 1) + cs.foldl (fun a c => a + c.bases.length) 0
  (closeBases cs fuel [name] []).filterMap fun n => cs.find? (·.name == n)

/-- The functions of a contract. -/
def functions (c : ContractDecl) : List FunctionDecl :=
  c.items.filterMap fun
    | .function f => some f
    | _ => none

/-- The literal word of a modifier argument. -/
def argWord : Arg → Option Nat
  | .positional e => number e
  | .named _ _ => none

/-- Each invocation of the modifier m in the functions of lin as its parameters' literal words;
none when one passes something else. -/
def modifierEnvs (lin : List ContractDecl) (m : ModifierDecl) : Option (List (List (Name × Nat))) :=
  let params := m.params.map fun p => p.name.getD ""
  let invs := lin.flatMap fun c => (functions c).flatMap fun f =>
    f.modifiers.filter fun i => pathLast i.target == m.name
  invs.mapM fun inv =>
    if inv.args.length != params.length then none
    else (inv.args.mapM argWord).map params.zip

/-- A function or modifier that holds loops: its name (or kind), its locals, its body and the
literal environments its loops are counted under (none: a modifier invoked with a non-literal). -/
structure Holder where
  name : String
  decls : List Decl
  body : Option Stmt
  envs : Option (List (List (Name × Nat)))

/-- The holders of a contract: its functions and modifiers. -/
def holders (lin : List ContractDecl) (c : ContractDecl) : List Holder :=
  c.items.filterMap fun
    | .function f =>
      some (Holder.mk (fnName f) (paramDecls (f.params ++ f.returns) ++ Stmt.declsO f.body) f.body
        (some [[]]))
    | .modifierDecl m =>
      some (Holder.mk m.name (paramDecls m.params ++ Stmt.declsO m.body) m.body
        (modifierEnvs lin m))
    | _ => none

/-- The iterations of a loop over every environment of its holder: the largest, and only when
each is closed. -/
def holderCount (h : Holder) (s : Stmt) : Option Nat :=
  match h.envs with
  | none => none
  | some [] => none
  | some es => (es.mapM fun env => tripCount h.decls env s).map fun ks => ks.foldl max 0

/-- The classification of every loop in the functions and modifiers of the contract name and the
contracts it inherits from. -/
def classify (u : SourceUnit) (name : Name) : List LoopClass :=
  let lin := linearization u name
  lin.flatMap fun c => (holders lin c).flatMap fun h =>
    (Stmt.loopsO h.body).zipIdx.map fun (s, i) =>
      { holder := h.name, index := i, kind := loopKind s, iterations := holderCount h s }

/-- Whether the source unit declares a contract of this name: a contract it does not declare has no
loops to classify, which is no evidence that it is loop-free. -/
def hasContract (u : SourceUnit) (name : Name) : Bool :=
  (contracts u).any (·.name == name)

/-- Whether the contract has loops and every one of them is unrolled. -/
def allUnrolled (cs : List LoopClass) : Bool :=
  !cs.isEmpty && cs.all (·.iterations.isSome)

/-- The route record of a contract's loops, as JSON. -/
def routeJson (contract : String) (cs : List LoopClass) : Lean.Json :=
  Lean.Json.mkObj [("ok", true), ("step", "loop_unroll"), ("contract", contract),
    ("loops", Lean.toJson cs.toArray), ("unrolled", allUnrolled cs)]

end Certify.Loop.Unroll
