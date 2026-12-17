import Verify.SourceText.Grammar

/-!
# Precedence and names in the single-file word language

The two interpretations of an expression share syntax, but not evaluation.
Solidity arithmetic is checked by SolidCore. An annotation is a mathematical
expression in the specification language. In particular an implication is
not legal Solidity, and a call to a helper is not a specification predicate.
The parser consumes tokens; its fuel is derived only from the input length.
-/

namespace SolidCore.Verify.SourceText.Words
open SolidCore.Solidity

/-- Additional symbols, longest first. Do not turn `++` or `--` into
two arithmetic operations, or accept whitespace inside `==>`. -/
private def symbol (c : Nat) (cs : List Nat) : Option (Tok × List Nat) :=
  match c, cs with
  | 34, _ | 39, _ => do
    -- A quote-prefixed symbol cannot collide with an operator. Consume the
    -- entire literal before looking for comments or NatSpec inside it.
    let (value, _ :: tail) := cs.span (· != c) | none
    guard (value.all fun b => 32 ≤ b && b < 127 && b != 92)
    return (.sym (34 :: value), tail)
  | 61, 61 :: 62 :: rest => some (.sym [61, 61, 62], rest)
  | 43, 43 :: rest | 45, 45 :: rest | 124, 124 :: rest =>
    some (.sym [c, c], rest)
  | _, 61 :: rest =>
    if [33, 60, 62, 43, 45, 42].contains c then some (.sym [c, 61], rest) else none
  | _, _ =>
    if [33, 43, 45, 42, 47, 37, 60, 62, 63, 58].contains c then some (.sym [c], cs) else none

-- The source lexer otherwise treats a suffix of a clause as a line comment.
private def completeLine : List Nat → Bool
  | 47 :: 47 :: _ | 64 :: _ | 10 :: _ | 13 :: _ => false
  | _ :: cs => completeLine cs
  | [] => true

/-- Both the G0 admission check and the word reader use these tokens.
NatSpec can continue a tag on a following documentation line. Neither
grammar reads such a continuation, so refuse it rather than truncate
the clause. Free text may precede the first tag in a group. -/
private def singleLines (afterTag : Bool) : List Tok → Bool
  | [] => true
  | .doc line :: ts =>
    match dropSpaces line with
    | 64 :: tag => completeLine tag && singleLines true ts
    | _ => !afterTag && !line.contains 64 && singleLines false ts
  | _ :: ts => singleLines false ts

def tokens (bytes : List Nat) : Option (List Tok) := do
  let ts ← lexWith symbol (bytes.length + 1) bytes
  guard (singleLines false ts)
  return ts

/-- A call is parsed before its legality in a clause or a body is decided. -/
inductive Formula where
  | number (digits : List Nat)
  | boolean (value : Bool)
  | unary (op : Spec.UnOp) (t : Formula)
  | name (x : List Nat)
  | field (x : List Nat)
  | call (x : List Nat) (args : List Formula)
  | binary (op : Spec.BinOp) (a b : Formula)
  | choice (c yes no : Formula)
  deriving Repr

private def operator : List Nat → Option (Nat × Spec.BinOp)
  | [61, 61, 62] => some (1, .implies)
  -- Level 2 is reserved for the ternary operator.
  | [124, 124] => some (3, .or)
  | [38, 38] => some (4, .and)
  | [61, 61] => some (5, .eq)
  | [33, 61] => some (5, .ne)
  | [60] => some (6, .lt)
  | [60, 61] => some (6, .le)
  | [62] => some (6, .gt)
  | [62, 61] => some (6, .ge)
  | [43] => some (7, .add)
  | [45] => some (7, .sub)
  | [42] => some (8, .mul)
  | [47] => some (8, .div)
  | [37] => some (8, .mod)
  | _ => none

mutual
def expression (minPrec : Nat) : Nat → List Tok → Option (Formula × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (a, rest) ← primary n ts
    continuation minPrec n a rest

def primary : Nat → List Tok → Option (Formula × List Tok)
  | 0, _ => none
  | n + 1, .sym [33] :: ts => do
    let (x, rest) ← primary n ts
    return (.unary .not x, rest)
  | n + 1, .sym [45] :: ts => do
    let (x, rest) ← primary n ts
    return (.unary .neg x, rest)
  | n + 1, .sym [40] :: ts => do
    let (a, .sym [41] :: rest) ← expression 1 n ts | none
    some (a, rest)
  | n + 1, .ident x :: .sym [40] :: ts => do
    let (args, rest) ← arguments n ts
    some (.call x args, rest)
  | _ + 1, .ident x :: .sym [46] :: .ident y :: ts =>
    if x == kwMsg && (y == kwValue || str y == "sender") then some (.field y, ts) else none
  | _ + 1, .ident x :: ts =>
    if str x == "true" then some (.boolean true, ts)
    else if str x == "false" then some (.boolean false, ts)
    else some (.name x, ts)
  | _ + 1, .num s :: ts =>
    if s.head? == some 48 && s.length > 1 then none else some (.number s, ts)
  | _ + 1, _ => none

def arguments : Nat → List Tok → Option (List Formula × List Tok)
  | 0, _ => none
  | _ + 1, .sym [41] :: ts => some ([], ts)
  | n + 1, ts => do
    let (a, rest) ← expression 1 n ts
    match rest with
    | .sym [41] :: more => some ([a], more)
    | .sym [44] :: more => do
      let (b :: args, tail) ← arguments n more | none
      return (a :: b :: args, tail)
    | _ => none

def continuation (minPrec : Nat) : Nat → Formula → List Tok → Option (Formula × List Tok)
  | 0, _, _ => none
  | n + 1, a, all@(.sym op :: ts) => do
    if op == [63] && minPrec ≤ 2 then
      let (b, .sym [58] :: rest) ← expression 1 n ts | none
      let (c, more) ← expression 2 n rest
      return (Formula.choice a b c, more)
    let some (prec, kind) := operator op | return (a, all)
    if prec < minPrec then return (a, all)
    let (b, rest) ← expression (if kind == .implies then prec else prec + 1) n ts
    continuation minPrec n (.binary kind a b) rest
  | _ + 1, a, ts => some (a, ts)
end

def formula (ts : List Tok) := expression 1 (2 * ts.length + 3) ts

private def sourceOp : Spec.BinOp → Option Solidity.BinaryOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | .mod => some .mod
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | .eq => some .eq
  | .ne => some .ne
  | .and => some .boolAnd
  | .or => some .boolOr
  | _ => none

def Formula.source : Formula → Option Expr
  | .number s => some (.literal (.number (str s)))
  | .boolean x => some (.literal (.bool x))
  | .unary op t => do
    return .unary (match op with | .not => .logicalNot | .neg => .neg) (← t.source)
  | .name x => some (.ident (str x))
  | .field x => some (.member (.ident "msg") (str x))
  | .call x args => do
    let vs ← args.mapM Formula.source
    return .call (.ident (str x)) (vs.map Arg.positional)
  | .binary k a b => do return .binary (← sourceOp k) (← a.source) (← b.source)
  | .choice c a b => do return .ternary (← c.source) (← a.source) (← b.source)

/-- The spec export's alias for the sole return value, named or unnamed. -/
def kwResult : List Nat := [114, 101, 115, 117, 108, 116]

/-- Parameters shadow the result alias. Keep the return name in scope even
when forbidden, so a precondition cannot read a shadowed storage variable
instead. Only loop hints have locals; they are not in the entry state. -/
private def Formula.resolve (sc : Scope) (out : Option (List Nat)) :
    Bool → List String → Formula → Option Spec.Term
  | _, _, .number s => some (.lit (digitsVal s))
  | _, _, .boolean x => some (.lit (if x then 1 else 0))
  | post, xs, .unary op x => .un op <$> x.resolve sc out post xs
  | post, xs, .name x => do
    if xs.contains (str x) then
      guard post
      return .var (str x)
    if let some i := indexOf? x sc.params then return .arg i
    if out == some x || x == kwResult then
      guard (post && out.isSome)
      return .ret 0
    slotWord <$> indexOf? x sc.vars
  | _, _, .field x => some (.env (if x == kwValue then .value else .sender))
  | post, xs, .call x [a] =>
    if post && x == kwOld then Spec.Term.old <$> a.resolve sc out false xs else none
  | _, _, .call .. => none
  | post, xs, .binary k a b =>
    do return .bin k (← a.resolve sc out post xs) (← b.resolve sc out post xs)
  | post, xs, .choice c a b => do
    return .ite (← c.resolve sc out post xs) (← a.resolve sc out post xs) (← b.resolve sc out post xs)

def sourceExpr (ts : List Tok) : Option (Expr × List Tok) := do
  let (x, rest) ← formula ts
  return (← x.source, rest)

/-- A postcondition over the argument, storage and return scopes. -/
def Formula.condition (sc : Scope) (out : Option (List Nat)) (x : Formula) :=
  x.resolve sc out true []

def condition (sc : Scope) (out : Option (List Nat)) (line : List Nat)
    (post : Bool := true) (locals : List String := []) : Option Spec.Term := do
  guard (completeLine line)
  let (x, []) ← formula (← tokens line) | none
  x.resolve sc out post locals

end SolidCore.Verify.SourceText.Words
