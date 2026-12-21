import Verify.SourceText.Words
import Verify.SourceText.Scalars

/-!
# Statements in the word reader

Keep blocks, argument order, checks, and loop headers in the syntax being
compared with the imported source. This is a parser, not an interpreter:
no constant folding or control-flow simplification is performed here.
-/

namespace SolidCore.Verify.SourceText.Words
open SolidCore.Solidity

private def assignOp : List Nat → Option AssignOp
  | [61] => some .assign
  | [43, 61] => some .addAssign
  | [45, 61] => some .subAssign
  | [42, 61] => some .mulAssign
  | _ => none

private def incOp (pre : Bool) : List Nat → Option UnaryOp
  | [43, 43] => some (if pre then .preIncrement else .postIncrement)
  | [45, 45] => some (if pre then .preDecrement else .postDecrement)
  | _ => none

private def update : List Tok → Option (Expr × List Tok)
  | .sym op :: .ident x :: ts => do
    return (.unary (← incOp true op) (.ident (str x)), ts)
  | .ident x :: .sym op :: ts => do
    let lhs := Expr.ident (str x)
    if let some u := incOp false op then return (.unary u lhs, ts)
    let a ← assignOp op
    let (e, rest) ← sourceExpr ts
    return (.assign lhs a e, rest)
  | _ => none

private def localDecl : List Tok → Option (Stmt × List Tok)
  | .ident ty :: .ident x :: rest => do
    let t ← scalar ty
    let vars : List VarBinding := [{name := some (str x), ty := some t.source}]
    match rest with
    | .sym [59] :: ts => some (.varDecl vars none, ts)
    | .sym [61] :: ts => do
      let (e, .sym [59] :: tail) ← sourceExpr ts | none
      return (.varDecl vars (some e), tail)
    | _ => none
  | _ => none

/-- A literal reason is an actual positional argument, not a comment.
Do not rewrite a two-argument check to a one-argument check. -/
private def requirement (ts : List Tok) : Option (Stmt × List Tok) := do
  let (c, rest) ← sourceExpr ts
  let (reason, .sym [41] :: .sym [59] :: tail) ← (match rest with
    | .sym [44] :: .sym (34 :: msg) :: more =>
      some ([Arg.positional (.literal (.string (str msg)))], more)
    | .sym [44] :: more => do
      let (e, more) ← sourceExpr more
      return ([Arg.positional e], more)
    | more => some ([], more)) | none
  return (.expr (.call (.ident "require") (.positional c :: reason)), tail)

/-- Only a method with an external policy can carry proof hints. These
names are for checking hints, not for resolving the method's policy. -/
structure BodyScope where
  entry : Option Scope := none
  locals : List String := []

private def BodyScope.after (sc : BodyScope) : Stmt → BodyScope
  | .varDecl [v] _ => {sc with locals := v.name.toList ++ sc.locals}
  | _ => sc

/-- The spec exporter (spec_lean.rs) does not export loop proof steps and
the solc importer does not put documentation in a Stmt. Check every line
against the loop-head scope, but never assume it or add it to the external
contract. In particular a trusted assumption is not a loop invariant. -/
private def loopDocs (sc : BodyScope) (decreases : Bool) : List (List Nat) → Bool
  | [] => true
  | line :: rest => Id.run do
    let some entry := sc.entry | return false
    let (tag, text) := (dropSpaces line).span fun n => !isSpace n
    let measure := str tag == "@custom:decreases"
    unless (measure && !decreases) || str tag == "@custom:invariant" do return false
    unless (condition entry none text true sc.locals).isSome do return false
    return loopDocs sc (decreases || measure) rest

mutual
/-- A block reader consumes the closing brace. -/
def block (sc : BodyScope) : Nat → List Tok → Option (List Stmt × List Tok)
  | 0, _ => none
  | _ + 1, .sym [125] :: ts => some ([], ts)
  | n + 1, ts => do
    let (s, rest) ← statement sc n ts
    let (ss, more) ← block (sc.after s) n rest
    return (s :: ss, more)

def statement (sc : BodyScope) : Nat → List Tok → Option (Stmt × List Tok)
  | 0, _ => none
  | n + 1, ts@(.doc _ :: _) => do
    let (docs, rest) := takeDocs ts
    let (loop, tail) ← statement sc n rest
    let head ← match loop with
      | .forLoop (some init) .. => some (sc.after init)
      | .whileLoop .. => some sc
      | _ => none
    guard (loopDocs head false docs)
    return (loop, tail)
  | n + 1, .sym [123] :: ts => do
    let (ss, rest) ← block sc n ts
    return (.block ss, rest)
  | n + 1, .ident kw :: .sym [40] :: ts => do
    if str kw == "for" then
      let (init, ts) ← localDecl ts
      let (c, .sym [59] :: ts) ← sourceExpr ts | none
      let (post, .sym [41] :: ts) ← update ts | none
      let (body, rest) ← statement (sc.after init) n ts
      return (.forLoop (some init) (some c) (some post) body, rest)
    if str kw == "require" then return ← requirement ts
    if str kw == "return" then
      let (e, .sym [59] :: rest) ← sourceExpr (.sym [40] :: ts) | none
      return (.returnValues (some e), rest)
    if str kw != "while" && str kw != "if" then
      let (e@(.call ..), .sym [59] :: tail) ← sourceExpr (.ident kw :: .sym [40] :: ts) | none
      return (.expr e, tail)
    let (c, .sym [41] :: ts) ← sourceExpr ts | none
    let (body, rest) ← statement sc n ts
    if str kw == "while" then return (.whileLoop c body, rest)
    if let .ident alt :: more := rest then
      if str alt == "else" then
        let (other, tail) ← statement sc n more
        return (.ifElse c body (some other), tail)
    return (.ifElse c body none, rest)
  | _ + 1, ts => do
    if let .ident kw :: rest := ts then
      if (scalar kw).isSome then return ← localDecl ts
      if str kw == "return" then
        let (e, .sym [59] :: tail) ← sourceExpr rest | none
        return (.returnValues (some e), tail)
    let (e, .sym [59] :: tail) ← update ts | none
    return (.expr e, tail)
end

def functionBody (sc : BodyScope) : List Tok → Option (Stmt × List Tok)
  | .sym [123] :: ts => do
    let (ss, tail) ← block sc (2 * ts.length + 1) ts
    return (.block ss, tail)
  | _ => none

end SolidCore.Verify.SourceText.Words
