import Certify.Audit.Canon

/-! The canonical printing a statement's digest is taken of (`Certify.Audit.Canon`): a golden
printing of a small statement, macro scopes erased from binder names, and the digest of a statement
constant, the one `replay_receipt.statement_sha256` and check-final's `statement_sha256` carry.
Names are printed structurally: two statements naming the constants `«?canon112.x»` (`True`) and
`«?canon112».x` (`False`), whose names `Name.toString` prints alike, have different digests, and
every name of up to three components over a set of escaping edge cases (dots, `«»`, numeric
components, the empty string, the printing's own punctuation) prints differently from every other,
as a constant and as a universe parameter. -/

open Lean Certify.Audit

/-- `True`, under a one-component name with a dot in it. -/
def «?canon112.x» : Prop := True

/-- `False`, under the two-component name `Name.toString` prints like the one above. -/
def «?canon112».x : Prop := False

namespace Certify.Tests.Canon

def S : Prop := ∀ n : Nat, n + 0 = n

/-- info: "(pi (name s1:n) Lean.BinderInfo.default (const (name s3:Nat) []) (app (app (app (const (name s2:Eq) [(succ z)]) (const (name s3:Nat) [])) (app (app (app (app (app (app (const (name s4:HAdd s4:hAdd) [z z z]) (const (name s3:Nat) [])) (const (name s3:Nat) [])) (const (name s3:Nat) [])) (app (app (const (name s8:instHAdd) [z]) (const (name s3:Nat) [])) (const (name s10:instAddNat) []))) #0) (app (app (app (const (name s5:OfNat s5:ofNat) [z]) (const (name s3:Nat) [])) (nat 0)) (app (const (name s12:instOfNatNat) []) (nat 0))))) #0))" -/
#guard_msgs in #eval show MetaM String from do
  let some v := ((← getEnv).find? `Certify.Tests.Canon.S).bind (·.value?) | return "no value"
  return canon false v

-- The digest of the statement constant is the digest of that printing.
#eval show MetaM Unit from do
  let env ← getEnv
  let some v := (env.find? `Certify.Tests.Canon.S).bind (·.value?) | throwError "no value"
  unless statementSha256? env `Certify.Tests.Canon.S == some (digest (canon false v)) do
    throwError "the statement digest is not the digest of the canonical printing"
  unless (statementSha256? env `Nat.add_zero).isNone do
    throwError "a theorem has a statement digest"

/-! ## Names are printed structurally -/

/-- A statement that is `True`. -/
def NameTrue : Prop := «?canon112.x»

/-- A statement that is `False`. -/
def NameFalse : Prop := «?canon112».x

example : NameTrue := trivial
example : ¬ NameFalse := id

-- `Name.toString` prints the two names alike; their statements' digests differ.
#eval show MetaM Unit from do
  let a : Name := .str .anonymous "?canon112.x"
  let b : Name := .str (.str .anonymous "?canon112") "x"
  unless a != b && toString a == toString b do
    throwError "the control's names are not two names Name.toString prints alike: {a} {b}"
  let env ← getEnv
  unless env.contains a && env.contains b do throwError "the control's constants are missing"
  let some da := statementSha256? env `Certify.Tests.Canon.NameTrue | throwError "no digest of NameTrue"
  let some db := statementSha256? env `Certify.Tests.Canon.NameFalse | throwError "no digest of NameFalse"
  if da == db then throwError "a True and a False statement have one digest: {da}"

/-- The components the names below are made of: string components with dots, guillemets,
spaces, the printing's own punctuation, a leading `?` or `#` (which `Name.toString` does not
escape), a length-like prefix and the empty string, and numeric components. -/
def atoms : List (Name → Name) :=
  (["", ".", "a", "b", "a.b", "«a»", "«", "»", "?x", "#x", " ", ")", "(name", "s1:a", "1", "a b"].map
    fun s n => Name.str n s) ++ ([0, 1, 12].map fun i n => Name.num n i)

/-- Every name of at most three components over `atoms`. -/
def names : List Name :=
  let step (ns : List Name) : List Name := ns.flatMap fun n => atoms.map (· n)
  let one := step [.anonymous]
  let two := step one
  [.anonymous] ++ one ++ two ++ step two

/-- The number of distinct values of `f` over `names`. -/
def distinct (f : Name → String) : Nat :=
  (names.foldl (fun (s : Std.HashSet String) n => s.insert (f n)) {}).size

-- The names are all different (19 atoms: 1 + 19 + 19^2 + 19^3 of them), and each prints
-- differently, as a constant and as a universe parameter; `Name.toString` does not.
#eval show MetaM Unit from do
  let k := atoms.length
  unless k == 19 && names.length == 1 + k + k ^ 2 + k ^ 3 do
    throwError "{names.length} names of {k} atoms"
  unless (names.foldl (fun (s : Std.HashSet Name) n => s.insert n) {}).size == names.length do
    throwError "the names are not all different"
  let asConst := distinct fun n => canon false (.const n [])
  let asParam := distinct fun n => canon false (.sort (.param n))
  unless asConst == names.length && asParam == names.length do
    throwError "{names.length} names, {asConst} constant printings, {asParam} level printings"
  if distinct toString == names.length then
    throwError "Name.toString tells these names apart, so this check tests nothing"

end Certify.Tests.Canon
