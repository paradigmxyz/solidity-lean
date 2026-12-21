import Lean
import Certify.Schema.Sha256

/-!
# The canonical printing of an expression

`canon` writes every constructor of an expression out with constant names, universe levels,
literals, binder kinds and binder names; with `raw := false` macro scopes are erased from binder
names, since a hygienic binder's name carries the counter of the file that made it and nothing
else. Two expressions with equal canonical printings are the same up to those counters.

Every name (of a constant, a binder, a free or metavariable, a structure, a universe parameter) is
written structurally by `canonName`, never by `Name.toString`, whose escaping is not injective
(`«?a.b»` and `«?a».b` both print `?a.b`): `(name C₁ … Cₙ)`, its components from the root,
each a string component as `s`, its UTF-8 byte length in decimal, `:` and its bytes verbatim,
or a numeric component as `n` and its decimal value. The anonymous name is `(name)`. A level is
written by `canonLevel`: `z`, `(succ l)`, `(max a b)`, `(imax a b)`, `(param N)` and
`(lmvar N)`, with `N` a name as above. A string literal is `(str`, its byte length, `:`, its bytes
and `)`. Each piece's end is known from its text alone (a string from its length), so distinct
names, levels and expressions never print alike. `Certify/CANON.md` gives the whole printing for
readers outside Lean.

The digest of a statement's value under `canon false` is the statement's identity across the
interchange: `replay_receipt.statement_sha256`, check-final's `statement_sha256` probe and the
statement part's top-level `statement_sha256` probe (`probes.statement_sha256` of its report,
beside the `record` probe, which does not carry it) all carry it, and `statement-dump` digests
declarations the same way.
-/

namespace Certify.Audit

open Lean

/-- The structural printing of one name component: `s`, the byte length, `:` and the bytes of a
string component; `n` and the value of a numeric one. -/
def canonComponent : Name → String
  | .str _ s => s!"s{s.utf8ByteSize}:{s}"
  | .num _ i => s!"n{i}"
  | .anonymous => ""

/-- The structural printing of a name: `(name`, each component from the root after a space, `)`. -/
def canonName (n : Name) : String :=
  "(name" ++ String.join (n.components.map fun c => " " ++ canonComponent c) ++ ")"

/-- The structural printing of a universe level. -/
def canonLevel : Level → String
  | .zero => "z"
  | .succ l => s!"(succ {canonLevel l})"
  | .max a b => s!"(max {canonLevel a} {canonLevel b})"
  | .imax a b => s!"(imax {canonLevel a} {canonLevel b})"
  | .param n => s!"(param {canonName n})"
  | .mvar m => s!"(lmvar {canonName m.name})"

/-- The structural printing of a list of levels: `[`, the levels separated by spaces, `]`. -/
def canonLevels (ls : List Level) : String := "[" ++ " ".intercalate (ls.map canonLevel) ++ "]"

/-- The canonical printing of `e`; `raw` keeps binder names' macro scopes. -/
partial def canon (raw : Bool) : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar f => s!"(fvar {canonName f.name})"
  | .mvar m => s!"(mvar {canonName m.name})"
  | .sort l => s!"(sort {canonLevel l})"
  | .const n ls => s!"(const {canonName n} {canonLevels ls})"
  | .app f a => s!"(app {canon raw f} {canon raw a})"
  | .lam n t b bi => s!"(lam {nm raw n} {repr bi} {canon raw t} {canon raw b})"
  | .forallE n t b bi => s!"(pi {nm raw n} {repr bi} {canon raw t} {canon raw b})"
  | .letE n t v b nd => s!"(let {nm raw n} {nd} {canon raw t} {canon raw v} {canon raw b})"
  | .lit (.natVal n) => s!"(nat {n})"
  | .lit (.strVal s) => s!"(str {s.utf8ByteSize}:{s})"
  | .mdata m e => s!"(mdata {m.size} {canon raw e})"
  | .proj s i e => s!"(proj {canonName s} {i} {canon raw e})"
where nm (raw : Bool) (n : Name) : String := canonName (if raw then n else n.eraseMacroScopes)

/-- The SHA-256 of a string's UTF-8 bytes, as lowercase hex. -/
def digest (s : String) : String := Certify.Sha256.hexDigest s.toUTF8

/-- The statement digest of a statement constant: the digest of its value's canonical printing,
or `none` when `stmt` is not a definition. -/
def statementSha256With? (find : Name → Option ConstantInfo) (stmt : Name) : Option String :=
  match find stmt with
  | some (.defnInfo d) => some (digest (canon false d.value))
  | _ => none

def statementSha256? (env : Environment) (stmt : Name) : Option String :=
  statementSha256With? (fun n => env.find? n) stmt

end Certify.Audit
