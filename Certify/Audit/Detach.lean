import Lean
import Certify.Audit.Json

/-! # Values that outlive the environment they were read from

`Certify.Audit.withEnv` frees an imported environment's memory (its modules' compacted regions) before
it returns, so that a command that reads several environments in turn needs the memory of one at a
time rather than of all of them together. A value read from an environment (a `Name`, the `String`
of a literal, the `Expr` of a declaration) may live in those regions; `Detach.detach` copies it into
memory of its own, so that it stays valid once they are freed. Every value `withEnv` returns is
detached, and so is any error it rethrows. -/

namespace Certify.Audit

open Lean

/-- A copy of a value that refers to no object it was made from. -/
class Detach (α : Type) where
  detach : α → α

export Detach (detach)

/-- A string's own copy: its characters into a new string. -/
def freshString (s : String) : String := String.ofList s.toList

/-- A number's own copy: a big number is an object of its own, which this computes anew. -/
def freshNat (n : Nat) : Nat := n / 2 * 2 + n % 2

instance : Detach String := ⟨freshString⟩
instance : Detach Nat := ⟨freshNat⟩
instance : Detach Bool := ⟨id⟩
instance : Detach UInt32 := ⟨id⟩
instance : Detach Unit := ⟨id⟩
instance : Detach Int := ⟨fun | .ofNat n => .ofNat (freshNat n) | .negSucc n => .negSucc (freshNat n)⟩
instance [Detach α] : Detach (Option α) := ⟨fun | some a => some (detach a) | none => none⟩
instance [Detach α] [Detach β] : Detach (α × β) := ⟨fun (a, b) => (detach a, detach b)⟩
instance [Detach α] : Detach (Array α) := ⟨fun xs => xs.map detach⟩
instance [Detach α] : Detach (List α) := ⟨fun xs => xs.map detach⟩
instance [Detach ε] [Detach α] : Detach (Except ε α) := ⟨fun | .ok a => .ok (detach a) | .error e => .error (detach e)⟩

/-- A name's own copy. -/
def Name.detach : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (Name.detach p) (freshString s)
  | .num p n => .num (Name.detach p) (freshNat n)

instance : Detach Name := ⟨Name.detach⟩

/-- A universe level's own copy. -/
def Level.detach : Level → Level
  | .zero => .zero
  | .succ l => .succ (Level.detach l)
  | .max a b => .max (Level.detach a) (Level.detach b)
  | .imax a b => .imax (Level.detach a) (Level.detach b)
  | .param n => .param (Name.detach n)
  | .mvar m => .mvar ⟨Name.detach m.name⟩

instance : Detach Level := ⟨Level.detach⟩

instance : Detach Substring.Raw := ⟨fun s => { str := freshString s.str, startPos := s.startPos, stopPos := s.stopPos }⟩

instance : Detach SourceInfo := ⟨fun
  | .original l p t e => .original (detach l) p (detach t) e
  | .synthetic p e c => .synthetic p e c
  | .none => .none⟩

instance : Detach Syntax.Preresolved := ⟨fun
  | .namespace ns => .namespace (detach ns)
  | .decl n fs => .decl (detach n) (detach fs)⟩

/-- A syntax tree's own copy. -/
partial def Syntax.detach : Syntax → Syntax
  | .missing => .missing
  | .node i k args => .node (Detach.detach i) (Name.detach k) (args.map Syntax.detach)
  | .atom i v => .atom (Detach.detach i) (freshString v)
  | .ident i raw v pre => .ident (Detach.detach i) (Detach.detach raw) (Name.detach v) (Detach.detach pre)

instance : Detach Syntax := ⟨Syntax.detach⟩

instance : Detach DataValue := ⟨fun
  | .ofString s => .ofString (freshString s)
  | .ofBool b => .ofBool b
  | .ofName n => .ofName (Name.detach n)
  | .ofNat n => .ofNat (freshNat n)
  | .ofInt i => .ofInt (detach i)
  | .ofSyntax s => .ofSyntax (Syntax.detach s)⟩

instance : Detach MData := ⟨fun m => ⟨detach m.entries⟩⟩

instance : Detach Literal := ⟨fun
  | .natVal n => .natVal (freshNat n)
  | .strVal s => .strVal (freshString s)⟩

/-- An expression's own copy, each shared subterm copied once (by its address, which stays valid
while the original is alive). -/
unsafe def Expr.detachUnsafe (e : Expr) : Expr :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap USize Expr) Expr := do
    let k := ptrAddrUnsafe e
    if let some c := (← get)[k]? then return c
    let c ← match e with
      | .bvar i => pure (.bvar (freshNat i))
      | .fvar id => pure (.fvar ⟨Name.detach id.name⟩)
      | .mvar id => pure (.mvar ⟨Name.detach id.name⟩)
      | .sort l => pure (.sort (Level.detach l))
      | .const n ls => pure (.const (Name.detach n) (ls.map Level.detach))
      | .app f a => return .app (← go f) (← go a)
      | .lam n t b bi => return .lam (Name.detach n) (← go t) (← go b) bi
      | .forallE n t b bi => return .forallE (Name.detach n) (← go t) (← go b) bi
      | .letE n t v b nd => return .letE (Name.detach n) (← go t) (← go v) (← go b) nd
      | .lit l => pure (.lit (detach l))
      | .mdata m b => return .mdata (detach m) (← go b)
      | .proj s i b => return .proj (Name.detach s) (freshNat i) (← go b)
    modify (·.insert k c)
    return c

@[implemented_by Expr.detachUnsafe]
opaque Expr.detach (e : Expr) : Expr

instance : Detach Expr := ⟨Expr.detach⟩

/-- A result value's own copy. -/
partial def JVal.detach : JVal → JVal
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (Certify.Audit.detach n)
  | .str s => .str (freshString s)
  | .arr xs => .arr (xs.map JVal.detach)
  | .obj kvs => .obj (kvs.map fun (k, v) => (freshString k, JVal.detach v))

instance : Detach JVal := ⟨JVal.detach⟩

/-- An error's own copy: its message. -/
instance : Detach IO.Error := ⟨fun e => IO.userError (freshString (toString e))⟩

end Certify.Audit
