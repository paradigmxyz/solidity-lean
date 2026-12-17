import Lean

/-!
# Transport kernel proofs as data

An external olean is executable input to the Lean toolchain. Never import
one provided by a certificate producer. Transport *only* proof terms and
definitions, as a directed acyclic graph. The verifier constructs every
node from earlier indices and replays the result in the kernel. No tag
for admitting an axiom, importing a module, executing a tactic, loading
an extension, or declaring a partial, opaque or unsafe constant exists.

This is not a new proof checker. A bug in expression reconstruction must
still produce a kernel proof of the independently expected statement.
-/

namespace Certify.Translation.ProofData
open Lean

inductive Component where
  | str (parent : Nat) (text : String)
  | num (parent index : Nat)
  deriving ToJson, FromJson, Inhabited

inductive Universe where
  | succ (level : Nat)
  | max (left right : Nat)
  | imax (left right : Nat)
  | param (name : Nat)
  deriving ToJson, FromJson, Inhabited

inductive Term where
  | bvar (index : Nat)
  | sort (level : Nat)
  | const (name : Nat) (levels : List Nat)
  | app (fn arg : Nat)
  | lam (name type body binder : Nat)
  | pi (name type body binder : Nat)
  | letE (name type value body : Nat) (nondep : Bool)
  | nat (digits : String)
  | str (text : String)
  | proj (name index body : Nat)
  deriving ToJson, FromJson, Inhabited, BEq, Hashable

inductive Kind where
  | proof
  | abbrev
  | opaqueHint
  | regular (height : Nat)
  deriving ToJson, FromJson, Inhabited

structure Decl where
  name : Nat
  params : List Nat
  type : Nat
  body : Nat
  kind : Kind
  deriving ToJson, FromJson, Inhabited

structure Tape where
  names : Array Component := #[]
  levels : Array Universe := #[]
  terms : Array Term := #[]
  decls : Array Decl := #[]
  deriving ToJson, FromJson, Inhabited

private structure Index where
  tape : Tape := {}
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  -- Memoize the input DAG. Only the encoded node identifies an output
  -- term: dropping metadata can make two different parent terms equal.
  terms : Std.HashMap ExprStructEq Nat := {}
  nodes : Std.HashMap Term Nat := {}
  deriving Inhabited

private abbrev Encoder := StateT Index (Except String)

private def binder : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

private def name (n : Name) : Encoder Nat := do
  if let some k := (← get).names[n]? then return k
  let part ← match n with
    | .anonymous => return 0
    | .str p s => pure (Component.str (← name p) s)
    | .num p i => pure (Component.num (← name p) i)
  modifyGet fun s =>
    let k := s.tape.names.size + 1
    (k, { s with names := s.names.insert n k, tape := { s.tape with names := s.tape.names.push part } })

private def level (u : Level) : Encoder Nat := do
  if let some k := (← get).levels[u]? then return k
  let node ← match u with
    | .zero => return 0
    | .succ a => pure (Universe.succ (← level a))
    | .max a b => pure (Universe.max (← level a) (← level b))
    | .imax a b => pure (Universe.imax (← level a) (← level b))
    | .param n => pure (Universe.param (← name n))
    | .mvar .. => throw "unresolved universe"
  modifyGet fun s =>
    let k := s.tape.levels.size + 1
    (k, { s with levels := s.levels.insert u k, tape := { s.tape with levels := s.tape.levels.push node } })

private def expr (e : Expr) : Encoder Nat := do
  if let some k := (← get).terms[ExprStructEq.mk e]? then return k
  let node ← match e with
    | .bvar i => pure (Term.bvar i)
    | .sort u => pure (Term.sort (← level u))
    | .const n ls => pure (Term.const (← name n) (← ls.mapM level))
    | .app f a => pure (Term.app (← expr f) (← expr a))
    | .lam n t b k => pure (Term.lam (← name n) (← expr t) (← expr b) (binder k))
    | .forallE n t b k => pure (Term.pi (← name n) (← expr t) (← expr b) (binder k))
    | .letE n t v b nd => pure (Term.letE (← name n) (← expr t) (← expr v) (← expr b) nd)
    | .lit (.strVal val) => pure (Term.str val)
    | .lit (.natVal val) => pure (Term.nat (toString val))
    | .proj n i b => pure (Term.proj (← name n) i (← expr b))
    | .mdata _ b => return ← expr b
    | .fvar .. | .mvar .. => throw "unresolved expression"
  modifyGet fun s =>
    if let some k := s.nodes[node]? then
      (k, { s with terms := s.terms.insert ⟨e⟩ k })
    else
      let k := s.tape.terms.size
      (k, { s with
        terms := s.terms.insert ⟨e⟩ k
        nodes := s.nodes.insert node k
        tape := { s.tape with terms := s.tape.terms.push node } })

private def entry (ci : ConstantInfo) : Encoder Unit := do
  let (kind, value) ← match ci with
    | .thmInfo v => pure (Kind.proof, v.value)
    | .defnInfo v =>
      unless v.safety == .safe do throw s!"not a safe definition: {ci.name}"
      let k := match v.hints with
        | .opaque => Kind.opaqueHint
        | .abbrev => Kind.abbrev
        | .regular h => Kind.regular h.toNat
      pure (k, v.value)
    | _ => throw s!"not a definition or theorem: {ci.name}"
  let d : Decl := ⟨← name ci.name, ← ci.levelParams.mapM name, ← expr ci.type, ← expr value, kind⟩
  modify fun s => { s with tape := { s.tape with decls := s.tape.decls.push d } }

def encode (constants : Array ConstantInfo) : Except String Tape := do
  let (_, s) ← (constants.forM entry).run {}
  return s.tape

private def ref {α : Type} (a : Array α) (i : Nat) : Except String α :=
  match a[i]? with
  | some x => .ok x
  | none => .error s!"proof data: index {i} outside 0..<{a.size}"

private def bi : Nat → Except String BinderInfo
  | 0 => .ok .default
  | 1 => .ok .implicit
  | 2 => .ok .strictImplicit
  | 3 => .ok .instImplicit
  | _ => .error "proof data: unknown binder"

private def Term.decode (names : Array Name) (levels : Array Level) (terms : Array Expr)
    (t : Term) : Except String Expr := do
  let e := ref terms
  match t with
  | .bvar i => return .bvar i
  | .sort i => return .sort (← ref levels i)
  | .const n us => return .const (← ref names n) (← us.mapM (ref levels))
  | .app f a => return .app (← e f) (← e a)
  | .lam n ty b k => return .lam (← ref names n) (← e ty) (← e b) (← bi k)
  | .pi n ty b k => return .forallE (← ref names n) (← e ty) (← e b) (← bi k)
  | .letE n ty v b nd => return .letE (← ref names n) (← e ty) (← e v) (← e b) nd
  | .proj n i b => return .proj (← ref names n) i (← e b)
  | .nat s =>
    let some v := s.toNat? | throw "proof data: malformed natural"
    unless toString v == s do throw "proof data: noncanonical natural"
    return .lit (.natVal v)
  | .str s => return .lit (.strVal s)

private def Decl.decode (names : Array Name) (terms : Array Expr) (d : Decl) :
    Except String ConstantInfo := do
  let n ← ref names d.name
  if n.isAnonymous then throw "proof data: anonymous declaration"
  let type ← ref terms d.type
  let value ← ref terms d.body
  if type.hasLooseBVars || value.hasLooseBVars then throw s!"proof data: open declaration {n}"
  let levelParams ← d.params.mapM (ref names)
  let v : ConstantVal := { name := n, type, levelParams }
  let defn (hints : ReducibilityHints) : ConstantInfo :=
    .defnInfo { toConstantVal := v, safety := .safe, hints, value }
  match d.kind with
  | .proof => return .thmInfo { toConstantVal := v, value }
  | .abbrev => return defn .abbrev
  | .opaqueHint => return defn .opaque
  | .regular k =>
    unless k < 2 ^ 32 do throw "proof data: invalid definition height"
    return defn (.regular k.toUInt32)

/-- This is a structural decoding, not a type check. Each node refers to
previous nodes only. The caller still has to reject any name already in
its library, enforce exact reachability and check *all* declarations. -/
def decode (t : Tape) : Except String (Array ConstantInfo) := do
  let mut names := #[Name.anonymous]
  for step in t.names do
    let n ← match step with
      | .str p s => pure (Name.str (← ref names p) s)
      | .num p i => pure (Name.num (← ref names p) i)
    names := names.push n
  let mut levels := #[Level.zero]
  for step in t.levels do
    let u ← match step with
      | .succ a => pure (Level.succ (← ref levels a))
      | .max a b => pure (Level.max (← ref levels a) (← ref levels b))
      | .imax a b => pure (Level.imax (← ref levels a) (← ref levels b))
      | .param n => pure (Level.param (← ref names n))
    levels := levels.push u
  let mut terms := #[]
  for node in t.terms do
    let e ← node.decode names levels terms
    terms := terms.push e
  let mut seen := NameSet.empty
  let mut out := #[]
  for row in t.decls do
    let ci ← row.decode names terms
    if seen.contains ci.name then throw s!"proof data: duplicate declaration {ci.name}"
    seen := seen.insert ci.name
    out := out.push ci
  return out

end Certify.Translation.ProofData
