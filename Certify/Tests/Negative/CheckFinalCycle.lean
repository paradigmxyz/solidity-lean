import Lean

/-! # `certify check-final` on a proof module that forged a declaration

The cases `lake exe certifyTest check-final` runs beside its own (`tests/certify/CertifyTest.lean`
registers them): fixture modules compiled with the toolchain's `lean`, then `check-final` run on
them as `certify` runs it. The proof module adds `n_fake : False := n_fake` with the kernel check
switched off, and the final proves the statement from it (through `Classical.em`, so the axiom
checks see an allowed axiom and nothing else). Replayed on the built environment, where `n_fake`
already is, the kernel checks the copy against the unchecked original and accepts it; replayed on
the proof module's imports only, the kernel does not know `n_fake` when it checks its value. The
control: a proof module with an inductive type and a structure (their constructors, recursors,
projections and the definitions Lean makes for them) checks. Both fixtures carry the headline's
non-vacuity companion (`Satisfiable` beside the statement, `satisfiable` in the final), which
check-final requires, so only the replay tells them apart.

The shadows: an import accepts a theorem that two modules declare with one type, and resolves its
name to the declaration of the module imported last. The final imports, after the proof module, a
module that declares again, with the kernel check switched off, a theorem of the proof module's
closure under its name and type, with an ill-typed proof (`propext` itself, so the axiom checks see
an allowed axiom and nothing else): the proof module's own theorem `n_lemma` (the shadow), or
`n_dep` of a module the proof module imports, which `n_lemma` uses (the dependency's shadow). The
final environment resolves the name to the ill-typed declaration, so check-final refuses both with
`kernel_replay`, naming the theorem. The control: the module after the proof module declares
`n_lemma` exactly as the proof module does (the twin), and check-final accepts it. -/

namespace Certify.Tests.Negative.CheckFinalCycle

open Lean System

def shapesStub : String :=
  "namespace SolidCore.Refinement.Shapes\ndef Certified (_ _ : Nat) (_ : ByteArray) : Prop := True\nend SolidCore.Refinement.Shapes\n"

def statementSrc : String :=
  "import ShapesStub\nnamespace Certified.n.Final\ndef runtimeBytes : List Nat := [96, 128, 96]\n" ++
  "def code : ByteArray := ⟨(runtimeBytes.map UInt8.ofNat).toArray⟩\n" ++
  "def Statement : Prop := [96, 128, 96] = runtimeBytes ∧ (SolidCore.Refinement.Shapes.Certified 0 0 code ∧ ∀ p : Prop, p ∨ ¬p)\n" ++
  -- The non-vacuity instance (Certify/Audit/NonVacuity.lean) of the claim: its ∀ p : Prop.
  "def Satisfiable : Prop := ∃ p : Prop, True\n" ++
  "end Certified.n.Final\n"

def finalSrc (proof : String) (imports : List String := []) : String :=
  "import n.Statement\nimport n.Helper\n" ++ String.join (imports.map (s!"import {·}\n")) ++
  "namespace Certified.n.Final\n" ++
  "theorem satisfiable : Satisfiable := ⟨True, trivial⟩\ntheorem final : Statement := " ++ proof ++
  "\nend Certified.n.Final\n"

/-- The proof module: `n_fake : False := n_fake`, added without the kernel's check. -/
def cycleHelper : String :=
  "import Lean\nopen Lean Elab Command Term Meta in\nrun_cmd liftTermElabM do\n" ++
  "  let opt := Name.mkStr (Name.mkStr .anonymous \"debug\") \"skipKernelTC\"\n" ++
  "  withOptions (·.setBool opt true) do\n" ++
  "    addDecl (.thmDecl { name := `n_fake, levelParams := [], type := mkConst ``False, value := mkConst `n_fake })\n"

def cycleProof : String :=
  "(Classical.em True).elim (fun _ => False.elim n_fake) (fun _ => False.elim n_fake)"

/-- The control's proof module: an inductive type, a structure, and definitions by them. -/
def typesHelper : String :=
  "inductive NColor where\n  | red\n  | green\n\nstructure NPair where\n  a : Nat\n  b : NColor\n\n" ++
  "def n_pick (p : NPair) : NColor := match p.b with\n  | .red => .green\n  | .green => .red\n\n" ++
  "theorem n_pick_red : n_pick ⟨0, .red⟩ = .green := rfl\n"

def goodProof : String := "⟨rfl, trivial, fun p => Classical.em p⟩"

/-- The theorem the shadows' proof modules prove the claim's second conjunct with. -/
def lemmaSrc (name value : String) : String :=
  s!"theorem {name} : ∀ p : Prop, p ∨ ¬p := {value}\n"

/-- A module that declares `name : ∀ p : Prop, p ∨ ¬p` with the kernel check switched off and the
ill-typed proof `propext`. -/
def shadowSrc (name : String) : String :=
  "import Lean\nopen Lean Elab Command Term Meta in\nrun_cmd liftTermElabM do\n" ++
  "  let opt := Name.mkStr (Name.mkStr .anonymous \"debug\") \"skipKernelTC\"\n" ++
  "  let ty ← instantiateMVars (← elabTerm (← `(∀ p : Prop, p ∨ ¬p)) none)\n" ++
  "  withOptions (·.setBool opt true) do\n" ++
  s!"    addDecl (.thmDecl \{ name := `{name}, levelParams := [], type := ty, value := mkConst ``propext })\n"

def lemmaProof : String := "⟨rfl, trivial, n_lemma⟩"

/-- What the tests read of `check-final`'s result line. -/
structure CheckResult where
  ok : Bool
  «class» : Option String := none
  error : Option String := none
  deriving FromJson

def contains (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- Compiles the modules, in order, into DIR (each `(name, source)`). -/
def compile (lean : String) (dir : FilePath) (mods : List (String × String)) : IO Unit := do
  for (m, src) in mods do
    let rel : FilePath := FilePath.mk (m.replace "." "/")
    let file := dir / rel.addExtension "lean"
    if let some p := file.parent then IO.FS.createDirAll p
    IO.FS.writeFile file src
    let args := #["-o", (dir / rel.addExtension "olean").toString, file.toString]
    let o ← IO.Process.output { cmd := lean, args, cwd := dir, env := #[("LEAN_PATH", some dir.toString)] }
    unless o.exitCode == 0 do
      throw <| IO.userError s!"cannot build fixture {dir} ({m}): {o.stdout}{o.stderr}"

/-- Runs `check-final n n.Helper 608060` (the test runtime: SELF `--certify`) on the fixture DIR;
its exit code, its result decoded, and its output. -/
def checkFinal (self sysroot : String) (dir : FilePath) : IO (UInt32 × Except String CheckResult × String) := do
  let env := #[("LEAN_PATH", some dir.toString), ("LEAN_SYSROOT", some sysroot), ("CERTIFY_TRUSTED_ROOTS", none),
    ("CERTIFY_TEST_CGROUP_ROOT", none), ("CERTIFY_TEST_PROC_ROOT", none)]
  let o ← IO.Process.output { cmd := self, args := #["--certify", "check-final", "n", "n.Helper", "608060"], env }
  let line := (o.stdout.splitOn "\n").filter (!·.isEmpty) |>.getLast?.getD ""
  return (o.exitCode, Json.parse line >>= fromJson?, o.stdout ++ o.stderr)

/-- The cases: each its name, whether it holds, and what to show when it does not. -/
def cases (self lean sysroot : String) (tmp : FilePath) : IO (Array (String × Bool × String)) := do
  -- `before`: modules the proof module imports; `after`: modules the final imports after it.
  let pkg (name helper proof : String) (before after : List (String × String) := []) : IO FilePath := do
    let d := tmp / name
    if ← d.pathExists then IO.FS.removeDirAll d
    IO.FS.createDirAll d
    compile lean d ([("ShapesStub", shapesStub)] ++ before ++ [("n.Helper", helper)] ++ after ++
      [("n.Statement", statementSrc), ("n.Final", finalSrc proof (after.map (·.1)))])
    return d
  let mut out := #[]
  let (code, r, text) ← checkFinal self sysroot (← pkg "cf-cycle" cycleHelper cycleProof)
  let refused := match r with | .ok v => code == 1 && !v.ok | .error _ => false
  out := out.push ("check-final refuses a final from a self-referential declaration the kernel never checked",
    refused, text)
  let named := match r with
    | .ok v => v.«class» == some "kernel_replay" && contains (v.error.getD "") "n_fake" &&
        contains (v.error.getD "") "unknown constant"
    | .error _ => false
  out := out.push ("the kernel replay on the proof module's imports refuses it (unknown constant n_fake)",
    named, text)
  let (code, r, text) ← checkFinal self sysroot (← pkg "cf-types" typesHelper goodProof)
  out := out.push ("check-final accepts a proof module with an inductive type and a structure",
    code == 0 && (match r with | .ok v => v.ok | .error _ => false), text)
  let shadowed (r : Except String CheckResult) (code : UInt32) (n : String) : Bool := match r with
    | .ok v => code == 1 && !v.ok && v.«class» == some "kernel_replay" && contains (v.error.getD "") n
    | .error _ => false
  let (code, r, text) ← checkFinal self sysroot (← pkg "cf-shadow"
    (lemmaSrc "n_lemma" "fun p => Classical.em p") lemmaProof (after := [("n.Shadow", shadowSrc "n_lemma")]))
  out := out.push ("check-final refuses a proof module theorem the final resolves to an ill-typed shadow (kernel_replay, n_lemma)",
    shadowed r code "n_lemma", text)
  let (code, r, text) ← checkFinal self sysroot (← pkg "cf-shadow-dep"
    ("import n.Base\n" ++ lemmaSrc "n_lemma" "n_dep") lemmaProof
    (before := [("n.Base", lemmaSrc "n_dep" "fun p => Classical.em p")])
    (after := [("n.Shadow", shadowSrc "n_dep")]))
  out := out.push ("check-final refuses a theorem the replay uses that the final resolves to an ill-typed shadow (kernel_replay, n_dep)",
    shadowed r code "n_dep", text)
  let (code, r, text) ← checkFinal self sysroot (← pkg "cf-twin"
    (lemmaSrc "n_lemma" "fun p => Classical.em p") lemmaProof
    (after := [("n.Twin", lemmaSrc "n_lemma" "fun p => Classical.em p")]))
  out := out.push ("check-final accepts a theorem the final imports again from another module, declared the same",
    code == 0 && (match r with | .ok v => v.ok | .error _ => false), text)
  return out

end Certify.Tests.Negative.CheckFinalCycle
