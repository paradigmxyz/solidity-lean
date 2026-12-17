import Certify.Negative.Final

/-! # `Final.check` replays the proof module on its imports only

A proof module can add a declaration with the kernel check switched off whose value refers to
itself (`fake : False := fake`) and a final that uses it. Replayed on an environment that already
holds `fake` (the built environment itself), the kernel would check the copy against the unchecked
original. `check` must refuse it on both bases: on the environment before the proof module the
kernel does not know `fake` when it checks `fake`'s value, and on the built environment `fake` is
already in the base. Two controls check: a final listed before the lemma it uses (the replay orders
the declarations by what they use), and a proof module that declares an inductive type, its
constructors and recursor, and a definition by it. Every case runs in a copy of the environment
thrown away afterwards (`withoutModifyingEnv`). -/

namespace Certify.Tests.Negative.FinalReplay

open Lean Certify.Negative.Final

def contains (s pat : String) : Bool := (s.splitOn pat).length > 1

def thm (n : Name) (ty v : Expr) : Declaration := .thmDecl { name := n, levelParams := [], type := ty, value := v }
def dfn (n : Name) (ty v : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

/-- A result in a few words: the class and what the kernel or the replay says. -/
def summary : Except Refusal Unit → String
  | .ok () => "ACCEPTED"
  | .error r =>
    let d := r.describe
    let what := if contains d "unknown constant" then "unknown constant"
      else if contains d "already in the replay's base" then "already present"
      else d
    s!"REFUSED {r.cls.name}: {what}"

/-- info: before: REFUSED kernel_replay: unknown constant
full environment: REFUSED kernel_replay: already present -/
#guard_msgs in
#eval show CoreM Unit from withoutModifyingEnv do
  let stmt := `ReviewCycle.Statement
  let fake := `ReviewCycle.fake
  let fin := `ReviewCycle.final
  addDecl (dfn stmt (mkSort .zero) (mkConst ``True))
  let before := (← getEnv).toKernelEnv
  withOptions (·.setBool `debug.skipKernelTC true) do
    addDecl (thm fake (mkConst ``False) (mkConst fake))
  addDecl (thm fin (mkConst stmt) (mkApp2 (mkConst ``False.elim [.zero]) (mkConst stmt) (mkConst fake)))
  let env ← getEnv
  let target : Target := { final := fin, statement := stmt, owned := fun _ => true, replay := #[fake, fin] }
  for (label, base) in [("before", before), ("full environment", env.toKernelEnv)] do
    IO.println s!"{label}: {summary (← check env base target)}"

-- The controls: the final listed before the lemma it uses, and an inductive type with its
-- constructors, recursor and a definition by it, replayed on the environment before them.
/-- info: lemma after the final: ACCEPTED
inductive type: ACCEPTED -/
#guard_msgs in
#eval show CoreM Unit from withoutModifyingEnv do
  let stmt := `ReplayOk.Statement
  addDecl (dfn stmt (mkSort .zero) (mkConst ``True))
  let before := (← getEnv).toKernelEnv
  addDecl (thm `ReplayOk.lemma (mkConst ``True) (mkConst ``True.intro))
  addDecl (thm `ReplayOk.final (mkConst stmt) (mkConst `ReplayOk.lemma))
  let env ← getEnv
  let t1 : Target :=
    { final := `ReplayOk.final, statement := stmt, owned := fun _ => true,
      replay := #[`ReplayOk.final, `ReplayOk.lemma] }
  let r ← check env before t1
  IO.println s!"lemma after the final: {summary r}"
  let color := `ReplayOk.Color
  let ty := mkConst color
  let ctors : List Constructor := [{ name := color ++ `red, type := ty }, { name := color ++ `green, type := ty }]
  addDecl (.inductDecl [] 0 [{ name := color, type := mkSort (.succ .zero), ctors }] false)
  addDecl (dfn `ReplayOk.pick ty (mkConst (color ++ `red)))
  let env ← getEnv
  let t2 : Target :=
    { final := `ReplayOk.final, statement := stmt, owned := fun _ => true,
      replay := #[`ReplayOk.pick, color ++ `rec, color ++ `green, color, color ++ `red,
        `ReplayOk.final, `ReplayOk.lemma] }
  let r ← check env before t2
  IO.println s!"inductive type: {summary r}"

end Certify.Tests.Negative.FinalReplay
