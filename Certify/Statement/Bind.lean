import Lean

/-!
# Whether a theorem binds to the fresh export (bind.lean.in)

\`bindsTo env gen t proofs\`: whether theorem \`t\`'s statement (and, with \`proofs\`, its proof) reaches,
through the definitions it unfolds to, a constant of the freshly exported stages (a module under
\`gen\`, such as its Bytecode or Manifest). \`statement-binds MODULE... -- GEN THEOREM...\` imports the
modules and gives, as JSON, each theorem's two answers, for the driver's binding check of the
end-to-end theorems (it was a template appended to a scratch file and read back from printed lines).
-/

namespace Certify.Statement.Bind

open Lean

def bindsTo (env : Environment) (gen : Name) (t : Name) (proofs : Bool) : Bool := Id.run do
  let fresh (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => gen.isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  let skip (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      [`Init, `Std, `Lean, `Mathlib, `EthLib, `EvmYul, `Batteries, `Aesop, `Qq].any (·.isPrefixOf m)
    | none => false
  let some ci := env.find? t | return false
  let mut todo : List Name := ci.type.getUsedConstants.toList ++
    (match ci with | .thmInfo d => if proofs then d.value.getUsedConstants.toList else [] | _ => [])
  let mut seen : NameSet := {}
  let mut steps := 0
  while steps < 200000 do
    match todo with
    | [] => return false
    | n :: rest =>
      todo := rest
      steps := steps + 1
      if seen.contains n then continue
      seen := seen.insert n
      if fresh n then return true
      if skip n then continue
      match env.find? n with
      | some (.defnInfo d) => todo := d.value.getUsedConstants.toList ++ todo
      | some (.thmInfo d) => if proofs then todo := d.value.getUsedConstants.toList ++ todo
      | _ => pure ()
  return false

/-- \`statement-binds MODULE... -- GEN THEOREM...\` -/
unsafe def mainImpl (args : List String) : IO UInt32 := do
  let (mods, rest) := args.span (· != "--")
  match rest with
  | "--" :: gen :: thms@(_ :: _) =>
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules (mods.map fun m => { module := m.toName }).toArray {} (loadExts := true)
    let gen := gen.toName
    let rows := thms.map fun (t : String) =>
      let tn := t.toName
      Json.mkObj [("theorem", Json.str t), ("statement", Json.bool (bindsTo env gen tn false)),
        ("proof", Json.bool (bindsTo env gen tn true)), ("exists", Json.bool (env.find? tn).isSome)]
    IO.println (Json.mkObj [("ok", true), ("gen", toString gen), ("binding", Json.arr rows.toArray)]).compress
    return 0
  | _ =>
    IO.println (Json.mkObj [("ok", false), ("error", "usage"), ("message", "statement-binds MODULE... -- GEN THEOREM...")]).compress
    return 2

@[implemented_by mainImpl] opaque main : List String → IO UInt32

end Certify.Statement.Bind
