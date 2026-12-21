import Lean

/-!
Enumerate the fixed checker's actual import graph once, in the trusted
build tree. Never run discovery over a submitted proof or proof store.
The checker loads Entry at run time, not via an import in Main.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← getBuildDir)
  let env ← importModules #[{ module := `Certify.Translation.Entry }] {}
  for m in env.header.modules do
    let path ← findOLean m.module
    IO.println (Json.arr #[toJson m.module.toString, toJson path.toString]).compress
