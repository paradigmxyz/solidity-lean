import Certify.Audit.Common
import Certify.Audit.Detach

/-! # One imported environment at a time

`importEnv` maps the imported modules' oleans into memory that stays until the regions are freed; a
command that imports a second environment while the first is alive needs both (a module already
mapped is read into memory again). `withEnv mods act` runs `act` on `importEnv mods` and frees the
environment's regions before returning, so that the next import reuses that memory; `act`'s result
and any error are detached first (`Detach`), and nothing else of the environment outlives the call
that ran `act`.

`withReplayEnvs proofMod finalMod act` loads the two environments of a kernel replay of `proofMod`
at once, sharing the oleans: `base`, the closure of what `proofMod` imports (exactly `importEnv` of
its imports), and `env`, the closure of `finalMod`, the module whose theorem rests on `proofMod`,
the second extending the first's import state by `finalMod`. The replay reads the proof module's
declarations in `env`, as the final module's environment resolves them, not in `proofMod`'s own
closure: a name declared again by another module the final imports (a theorem of the same type,
which an import accepts) resolves there to the declaration imported last. `env` holds the final
module's closure, every module's whole data (a root outside the module system imports every module
with `importAll`), but in another order than `importEnv #[finalMod]`: the base's modules first. The
order decides only which of several declarations of one name a name resolves to, so a replay on
`env` speaks for the final environment only where they are all the same
(`Certify.Negative.Final.bindingRefusal?`). -/

namespace Certify.Audit

open Lean

/-- Runs `act` on the loaded environments, returning its detached result and the regions to free.
A call of its own: when it returns, nothing it read from the environments is alive. -/
@[noinline] unsafe def runPhaseUnsafe [Detach α] (load : IO (Environment × Environment))
    (act : Environment → Environment → IO α) : IO (Except IO.Error α × Array CompactedRegion) := do
  let (env, aux) ← load
  let regions := env.header.regions
  let r ← (act env aux).toBaseIO
  return (detach r, regions)

unsafe def withEnvsUnsafe [Detach α] (load : IO (Environment × Environment))
    (act : Environment → Environment → IO α) : IO α := do
  let (r, regions) ← runPhaseUnsafe load act
  for rg in regions do rg.free
  IO.ofExcept r

/-- `act env aux` for the environments `load` returns, whose regions are all `env`'s, freed before
it returns; its result detached. -/
@[implemented_by withEnvsUnsafe]
opaque withEnvs [Detach α] (load : IO (Environment × Environment))
    (act : Environment → Environment → IO α) : IO α

/-- `act` on `importEnv mods`, whose memory is freed before it returns; its result detached. -/
def withEnv [Detach α] (mods : Array Name) (act : Environment → IO α) : IO α :=
  withEnvs (do let env ← importEnv mods; pure (env, env)) fun env _ => act env

/-- The modules `m` imports, as its olean records them. -/
unsafe def oleanImportsUnsafe (m : Name) : IO (Array Name) := do
  let (d, rg) ← readModuleData (← findOLean m)
  let ms := d.imports.map fun i => Name.detach i.module
  rg.free
  return ms

@[implemented_by oleanImportsUnsafe]
opaque oleanImports (m : Name) : IO (Array Name)

/-- `base` (the closure of `proofMod`'s imports, as `importEnv` makes it) and `env` (`finalMod`'s
closure, the base's modules first) from one load: the first import state's modules, then those
`finalMod` adds. -/
def loadReplayEnvs (proofMod finalMod : Name) : IO (Environment × Environment) := do
  initSearchPath (← findSysroot)
  let imports := (← oleanImports proofMod).map ({ module := · } : Name → Import)
  withImporting do
    let (_, s) ← (importModulesCore imports).run
    let base ← finalizeImport s imports {} (leakEnv := false) (loadExts := false)
    let (_, s) ← (importModulesCore #[{ module := finalMod }]).run s
    let env ← finalizeImport s #[{ module := finalMod }] {} (leakEnv := false) (loadExts := false)
    return (env, base)

/-- `act env base` for `loadReplayEnvs proofMod finalMod`, whose memory is freed before it returns. -/
def withReplayEnvs [Detach α] (proofMod finalMod : Name) (act : Environment → Environment → IO α) :
    IO α :=
  withEnvs (loadReplayEnvs proofMod finalMod) act

end Certify.Audit
