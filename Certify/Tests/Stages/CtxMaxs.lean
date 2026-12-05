import Certify.Stages.AsmCert

/-! # The routes with contexts read `maxs` against their contexts

On `runContexts`, `knownContexts` and `boundedMemory` an `asm_cert`'s `maxs` restates, block by block,
the largest `max` of the block's contexts (`Certify.Stages.ctxMaxs`), and the reader refuses one that
does not (`Certify.Stages.checkCtxMaxs`). For the schema 2.5 fixture of each route, the unmodified
document is read, and each of four `maxs` lists is refused: empty, one block short, one block extra,
and one block's maximum one higher. -/

open Lean Certify.Stages

namespace Certify.Tests.Stages.CtxMaxs

/-- The schema 2.5 fixtures of the three routes. -/
def fixtures : List String :=
  ["Certify/Tests/fixtures/v2.5/asm_cert_run_contexts.json",
   "Certify/Tests/fixtures/v2.5/asm_cert_known_contexts.json",
   "Certify/Tests/fixtures/v2.5/asm_cert_bounded_memory.json"]

/-- The mutations of a `maxs` list, by name. -/
def mutations (maxs : List Nat) : List (String × List Nat) :=
  [("empty", []), ("truncated", maxs.dropLast), ("extra", maxs ++ [0]),
   ("inconsistent", match maxs with | m :: ms => (m + 1) :: ms | [] => [1])]

/-- The fixture at `path`, decoded once at its version (`Certify.Schema.openAsmCert`). -/
def bodyOf (path : String) : IO AsmCertJ := do
  let j ← IO.ofExcept (Certify.Schema.parseDocument (← IO.FS.readFile path))
  IO.ofExcept (Certify.Schema.openAsmCert j)

/-- info: 3 fixtures: unmodified read; empty, truncated, extra and inconsistent maxs refused -/
#guard_msgs in #eval show IO Unit from do
  for path in fixtures do
    let d ← bodyOf path
    let maxs := d.maxs
    -- The test has something to test: each fixture's maxs are nonempty and its own.
    if maxs.isEmpty then throw <| IO.userError s!"{path}: no maxs"
    match d.toDoc with
    | .ok _ => pure ()
    | .error f => throw <| IO.userError s!"{path}: the unmodified document is refused: {f.message}"
    for (what, m) in mutations maxs do
      match ({ d with maxs := m } : AsmCertJ).toDoc with
      | .ok _ => throw <| IO.userError s!"{path}: {what} maxs {m} accepted"
      | .error f =>
        unless (f.message.splitOn "is not each block's largest context max").length == 2 do
          throw <| IO.userError s!"{path}: {what} maxs refused for another reason: {f.message}"
  IO.println s!"{fixtures.length} fixtures: unmodified read; empty, truncated, extra and inconsistent maxs refused"

end Certify.Tests.Stages.CtxMaxs
