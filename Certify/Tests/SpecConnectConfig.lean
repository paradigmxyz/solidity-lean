import Certify.SpecConnect.Part

/-! # A request's routes as the spec connection's options (`configOfRequest`)

`generic` routes select nothing, a `loopErasure` route `--loops` on the run's `LoopCore`, a `while` route
also its obligation module, an `unrolled` route the unrolled stage, and the constructor's widths
`--ctor-args` under `--loops`. -/

open Lean Certify.Schema Certify.SpecConnect

/-- The request fixture's body with the routes `rs` and the constructor widths `ws`. -/
def reqWith (rs : Array FunctionRoute) (ws : Array Nat) : IO CertifyRequest := do
  let text ← IO.FS.readFile "Certify/Tests/fixtures/certify_request.json"
  let some j := (Json.parse text).toOption | throw (IO.userError "fixture does not parse")
  let some r := (fromJson? (α := CertifyRequest) (j.getObjValD "body")).toOption | throw (IO.userError "no request")
  return { r with routes := rs, constructorWidths := ws }

#eval show MetaM Unit from do
  let env ← getEnv
  let B := `Certified.entry_example.gen.Entry.Spec.Entry
  -- generic: the Lowering core, no loops, the constructor decided by the core module.
  let c ← reqWith #[{ function := "Entry.echo", selector := 1, route := .generic }] #[]
  let cfg := configOfRequest env c B
  unless cfg.namespace == `Certified.entry_example.Lowering && !cfg.loops && cfg.whiles.isEmpty &&
      cfg.ctorArgs.isNone && cfg.imports.isEmpty && cfg.ghostFixed && cfg.moduleName == `entry_example.SpecConnect do
    throwError "generic: wrong options"
  -- Each proof's budget is the request's heartbeats, not a larger default.
  unless cfg.heartbeats == c.lean.heartbeats do
    throwError "generic: proof budget {cfg.heartbeats}, request {c.lean.heartbeats}"
  -- loopErasure: --loops on LoopCore; constructor widths give --ctor-args.
  let c ← reqWith #[{ function := "Entry.sum", selector := 2, route := .loopErasure 0 }] #[2 ^ 256 - 1]
  let cfg := configOfRequest env c B
  unless cfg.namespace == `Certified.entry_example.LoopCore && cfg.loops && cfg.whiles.isEmpty &&
      cfg.ctorArgs == some true do
    throwError "loopErasure: wrong options"
  let c ← reqWith #[{ function := "Entry.sum", selector := 2, route := .loopErasure 0 }] #[]
  unless (configOfRequest env c B).ctorArgs == some false do throwError "loopErasure without widths: wrong options"
  -- while: --loops --while with the obligation module the driver lays out.
  let c ← reqWith #[{ function := "Horn.ok_transfer", selector := 3, route := .while 0 },
    { function := "Horn.f", selector := 4, route := .generic }] #[]
  let cfg := configOfRequest env c B
  let w : WhileInput := ⟨"Horn.ok_transfer", `entry_example.Loops.ok_transfer.Obl, `Certified.entry_example.Loops.ok_transfer⟩
  unless cfg.loops && cfg.whiles.size == 1 && cfg.whiles[0]! == w do
    throwError "while: wrong options {repr cfg.whiles}"
  -- unrolled: the unrolled stage, without --loops.
  let c ← reqWith #[{ function := "Entry.sum", selector := 2, route := .unrolled 0 ⟨4⟩ }] #[]
  let cfg := configOfRequest env c B
  unless !cfg.loops && cfg.imports == #[`Verify.Generic.UnrollSpec] do throwError "unrolled: wrong options"
