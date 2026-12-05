import Lean
import Certify.Loop.Record
import Certify.Loop.Budget

/-!
# `lake exe certify loop-obligations` and `loop-while-probe`

The loop route's verdicts without any module text: the commands' plans (`Certify.Loop.Obl.plan`,
`Certify.Loop.While.plan`, `GenWhile.whileData`) evaluated in the interpreter over the built
modules that hold the stage, the cut certificate and the source.

    certify loop-obligations --import M… --stage0 C --cut C --source-unit C --contract NAME
      --sel N --nargs N [--fuel N] [--files K] [--route erasure|while --candidate F]
      [--heartbeats N]
    certify loop-while-probe --import M… --stage0 C --cut C --source-unit C --contract NAME
      --sel N --nargs N [--fuel N] [--src-out F --mir-out F] [--heartbeats N]

`loop-obligations` prints `{"ok":true,"format":"loop obligations 1","route":…,"modules":[…],
"measure":…,"sequents":…}` (the module stems the commands declare, relative to the loop's
directory) and exits 0, or prints `{"ok":false,"step":"obligations"|"while","reason":…}` and exits 2.
`loop-while-probe` prints `{"ok":true,"format":"while probe 1","base":n}` or the refusal at step
`while`.

The executable imports only Lean: at run time it imports the given modules with
`Certify.Loop.OblEntry` and evaluates that module's entry (`obligationsJson`, `whileJson`,
`whileProbeJson`) on the named constants in the interpreter, within `--heartbeats N` thousand
heartbeats (`Certify.Loop.cliHeartbeatsDefault` without it); running out is the refusal at step `evaluate`.
-/

namespace Certify.Loop.OblCli

open Lean Meta

/-- A usage error, printed as JSON; exit 2. -/
def usageError (msg : String) : IO UInt32 := do
  IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]))
  return 2

structure Opts where
  imports : Array Name := #[]
  stage0 : Name := .anonymous
  cut : Name := .anonymous
  srcUnit : Name := .anonymous
  contract : String := ""
  sel : Nat := 0
  nargs : Nat := 0
  fuel : Nat := 2 ^ 256 + 8
  files : Nat := 8
  route : String := "erasure"
  candidate? : Option String := none
  srcOut? : Option String := none
  mirOut? : Option String := none
  heartbeats : Nat := Certify.Loop.cliHeartbeatsDefault

def parseNat (s : String) : Except String Nat :=
  if s.startsWith "0x" then
    (s.drop 2).foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then .ok (16 * n + (c.toNat - '0'.toNat))
      else if 'a' ≤ c ∧ c ≤ 'f' then .ok (16 * n + (c.toNat - 'a'.toNat + 10))
      else .error s!"not a number: {s}") (.ok 0)
  else match s.toNat? with
    | some n => .ok n
    | none => .error s!"not a number: {s}"

def parse : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--import" :: m :: r, o => parse r { o with imports := o.imports.push m.toName }
  | "--stage0" :: c :: r, o => parse r { o with stage0 := c.toName }
  | "--cut" :: c :: r, o => parse r { o with cut := c.toName }
  | "--source-unit" :: c :: r, o => parse r { o with srcUnit := c.toName }
  | "--contract" :: c :: r, o => parse r { o with contract := c }
  | "--sel" :: n :: r, o => do parse r { o with sel := ← parseNat n }
  | "--nargs" :: n :: r, o => do parse r { o with nargs := ← parseNat n }
  | "--fuel" :: n :: r, o => do parse r { o with fuel := ← parseNat n }
  | "--files" :: n :: r, o => do
    -- The plan splits the sequents into this many proof modules: none would prove nothing.
    let k ← parseNat n
    if k == 0 then .error "--files takes a positive number of proof modules, not 0"
    parse r { o with files := k }
  | "--route" :: s :: r, o => parse r { o with route := s }
  | "--candidate" :: f :: r, o => parse r { o with candidate? := some f }
  | "--src-out" :: f :: r, o => parse r { o with srcOut? := some f }
  | "--mir-out" :: f :: r, o => parse r { o with mirOut? := some f }
  | "--heartbeats" :: n :: r, o => do parse r { o with heartbeats := ← Certify.Loop.cliHeartbeatsOf n }
  | a :: _, _ => .error s!"unknown argument {a}"

/-- The checked contract's term (the class method at the source unit's instance). -/
def contractExpr (o : Opts) : MetaM Expr :=
  mkAppM `SolidCore.Solidity.TypeCheck.CheckedInput.contract #[mkConst o.srcUnit, mkStrLit o.contract]

/-- The entry's common arguments: the stage, the cut, the contract, the selector, the argument
count and the fuel. -/
def baseArgs (o : Opts) : MetaM (Array Expr) := do
  return #[mkConst o.stage0, mkConst o.cut, ← contractExpr o, mkNatLit o.sel, mkNatLit o.nargs, mkNatLit o.fuel]

/-- Imports the run's modules with `Certify.Loop.OblEntry`, evaluates the entry application
`mk` builds and prints its line; exit 0 when it is `"ok":true`, else 2. -/
def evalEntry (o : Opts) (mk : MetaM Expr) : IO UInt32 := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let mods := (#[`Certify.Loop.OblEntry] ++ o.imports).map fun m => ({ module := m } : Import)
  let env ← importModules mods {} (loadExts := true)
  let ctx ← Certify.Loop.cliContext "<certify>" o.heartbeats
  let k : MetaM String := do
    let e ← mk
    unsafe Meta.evalExpr String (mkConst `String) e
  let out ← match ← ((k.run' {} {}).toIO ctx { env }).toBaseIO with
    | .ok (out, _) => pure out
    | .error err =>
      pure (Certify.Loop.StepRefusal.json "evaluate" s!"within --heartbeats {o.heartbeats}: {err}").compress
  IO.println out
  match Json.parse out with
  | .ok j => return (if Certify.Loop.recordOk j then 0 else 2)
  | .error _ => return 2

/-- `loop-obligations`. -/
def obligations (args : List String) : IO UInt32 := do
  let o ← match parse args {} with
    | .ok o => pure o
    | .error e => return ← usageError e
  match o.route with
  | "erasure" =>
    evalEntry o do
      return mkAppN (mkConst `Certify.Loop.OblEntry.obligationsJson) ((← baseArgs o).push (mkNatLit o.files))
  | "while" =>
    let some c := o.candidate?
      | usageError "--route while takes --candidate (a loop_candidate document)"
    let ct ← IO.FS.readFile c
    evalEntry o do
      return mkAppN (mkConst `Certify.Loop.OblEntry.whileJson)
        ((← baseArgs o) ++ #[mkNatLit o.files, mkStrLit ct])
  | r => usageError s!"unknown route {r}"

/-- `loop-while-probe`. -/
def whileProbe (args : List String) : IO UInt32 := do
  let o ← match parse args {} with
    | .ok o => pure o
    | .error e => return ← usageError e
  evalEntry o do
    return mkAppN (mkConst `Certify.Loop.OblEntry.whileProbeJson) (← baseArgs o)

/-- The usage lines, for the `lake exe certify` registry (`Certify.Cli.commands`). -/
def obligationsUsage : String :=
  "--import M… --stage0 C --cut C --source-unit C --contract NAME --sel N --nargs N [--fuel N] [--files K] [--route erasure|while --candidate F] [--heartbeats N]"

def whileProbeUsage : String :=
  "--import M… --stage0 C --cut C --source-unit C --contract NAME --sel N --nargs N [--fuel N] [--heartbeats N]"

end Certify.Loop.OblCli
