import Certify.Audit.Cgroup
import Certify.Audit.Canon

/-! # `certify replay`: the kernel replay of a theorem's constant closure

```
certify replay REQUEST --memory MB [--shards N]
certify replay MODULE THEOREM STATEMENT PREFIX --receipt FILE --toolchain DIR --memory MB [--shards N] [--document FILE]
certifyTest --certify replay-account PREFIX N FILE --theorem THEOREM --statement STATEMENT --toolchain DIR [--document FILE]
```

`replay` imports MODULE with every olean part (private ones included) and checks:
* THEOREM is a theorem whose type is exactly the constant STATEMENT, and beside it (in THEOREM's
  namespace) the non-vacuity companion `satisfiable` is a theorem whose type is exactly the
  constant `Satisfiable` (docs/CERTIFICATION_TARGET.md, "Non-vacuity"); a replay without it is
  refused, and the closure replayed is the union of both;
* THEOREM's closure, every constant its type and value mention and theirs, down to Init, with each
  inductive's whole mutual block, constructors and recursors, and each constructor's and recursor's
  inductive, holds no unsafe or partial constant (the kernel replay would skip it) and no axiom
  beyond propext, Classical.choice and Quot.sound (sorryAx, Lean.ofReduceBool, Lean.trustCompiler
  and every declared one fail it);
* the kernel accepts every constant of the closure, replayed from an empty environment, so each is
  checked against only constants of the closure, and each stored constructor and recursor equals the
  one the kernel generates for its inductive.
Nothing is skipped for its module or package: Init, Std, Lean and Mathlib constants of the closure
are checked like this package's own.

The closure's groups (an inductive block is one group) are dealt round-robin to N shards (default
1) in the plan's order. Each shard is a worker process of its own (this executable, re-invoked as
`replay-shard`) on its own kernel environment, in a cgroup of its own capped at MB MiB with no swap:
`replay` refuses to start unless its own cgroup admits the run, and a worker refuses to import anything
unless it is in its capped cgroup (`Certify.Audit.Cgroup`, Certify/README.md). A shard checks every
constant but the proofs of other shards' theorems, which it takes as axioms of the same type, whose
types it checks. Each shard leaves its record, PREFIX.K-of-N.{plan,proofs,out,status}: the closure,
one "NAME GROUP KIND" line per constant sorted by name; the theorems whose proofs it checked,
sorted; its report (ADMITTED, CLOSURE, AXIOMS, SHARD, then REPLAYED only on success); and its
worker's exit status. Options are read strictly (`Certify.Audit.parseArgs`): an unknown,
repeated or incomplete option is a usage error.

`replay-account` (which `replay` runs on its records; a command of the test executable only, since it
writes a receipt without running the kernel) counts the replay only when every shard
exits 0, reports its memory admission (one ADMITTED line) and reports replaying the closure of THEOREM as shard K of N without a test-only defect, all
shards planned the same closure (sorted, each constant once, THEOREM a theorem of it), every shard
names the companion with its statement (one `COMPANION NS.satisfiable : NS.Satisfiable` line) and
the closure holds both, it holds no axiom beyond the three, and the shards' checked proofs are an exact disjoint union of its theorems;
and only when this executable's kernel is the toolchain DIR's (the same Lean commit). It then
writes FILE, the receipt (JSON: the closure's count, digest, kinds and constants, its axioms, each
shard, the checker and the tool with their digests, in the order and form the record has held it),
and with `--document` the same receipt as the interchange's `replay_receipt` document
(`Certify.Schema`: the envelope, keys sorted).

For the negative tests only, `--tamper NAME DONOR` gives theorem NAME theorem DONOR's proof and
`--omit NAME` leaves NAME out of the closure. Each adds a defect, none can remove one, and a run
with either is never accounted for. -/

namespace Certify.Audit.Replay

open Lean

/-! ## Text helpers (the records are text, read back as the accounting has always read them) -/

/-- The lines of a text, as Python's `splitlines` gives them for `\n`-separated text. -/
def lines (s : String) : List String :=
  let ps := s.splitOn "\n"
  if ps.getLast? == some "" then ps.dropLast else ps

/-- The whitespace-separated words of a line. -/
def words (s : String) : List String :=
  (s.toList.splitBy (fun a b => a.isWhitespace == b.isWhitespace)).filterMap fun cs =>
    if cs.all Char.isWhitespace then none else some (String.ofList cs)

def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

def dropPrefix? (s p : String) : Option String :=
  if s.toList.take p.length == p.toList then some (String.ofList (s.toList.drop p.length)) else none

def digits? (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all Char.isDigit then s.toNat? else none

/-- Leading decimal digits of `s` and the rest. -/
def splitDigits (s : String) : String × String :=
  (String.ofList (s.toList.takeWhile Char.isDigit), String.ofList (s.toList.dropWhile Char.isDigit))

/-- A shard's success line: (constants, proofs, theorem, shard, shards). -/
def parseReplayed (l : String) : Option (Nat × Nat × String × Nat × Nat) := do
  let r ← dropPrefix? l "REPLAYED "
  let (a, r) := splitDigits r
  let r ← dropPrefix? r " constants, "
  let (b, r) := splitDigits r
  let r ← dropPrefix? r " theorem proofs, of the closure of "
  let parts := r.splitOn " (shard "
  let [thm, tail] := parts | none
  if thm.isEmpty || thm.toList.any Char.isWhitespace then none
  let (k, tail) := splitDigits tail
  let tail ← dropPrefix? tail " of "
  let (n, tail) := splitDigits tail
  unless tail == ")" do none
  return (← digits? a, ← digits? b, thm, ← digits? k, ← digits? n)

def shardBase (pre : String) (k n : Nat) : String := s!"{pre}.{k}-of-{n}"

/-! ## The replay -/

/-- What every shard of one run shares: the closure (after any test-only defect), sorted by printed
name, each constant's group, and the groups numbered in plan order. -/
structure Plan where
  thm : Name
  stmt : Name
  rootGroup : Name
  closure : Std.HashMap Name ConstantInfo
  names : Array Name
  groups : Array Name
  idx : Std.HashMap Name Nat
  /-- The lines a shard prints before its own (TEST, CLOSURE, AXIOMS). -/
  header : String
  /-- The axioms of the closure beyond the three, if any. -/
  bad : List Name
  /-- The non-vacuity companion replayed with the theorem: its name, its statement and its group,
  when the environment holds one. -/
  companion : Option (Name × Name × Name) := none

def Plan.text (p : Plan) : String :=
  String.join <| (p.names.zip p.groups).toList.map fun (n, g) => s!"{n} {g} {kindOf p.closure[n]!}\n"

/-- Inspect the declarations actually replayed before reporting success. The check
can only reject, never change what the kernel sees. -/
private def runFrom (p : Plan) (k n : Nat) (initial : Kernel.Environment)
    (inherited : Std.HashMap Name ConstantInfo)
    (inspect : (Name → Option ConstantInfo) → Except String Unit) :
    IO (UInt32 × String × Array Name) := do
  let mut out := p.header
  unless p.bad.isEmpty do
    out := out ++ s!"replay: the closure of {p.thm} holds axioms beyond propext, Classical.choice and Quot.sound: {p.bad}\n"
    return ((1 : UInt32), out, #[])
  let mine (g : Name) : Bool := (p.idx[g]?.getD 0) % n == k
  let mut check : Std.HashMap Name ConstantInfo := {}
  let mut proofs : Array Name := #[]
  for nm in p.names, g in p.groups do
    let ci := p.closure[nm]!
    if let some checked := inherited[nm]? then
      -- These exact declarations were replayed by this command. A
      -- proof belonging to a different shard is never in this set.
      unless k == 0 && n == 1 && ci == checked do
        return (1, out ++ s!"replay: inconsistent common declaration {nm}\n", #[])
      if ci matches .thmInfo _ then proofs := proofs.push nm
      continue
    if !inherited.isEmpty then
      if let some generated := initial.find? nm then
        -- Replaying a shared nested inductive generates auxiliary
        -- recursors even if only one job mentions them. Compare the
        -- entire recursor, then submit it to the kernel replay below
        -- as well. Never inherit a theorem or any other extra name.
        match generated, ci with
        | .recInfo a, .recInfo b =>
          unless a == b do
            return (1, out ++ s!"replay: inconsistent generated recursor {nm}\n", #[])
        | _, _ => return (1, out ++ s!"replay: unexpected common declaration {nm}\n", #[])
    match ci with
    | .thmInfo t =>
      if mine g then
        check := check.insert nm ci
        proofs := proofs.push nm
      else
        check := check.insert nm (.axiomInfo { toConstantVal := t.toConstantVal, isUnsafe := false })
    | _ => check := check.insert nm ci
  out := out ++ s!"SHARD {k} {n} {proofs.size} theorem proofs to check\n"
  let replayed ← try initial.replay check catch e =>
    return ((1 : UInt32), out ++ s!"replay: the kernel rejects the closure of {p.thm}: {e}\n", proofs)
  for nm in p.names do
    unless (replayed.find? nm).isSome do
      return ((1 : UInt32), out ++ s!"replay: {nm} of the closure is not in the replayed environment\n", proofs)
  if mine p.rootGroup then
    let some (.thmInfo t) := replayed.find? p.thm
      | return ((1 : UInt32), out ++ s!"replay: {p.thm} is not a theorem of the replayed environment\n", proofs)
    unless t.type == .const p.stmt [] do
      return ((1 : UInt32), out ++ s!"replay: the replayed type of {p.thm} is not exactly {p.stmt}\n", proofs)
  if let some (c, cs, cg) := p.companion then
    if mine cg then
      let some (.thmInfo t) := replayed.find? c
        | return ((1 : UInt32), out ++ s!"replay: the companion {c} is not a theorem of the replayed environment\n", proofs)
      unless t.type == .const cs [] do
        return ((1 : UInt32), out ++ s!"replay: the replayed type of the companion {c} is not exactly {cs}\n", proofs)
  if let .error e := inspect (fun name => replayed.find? name) then
    return ((1 : UInt32), out ++ s!"replay: {e}\n", proofs)
  out := out ++ s!"REPLAYED {p.names.size} constants, {proofs.size} theorem proofs, of the closure of {p.thm} (shard {k} of {n})\n"
  return ((0 : UInt32), out, proofs)

/-- Start the ordinary replay with no declarations. The alternative below
also starts empty and never accepts a serialized environment. -/
def runShardChecking (p : Plan) (k n : Nat)
    (inspect : (Name → Option ConstantInfo) → Except String Unit) :
    IO (UInt32 × String × Array Name) := do
  runFrom p k n (← mkEmptyEnvironment).toKernelEnv {} inspect

structure ReplayJob where
  plan : Plan
  inspect : (Name → Option ConstantInfo) → Except String Unit

structure ReplayResult where
  log : String
  proofs : Array Name
  milliseconds : Nat

structure Together where
  sharedConstants : Nat
  sharedProofs : Nat
  sharedMs : Nat
  results : Array ReplayResult

/-- Intersect *library* declarations only. Never share a received proof,
even if two submitters chose the same names. The intersection must itself
be a closed dependency graph, including every mutual inductive block. -/
private def intersection (library : Environment) (jobs : Array ReplayJob) :
    Except String (Std.HashMap Name ConstantInfo) := do
  let some first := jobs[0]? | throw "empty replay group"
  for job in jobs do
    unless job.plan.bad.isEmpty do throw "forbidden axioms in replay group"
  let mut common := {}
  for name in first.plan.names do
    let some ci := library.find? name | continue
    unless jobs.all (fun j => j.plan.closure[name]? == some ci) do continue
    if ci.isUnsafe || ci.isPartial || ci.name != name then
      throw s!"invalid common declaration {name}"
    if ci matches .axiomInfo _ then
      unless allowedAxioms.contains name do throw s!"forbidden common axiom {name}"
    common := common.insert name ci
  for (name, ci) in common do
    for dep in neighbours (fun n => common[n]?) ci do
      unless common.contains dep do throw s!"common dependency missing: {name} needs {dep}"
  return common

/-- Recheck several independent closed proofs. The only work shared is
the common subgraph, replayed once from an empty kernel *now*. Each
remainder starts with that exact same immutable prefix, never the result
of another job. No shard assumptions, persistent cache or imported proof
environment are used. Only report success after every inspection. -/
def runTogether (library : Environment) (jobs : Array ReplayJob) : IO Together := do
  let t ← IO.monoMsNow
  let common ← IO.ofExcept (intersection library jobs)
  let base ← (← mkEmptyEnvironment).toKernelEnv.replay common
  let mut count := 0
  for (name, ci) in common do
    unless (base.find? name).isSome do throw (IO.userError s!"unreplayed declaration {name}")
    if ci matches .thmInfo _ then
      let some (.thmInfo _) := base.find? name | throw (IO.userError s!"unreplayed proof {name}")
      count := count + 1
  let sharedMs := (← IO.monoMsNow) - t
  let mut results := #[]
  for j in jobs do
    let start ← IO.monoMsNow
    let (exit, log, proofs) ← runFrom j.plan 0 1 base common j.inspect
    unless exit == 0 do throw (IO.userError log)
    results := results.push { log, proofs, milliseconds := (← IO.monoMsNow) - start }
  return ⟨common.size, count, sharedMs, results⟩

/-- One shard's kernel replay: its exit status and its report. -/
def runShard (p : Plan) (k n : Nat) : IO (UInt32 × String × Array Name) :=
  runShardChecking p k n fun _ => .ok ()

/-- The plan of a replay, or why there is none. -/
def planWith (find : Name → Option ConstantInfo) (thm stmt : Name)
    (tamper : Option (Name × Name)) (omitted : Option Name) :
    Except String Plan := do
  let some root := find thm | throw s!"the environment has no constant {thm}"
  let .thmInfo rootThm := root | throw s!"{thm} is not a theorem"
  unless rootThm.type == .const stmt [] do
    throw s!"the type of {thm} is not exactly {stmt}: {rootThm.type}"
  let mut closure ← closureOf find thm
  let some stmtSha := Certify.Audit.statementSha256With? find stmt
    | throw s!"{stmt} is not a definition with a value"
  let mut header := s!"STATEMENT_SHA256 {stmtSha}\n"
  -- The non-vacuity companion, NS.satisfiable : NS.Satisfiable beside NS.final, is replayed with
  -- it: the closure is the union of both, accounted as one. A replay without it is refused.
  let compThm := thm.getPrefix ++ `satisfiable
  let compStmt := thm.getPrefix ++ `Satisfiable
  let companion? ← match find compThm with
    | some (.thmInfo ct) =>
      unless ct.type == .const compStmt [] do
        throw s!"the type of the companion {compThm} is not exactly {compStmt}: {ct.type}"
      for (n, ci) in ← closureOf find compThm do
        closure := closure.insert n ci
      header := header ++ s!"COMPANION {compThm} : {compStmt}\n"
      pure (some (compThm, compStmt))
    | some _ => throw s!"{compThm} is not a theorem"
    -- Every published theorem has its companion (docs/CERTIFICATION_TARGET.md, "Non-vacuity").
    | none => throw s!"the non-vacuity companion {compThm} : {compStmt} is missing: a published theorem is replayed with it"
  if let some (n, d) := tamper then
    let some (.thmInfo t) := closure[n]? | throw s!"--tamper: {n} is not a theorem of the closure"
    let some (.thmInfo dt) := find d | throw s!"--tamper: {d} is not a theorem"
    closure := closure.insert n (.thmInfo { t with value := dt.value })
    header := header ++ s!"TEST tampered {n} with the proof of {d}\n"
  if let some n := omitted then
    unless closure.contains n do throw s!"--omit: {n} is not in the closure"
    closure := closure.erase n
    header := header ++ s!"TEST omitted {n}\n"
  -- Sorted by printed name, the order the accounting checks.
  let names := closure.toArray.map (·.1) |>.qsort fun a b => a.toString < b.toString
  let groups := names.map fun n => groupOf find closure[n]!
  let mut idx : Std.HashMap Name Nat := {}
  for g in groups do
    unless idx.contains g do idx := idx.insert g idx.size
  header := header ++ s!"CLOSURE {names.size} constants, {idx.size} groups\n"
  let axs := names.filter fun n => closure[n]! matches .axiomInfo _
  header := header ++ s!"AXIOMS {axs.toList}\n"
  let bad := axs.toList.filter fun a => !allowedAxioms.contains a
  let companion := companion?.map fun (c, cs) => (c, cs, groupOf find closure[c]!)
  return { thm, stmt, rootGroup := groupOf find root, closure, names, groups, idx, header, bad, companion }

/-- Resolve all dependencies in the imported environment. -/
def plan (env : Environment) (thm stmt : Name) (tamper : Option (Name × Name)) (omitted : Option Name) :
    Except String Plan :=
  planWith (fun n => env.find? n) thm stmt tamper omitted

/-! ## The accounting -/

/-- This executable's kernel is the toolchain's: DIR/bin/lean exists and reports the Lean commit
this executable was built with. Returns the real paths of the checker and the toolchain. -/
def checkToolchain (dir : String) : ExceptT String IO (String × String) := do
  let lean : System.FilePath := (dir : System.FilePath) / "bin" / "lean"
  unless ← lean.pathExists do throw s!"the toolchain {dir} has no bin/lean"
  let got ← realPathStr lean
  let out ← IO.Process.output { cmd := got, args := #["--githash"] }
  unless out.exitCode == 0 do throw s!"{got} --githash exits {out.exitCode}"
  unless trimWs out.stdout == Lean.githash do
    throw s!"this certify's kernel is Lean {Lean.githash}, not the toolchain's lean {got} ({trimWs out.stdout})"
  return (got, ← realPathStr dir)

structure ShardRec where
  shard : Nat
  proofs : List String
  replayed : Nat
  outSha : String

/-- The accounting of the shard records PREFIX.K-of-N.*: the receipt and the one-line summary,
or why the replay is not accounted for. -/
def account (pre : String) (n : Nat) (thm stmt toolchain : String) :
    ExceptT String IO (JVal × Certify.Schema.ReplayReceipt × String) := do
  if n == 0 then throw "the shard count is not a positive number"
  let (checker, tcReal) ← checkToolchain toolchain
  let mut shards : Array ShardRec := #[]
  -- The non-vacuity companion every published theorem is replayed with: named by each shard's
  -- record (COMPANION, with its statement) and held by the accounted closure, or the replay is not
  -- accounted for.
  let compExp := (thm.toName.getPrefix ++ `satisfiable).toString
  let compStmtExp := (thm.toName.getPrefix ++ `Satisfiable).toString
  let mut planText : Option String := none
  -- The plan's own lines every shard prints: the statement's digest and the companion.
  let mut planLines : Option (List String) := none
  for k in [0:n] do
    let base := shardBase pre k n
    let read (ext : String) : ExceptT String IO String := do
      try IO.FS.readFile (base ++ ext)
      catch e => throw s!"shard {k} of {n} of the closure replay left no record: {e}"
    let status ← read ".status"
    let out ← read ".out"
    let text ← read ".plan"
    let proofs := lines (← read ".proofs")
    if trimWs status != "0" then
      let tail := "\n".intercalate ((lines out).reverse.take 20).reverse
      throw s!"shard {k} of {n} of the closure replay exits {trimWs status}: the kernel rejects the closure\n{tail}"
    if (lines out).any (·.startsWith "TEST ") then
      throw s!"shard {k} of {n} ran with a test-only defect (--tamper or --omit)"
    let [_] := (lines out).filterMap (Cgroup.parseAdmitted · k n)
      | throw s!"shard {k} of {n} does not report its memory admission (one ADMITTED line, as Certify.Audit.Cgroup writes it)"
    let done := (lines out).filterMap parseReplayed
    let [(c, p, t, dk, dn)] := done
      | throw s!"shard {k} of {n} does not report replaying the closure of {thm}"
    unless t == thm && dk == k && dn == n do
      throw s!"shard {k} of {n} does not report replaying the closure of {thm}"
    let comps := (lines out).filterMap fun l =>
      if l.startsWith "COMPANION " then some (l.drop 10).toString else none
    -- Its statement too: the companion proves exactly NS.Satisfiable, which the replay checked.
    unless comps == [s!"{compExp} : {compStmtExp}"] do
      throw s!"shard {k} of {n} does not report replaying the non-vacuity companion {compExp} : {compStmtExp} with {thm} (one COMPANION line): a published theorem is replayed with it"
    match planText with
    | none => planText := some text
    | some t0 => if text != t0 then throw s!"shard {k} of {n} replayed a different closure than shard 0"
    let mine := (lines out).filter fun l => l.startsWith "STATEMENT_SHA256 " || l.startsWith "COMPANION "
    match planLines with
    | none => planLines := some mine
    | some l0 => if mine != l0 then throw s!"shard {k} of {n} planned a different statement or companion than shard 0"
    let sorted := (proofs.toArray.qsort (· < ·)).toList.eraseDups
    if p != proofs.length || proofs != sorted then
      throw s!"shard {k} of {n}'s proof list is malformed"
    shards := shards.push { shard := k, proofs, replayed := c, outSha := sha256Hex out }
  let plan := planText.getD ""
  let rows := (lines plan).map words
  let kinds := ["axiom", "def", "theorem", "opaque", "quot", "inductive", "ctor", "rec"]
  if rows.isEmpty || rows.any (fun r => r.length != 3 || !kinds.contains r[2]!) then
    throw "the closure plan is empty or malformed"
  let names := rows.map (·[0]!)
  unless names == ((names.toArray.qsort (· < ·)).toList.eraseDups) do
    throw "the closure plan is not sorted or names a constant twice"
  let kind : Std.HashMap String String := rows.foldl (fun m r => m.insert r[0]! r[2]!) {}
  unless kind[thm]? == some "theorem" do
    throw s!"the closure plan does not hold the theorem {thm}"
  unless kind[compExp]? == some "theorem" do
    throw s!"the closure plan does not hold the non-vacuity companion {compExp}"
  unless kind[compStmtExp]? == some "def" do
    throw s!"the closure plan does not hold the companion's statement {compStmtExp} as a definition"
  if shards.any (·.replayed != rows.length) then
    throw "a shard replayed a different number of constants than the plan holds"
  let axioms := (names.filter (kind[·]? == some "axiom")).toArray.qsort (· < ·) |>.toList
  if axioms.any (!allowedAxiomNames.contains ·) then
    throw s!"the closure holds axioms beyond {", ".intercalate allowedAxiomNames}: {axioms}"
  let theorems := names.filter (kind[·]? == some "theorem")
  let mut seen : Std.HashMap String Nat := {}
  for s in shards do
    for p in s.proofs do
      if let some k := seen[p]? then
        throw s!"the proof of {p} was checked by shards {k} and {s.shard}: the shards overlap"
      seen := seen.insert p s.shard
  let thmSet : Std.HashSet String := theorems.foldl (·.insert ·) {}
  let missing := theorems.filter (!seen.contains ·)
  let extra := (seen.toList.map (·.1)).filter (!thmSet.contains ·) |>.toArray.qsort (· < ·) |>.toList
  unless missing.isEmpty && extra.isEmpty do
    throw s!"the shards' proofs are not the closure's theorems: {missing.length} unchecked ({", ".intercalate (missing.take 10)}), {extra.length} outside the closure ({", ".intercalate (extra.take 10)})"
  let mut counts : Std.HashMap String Nat := {}
  for c in names do
    counts := counts.insert kind[c]! (counts.getD kind[c]! 0 + 1)
  let countList := counts.toArray.qsort (fun a b => a.1 < b.1)
  let tool ← realPathStr (← IO.appPath)
  let closureSha := sha256Hex plan
  let pl := planLines.getD []
  let [stmtSha] := pl.filterMap (fun l => if l.startsWith "STATEMENT_SHA256 " then some (l.drop 17).toString else none)
    | throw "the shards do not report the statement's digest (one STATEMENT_SHA256 line)"
  -- The companion, which every shard named and the closure holds (above).
  let companion? : Option String := some compExp
  let rec_ : JVal := .obj #[
    ("closure", .ofNat rows.length),
    ("replayed_count", .ofNat rows.length),
    ("trusted_count", .ofNat 0),
    ("trusted", .obj #[]),
    ("unaccounted", .arr #[]),
    ("unit", .str "constants"),
    ("theorem", .str thm),
    ("statement", .str stmt),
    ("closure_sha256", .str closureSha),
    ("kinds", .obj (countList.map fun (k, v) => (k, .ofNat v))),
    ("theorem_proofs", .ofNat theorems.length),
    ("axioms", JVal.strs axioms),
    ("axioms_allowed", JVal.strs allowedAxiomNames),
    ("sorry_present", .bool (kind.contains "sorryAx")),
    ("constants", .arr (rows.toArray.map fun r => JVal.strs [r[0]!, r[2]!])),
    ("shards", .arr (shards.map fun s => .obj #[
      ("shard", .ofNat s.shard),
      ("of", .ofNat n),
      ("proofs_checked", .ofNat s.proofs.length),
      ("proofs_sha256", .str (sha256Hex (String.join (s.proofs.map (· ++ "\n"))))),
      ("out_sha256", .str s.outSha),
      ("exit", .ofNat 0)])),
    ("checker", .obj #[
      ("path", .str checker),
      ("sha256", .str (← sha256File checker)),
      ("tool", .str tool),
      ("tool_sha256", .str (← sha256File tool)),
      ("run", .str "certify replay"),
      ("exit", .ofNat 0)]),
    ("toolchain", .str tcReal),
    ("companion", match companion? with | some c => .str c | none => .null),
    ("statement_sha256", .str stmtSha)]
  let receipt : Certify.Schema.ReplayReceipt := {
    closure := rows.length, replayedCount := rows.length, theoremName := thm, statement := stmt
    closureSha256 := closureSha, kinds := countList.toList, theoremProofs := theorems.length
    axioms := axioms.toArray, axiomsAllowed := allowedAxiomNames.toArray
    sorryPresent := kind.contains "sorryAx", constants := rows.toArray.map fun r => (r[0]!, r[2]!)
    shards := shards.map fun s => {
      shard := s.shard, of := n, proofsChecked := s.proofs.length
      proofsSha256 := sha256Hex (String.join (s.proofs.map (· ++ "\n"))), outSha256 := s.outSha
      exit := 0 }
    checker := {
      path := checker, sha256 := ← sha256File checker, tool, toolSha256 := ← sha256File tool
      run := "certify replay", exit := 0 }
    toolchain := tcReal, companion := companion?, statementSha256 := stmtSha }
  let axText := if axioms.isEmpty then "none" else ", ".intercalate axioms
  let summary := s!"kernel replay: all {rows.length} constants of the closure of {thm} replayed in this run ({theorems.length} theorem proofs over {n} shard(s), disjoint and complete); closure sha256 {closureSha}; axioms {axText}; 0 unaccounted"
  return (rec_, receipt, summary)

/-- Accounts for the records and writes the receipt; prints the command's JSON line. -/
def accountAndWrite (cmd pre : String) (n : Nat) (receipt thm stmt toolchain : String)
    (doc? : Option String) (extra : Array (String × JVal) := #[]) : IO UInt32 := do
  match ← (account pre n thm stmt toolchain).run with
  | .error msg => refuse cmd msg extra
  | .ok (rec_, receipt_, summary) =>
    -- The receipt as the record has always held it, and as the interchange's replay_receipt.
    IO.FS.writeFile receipt (rec_.pretty ++ "\n")
    if let some doc := doc? then writeDocument doc "replay_receipt" (toJson receipt_)
    let get (k : String) : JVal := match rec_ with
      | .obj kvs => (kvs.find? (·.1 == k)).map (·.2) |>.getD .null
      | _ => .null
    emit 0 (#[("ok", .bool true), ("command", .str cmd), ("receipt", .str receipt),
      ("theorem", .str thm), ("closure", get "closure"), ("closure_sha256", get "closure_sha256"),
      ("theorem_proofs", get "theorem_proofs"), ("shards", .ofNat n), ("axioms", get "axioms"),
      ("message", .str summary)] ++ extra)

/-! ## The commands -/

def replayUsage : String :=
  "REQUEST --memory MB [--shards N] | MODULE THEOREM STATEMENT PREFIX --receipt FILE --toolchain DIR --memory MB [--shards N] [--document FILE]"

def shardUsage : String :=
  "MODULE THEOREM STATEMENT PREFIX --shard K --of N --cgroup CGROUP --memory MB [--tamper NAME DONOR] [--omit NAME]"

/-- The options of `replay` and `replay-shard` and the number of values each takes. -/
def replaySpec : List (String × Nat) :=
  [("--receipt", 1), ("--document", 1), ("--toolchain", 1), ("--shards", 1), ("--memory", 1),
   ("--tamper", 2), ("--omit", 1)]

def shardSpec : List (String × Nat) :=
  [("--shard", 1), ("--of", 1), ("--cgroup", 1), ("--memory", 1), ("--tamper", 2), ("--omit", 1)]

/-- A positive decimal number, or none. -/
def positive? (s : String) : Option Nat := (digits? s).filter (· > 0)

/-- The test-only defects of an option list, as the worker's arguments. -/
def defectArgs (o : Std.HashMap String (List String)) : List String :=
  (match o["--tamper"]? with | some [a, b] => ["--tamper", a, b] | _ => []) ++
  (match o["--omit"]? with | some [a] => ["--omit", a] | _ => [])

/-- `replay-shard`: one shard's worker. It enters its cgroup and checks its caps before it imports
anything, then plans the closure and replays its shard, and writes the shard's .plan, .proofs and
.out (the coordinator writes .status from its exit code). -/
def runWorker (rt : Runtime) (args : List String) : IO UInt32 := do
  let cmd := "replay-shard"
  let (o, modS, thmS, stmtS, pre) ← match parseArgs shardSpec args with
    | .ok (o, #[modS, thmS, stmtS, pre]) => pure (o, modS, thmS, stmtS, pre)
    | .ok _ => return ← usage cmd shardUsage
    | .error e => return ← usage cmd s!"{e}; usage: {shardUsage}"
  let (some k, some n, some cg, some mb) :=
      ((optVal o "--shard").bind digits?, (optVal o "--of").bind positive?, optVal o "--cgroup",
        (optVal o "--memory").bind positive?)
    | usage cmd shardUsage
  unless k < n do return ← usage cmd s!"--shard {k} is not below --of {n}"
  let r ← Cgroup.roots rt
  if r.fixture then
    return ← refuse cmd "a replay worker never runs on a fixture cgroup root (CERTIFY_TEST_CGROUP_ROOT, CERTIFY_TEST_PROC_ROOT)"
  let base := shardBase pre k n
  let write (out plan proofs : String) : IO Unit := do
    IO.FS.writeFile (base ++ ".plan") plan
    IO.FS.writeFile (base ++ ".proofs") proofs
    IO.FS.writeFile (base ++ ".out") out
  let admitted ← match ← (Cgroup.enter r cg mb k n).run with
    | .ok l => pure l
    | .error e =>
      write s!"replay: shard {k} of {n} is not admitted: {e}\n" "" ""
      return ← refuse cmd s!"shard {k} of {n} is not admitted: {e}"
  let tamper := (o["--tamper"]?).bind fun | [a, b] => some (a.toName, b.toName) | _ => none
  let omitted := (o["--omit"]?).bind fun | [a] => some a.toName | _ => none
  let env ← match ← (importEnv #[modS.toName]).toBaseIO with
    | .ok env => pure env
    | .error e =>
      write s!"{admitted}\nreplay: cannot import {modS}: {e}\n" "" ""
      return 1
  match plan env thmS.toName stmtS.toName tamper omitted with
  | .error msg =>
    write s!"{admitted}\nreplay: {msg}\n" "" ""
    return 1
  | .ok p =>
    let (st, out, proofs) ← runShard p k n
    write s!"{admitted}\n{out}" p.text (String.join (proofs.toList.map (s!"{·}\n")))
    return st

/-- The stdio of a shard's worker process. -/
abbrev workerStdio : IO.Process.StdioConfig := { stdin := .null, stdout := .null, stderr := .inherit }

/-- A shard's worker process. -/
abbrev Worker := IO.Process.Child workerStdio

/-- Kills (SIGKILL) and then reaps every worker of WORKERS not yet reaped, marking each reaped;
returns how many it killed. -/
def stopWorkers (workers : IO.Ref (Array (Option Worker))) : IO Nat := do
  let ws ← workers.get
  let mut killed := 0
  for w? in ws do
    if let some w := w? then
      try
        w.kill
        killed := killed + 1
      catch _ => pure ()
  for w? in ws do
    if let some w := w? then
      try discard w.wait catch _ => pure ()
  workers.set (ws.map fun _ => none)
  return killed

/-- `replay`: admits the run (`Certify.Audit.Cgroup`), runs every shard as a worker process in
its own capped cgroup, records each worker's exit status, and accounts for the records. Once it
delegates, every exit (a refusal, an exception from a spawn, a wait or a record) first kills and
reaps the workers it started and removes the shard cgroups it made. -/
def runReplay (rt : Runtime) (selfPrefix : List String) (args : List String) : IO UInt32 := do
  let cmd := "replay"
  let (o, pos) ← match parseArgs replaySpec args with
    | .ok r => pure r
    | .error e => return ← usage cmd s!"{e}; usage: {replayUsage}"
  -- `replay REQUEST`: NAME.Final's final, the records under REQUEST's directory (replay/), the
  -- receipt beside them and the replay_receipt document as replay_receipt.json there; the toolchain
  -- is this Lean's sysroot unless given.
  let (pos, docDefault?) ← match pos with
    | #[req] =>
      let (r, dir) ← readRequest req
      IO.FS.createDirAll (dir / "replay")
      let ns := s!"Certified.{r.name}.Final"
      pure (#[s!"{r.name}.Final", ns ++ ".final", ns ++ ".Statement", (dir / "replay" / "closure").toString],
        some ((dir / "replay_receipt.json").toString, (dir / "replay" / "receipt.json").toString))
    | _ => pure (pos, none)
  let #[modS, thmS, stmtS, pre] := pos | usage cmd replayUsage
  let some receipt := optVal o "--receipt" <|> docDefault?.map (·.2)
    | usage cmd "--receipt FILE is required"
  let some toolchain ← (match optVal o "--toolchain" with
      | some t => pure (some t)
      | none => if docDefault?.isSome then return some (← findSysroot).toString else pure none)
    | usage cmd "--toolchain DIR is required"
  let n ← match optVal o "--shards" with
    | some s => match positive? s with
      | some n => pure n
      | none => return ← usage cmd s!"--shards {s} is not a positive number"
    | none => pure 1
  let some mbS := optVal o "--memory" | usage cmd "--memory MB (each shard's memory cap) is required"
  let some mb := positive? mbS | usage cmd s!"--memory {mbS} is not a positive number"
  -- No record of an earlier run may be accounted for as this one's.
  for k in [0:n] do
    for ext in [".plan", ".proofs", ".out", ".status"] do
      let f : System.FilePath := shardBase pre k n ++ ext
      if ← f.pathExists then IO.FS.removeFile f
  -- The memory admission: refused unless the caps read back, before any module is imported.
  let roots ← Cgroup.roots rt
  let (cg, limit) ← match ← (Cgroup.admit roots n mb).run with
    | .ok a => pure a
    | .error e => return ← refuse cmd s!"memory admission: {e}" #[("theorem", .str thmS)]
  if roots.fixture then
    return ← refuse cmd s!"memory admission: {cg} admits {n} shard(s) of {mb} MB (memory.max {limit}, memory.swap.max 0), but its cgroup root is a fixture (CERTIFY_TEST_CGROUP_ROOT, CERTIFY_TEST_PROC_ROOT): a fixture run is never replayed"
      #[("theorem", .str thmS)]
  let tag := s!"certify-replay-{← IO.Process.getPID}"
  -- What the coordinator made and started, so that every exit path can undo it: the shard cgroups
  -- (each added as soon as it exists) and the workers not yet reaped.
  let made ← IO.mkRef (#[] : Array String)
  let workers ← IO.mkRef (#[] : Array (Option Worker))
  let released ← IO.mkRef (none : Option (Nat × Array String))
  let cleanup : IO (Nat × Array String) := do
    if let some r ← released.get then return r
    let killed ← stopWorkers workers
    let unreleased ← Cgroup.release roots (← made.get)
    released.set (some (killed, unreleased))
    return (killed, unreleased)
  let faultAt (f : Nat → Fault) (k : Nat) : Bool := rt.injects (f k)
  -- Delegation, the workers and their records; an error is the refusal's message.
  let shards : IO (Except String (Array JVal × Array JVal)) := do
    let failAt := (List.range n).find? (faultAt Fault.delegate)
    let d ← match ← (Cgroup.delegate roots cg n mb tag made failAt).run with
      | .ok d => pure d
      | .error e => return .error s!"memory admission: {cg} admits {n} shard(s) of {mb} MB but cannot be delegated: {e}"
    -- Every shard is a worker process of its own, in its own cgroup.
    let self := (← IO.appPath).toString
    for k in [0:n], s in d.shards do
      if faultAt Fault.spawn k then throw (IO.userError s!"cannot start the worker of shard {k} of {n}: test fault")
      let child ← IO.Process.spawn {
        cmd := if faultAt Fault.exec k then self ++ ".no-such-worker" else self
        stdin := .null, stdout := .null, stderr := .inherit
        args := (selfPrefix ++ ["replay-shard", modS, thmS, stmtS, pre, "--shard", toString k, "--of", toString n,
          "--cgroup", s, "--memory", toString mb] ++ defectArgs o).toArray }
      workers.modify (·.push (some child))
    let mut statuses := #[]
    let mut usages := #[]
    for k in [0:n], s in d.shards do
      let some child := (← workers.get)[k]?.join
        | throw (IO.userError s!"the worker of shard {k} of {n} was never started")
      let st ← child.wait
      workers.modify (·.set! k none)
      if faultAt Fault.record k then throw (IO.userError s!"cannot read the record of shard {k} of {n}: test fault")
      let base := shardBase pre k n
      let (peak, oom) ← Cgroup.usage roots s
      -- A worker that died before writing its record leaves the reason here.
      for ext in [".plan", ".proofs"] do
        unless ← System.FilePath.pathExists (base ++ ext) do IO.FS.writeFile (base ++ ext) ""
      unless ← System.FilePath.pathExists (base ++ ".out") do
        IO.FS.writeFile (base ++ ".out")
          s!"replay: the worker of shard {k} of {n} exited {st} without a record (oom_kill {oom.getD 0})\n"
      IO.FS.writeFile (base ++ ".status") s!"{st}\n"
      statuses := statuses.push (JVal.ofNat st.toNat)
      usages := usages.push (JVal.obj #[("shard", .ofNat k), ("cgroup", .str s),
        ("memory_peak", match peak with | some p => .ofNat p | none => .null),
        ("oom_kill", match oom with | some p => .ofNat p | none => .null)])
    return .ok (statuses, usages)
  let outcome ← tryFinally
    (tryCatch shards fun e => pure (.error s!"the replay stopped before every shard's record was written: {e}"))
    (discard cleanup)
  let (killed, unreleased) ← cleanup
  let admission (usages : Array JVal) : JVal := .obj #[("cgroup", .str cg), ("memory_max", .ofNat limit),
    ("memory_per_shard_mb", .ofNat mb), ("shards", .arr usages), ("unreleased", JVal.strs unreleased.toList),
    ("workers_killed", .ofNat killed)]
  match outcome with
  | .error e =>
    refuse cmd e #[("theorem", .str thmS), ("prefix", .str pre), ("admission", admission #[])]
  | .ok (statuses, usages) =>
    let doc? := optVal o "--document" <|> docDefault?.map (·.1)
    accountAndWrite cmd pre n receipt thmS stmtS toolchain doc?
      #[("statuses", .arr statuses), ("prefix", .str pre), ("admission", admission usages)]

def accountUsage : String :=
  "PREFIX N FILE --theorem THEOREM --statement STATEMENT --toolchain DIR [--document FILE]"

def runAccount (args : List String) : IO UInt32 := do
  let cmd := "replay-account"
  let (o, pos) ← match parseArgs [("--theorem", 1), ("--statement", 1), ("--toolchain", 1), ("--document", 1)] args with
    | .ok r => pure r
    | .error e => return ← usage cmd s!"{e}; usage: {accountUsage}"
  let #[pre, nS, receipt] := pos | usage cmd accountUsage
  let some n := positive? nS | usage cmd s!"the shard count {nS} is not a positive number"
  let (some thm, some stmt, some toolchain) := (optVal o "--theorem", optVal o "--statement", optVal o "--toolchain")
    | usage cmd accountUsage
  accountAndWrite cmd pre n receipt thm stmt toolchain (optVal o "--document")

end Certify.Audit.Replay
