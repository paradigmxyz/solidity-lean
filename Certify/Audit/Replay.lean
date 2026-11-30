import Certify.Audit.Common

/-! # `certify replay`: the kernel replay of a theorem's constant closure

```
certify replay REQUEST [--shards N]
certify replay MODULE THEOREM STATEMENT PREFIX --receipt FILE --toolchain DIR [--shards N] [--document FILE]
certify replay-account PREFIX N FILE --theorem THEOREM --statement STATEMENT --toolchain DIR [--document FILE]
```

`replay` imports MODULE with every olean part (private ones included) and checks:
* THEOREM is a theorem whose type is exactly the constant STATEMENT;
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

With `--shards N` the closure's groups (an inductive block is one group) are dealt round-robin to
N shards in the plan's order, each a Lean task of this process on its own kernel environment: a
shard checks every constant but the proofs of other shards' theorems, which it takes as axioms of
the same type, whose types it checks. Each shard leaves its record, PREFIX.K-of-N.{plan,proofs,
out,status}: the closure, one "NAME GROUP KIND" line per constant sorted by name; the theorems whose
proofs it checked, sorted; its report (CLOSURE, AXIOMS, SHARD, then REPLAYED only on success); and
its exit status.

`replay-account` (which `replay` runs on its records) counts the replay only when every shard
exits 0 and reports replaying the closure of THEOREM as shard K of N without a test-only defect, all
shards planned the same closure (sorted, each constant once, THEOREM a theorem of it), it holds no
axiom beyond the three, and the shards' checked proofs are an exact disjoint union of its theorems;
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

def Plan.text (p : Plan) : String :=
  String.join <| (p.names.zip p.groups).toList.map fun (n, g) => s!"{n} {g} {kindOf p.closure[n]!}\n"

/-- One shard's kernel replay: its exit status and its report. -/
def runShard (p : Plan) (k n : Nat) : IO (UInt32 × String × Array Name) := do
  let mut out := p.header
  unless p.bad.isEmpty do
    out := out ++ s!"replay: the closure of {p.thm} holds axioms beyond propext, Classical.choice and Quot.sound: {p.bad}\n"
    return ((1 : UInt32), out, #[])
  let mine (g : Name) : Bool := (p.idx[g]?.getD 0) % n == k
  let mut check : Std.HashMap Name ConstantInfo := {}
  let mut proofs : Array Name := #[]
  for nm in p.names, g in p.groups do
    let ci := p.closure[nm]!
    match ci with
    | .thmInfo t =>
      if mine g then
        check := check.insert nm ci
        proofs := proofs.push nm
      else
        check := check.insert nm (.axiomInfo { toConstantVal := t.toConstantVal, isUnsafe := false })
    | _ => check := check.insert nm ci
  out := out ++ s!"SHARD {k} {n} {proofs.size} theorem proofs to check\n"
  let kenv := (← mkEmptyEnvironment).toKernelEnv
  let replayed ← try kenv.replay check catch e =>
    return ((1 : UInt32), out ++ s!"replay: the kernel rejects the closure of {p.thm}: {e}\n", proofs)
  for nm in p.names do
    unless (replayed.find? nm).isSome do
      return ((1 : UInt32), out ++ s!"replay: {nm} of the closure is not in the replayed environment\n", proofs)
  if mine p.rootGroup then
    let some (.thmInfo t) := replayed.find? p.thm
      | return ((1 : UInt32), out ++ s!"replay: {p.thm} is not a theorem of the replayed environment\n", proofs)
    unless t.type == .const p.stmt [] do
      return ((1 : UInt32), out ++ s!"replay: the replayed type of {p.thm} is not exactly {p.stmt}\n", proofs)
  out := out ++ s!"REPLAYED {p.names.size} constants, {proofs.size} theorem proofs, of the closure of {p.thm} (shard {k} of {n})\n"
  return ((0 : UInt32), out, proofs)

/-- The plan of a replay, or why there is none. -/
def plan (env : Environment) (thm stmt : Name) (tamper : Option (Name × Name)) (omitted : Option Name) :
    Except String Plan := do
  let some root := env.find? thm | throw s!"the environment has no constant {thm}"
  let .thmInfo rootThm := root | throw s!"{thm} is not a theorem"
  unless rootThm.type == .const stmt [] do
    throw s!"the type of {thm} is not exactly {stmt}: {rootThm.type}"
  let mut closure ← closureOf env thm
  let mut header := ""
  if let some (n, d) := tamper then
    let some (.thmInfo t) := closure[n]? | throw s!"--tamper: {n} is not a theorem of the closure"
    let some (.thmInfo dt) := env.find? d | throw s!"--tamper: {d} is not a theorem"
    closure := closure.insert n (.thmInfo { t with value := dt.value })
    header := header ++ s!"TEST tampered {n} with the proof of {d}\n"
  if let some n := omitted then
    unless closure.contains n do throw s!"--omit: {n} is not in the closure"
    closure := closure.erase n
    header := header ++ s!"TEST omitted {n}\n"
  -- Sorted by printed name, the order the accounting checks.
  let names := closure.toArray.map (·.1) |>.qsort fun a b => a.toString < b.toString
  let groups := names.map fun n => groupOf env closure[n]!
  let mut idx : Std.HashMap Name Nat := {}
  for g in groups do
    unless idx.contains g do idx := idx.insert g idx.size
  header := header ++ s!"CLOSURE {names.size} constants, {idx.size} groups\n"
  let axs := names.filter fun n => closure[n]! matches .axiomInfo _
  header := header ++ s!"AXIOMS {axs.toList}\n"
  let bad := axs.toList.filter fun a => !allowedAxioms.contains a
  return { thm, stmt, rootGroup := groupOf env root, closure, names, groups, idx, header, bad }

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
  let mut planText : Option String := none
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
    let done := (lines out).filterMap parseReplayed
    let [(c, p, t, dk, dn)] := done
      | throw s!"shard {k} of {n} does not report replaying the closure of {thm}"
    unless t == thm && dk == k && dn == n do
      throw s!"shard {k} of {n} does not report replaying the closure of {thm}"
    match planText with
    | none => planText := some text
    | some t0 => if text != t0 then throw s!"shard {k} of {n} replayed a different closure than shard 0"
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
    ("toolchain", .str tcReal)]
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
    toolchain := tcReal }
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

/-- Options `--key value` (and the test-only flags) out of an argument list. -/
partial def opts (args : List String) (acc : Std.HashMap String (List String) := {})
    (pos : Array String := #[]) : Except String (Std.HashMap String (List String) × Array String) :=
  match args with
  | "--tamper" :: a :: b :: rest => opts rest (acc.insert "--tamper" [a, b]) pos
  | k :: v :: rest =>
    if k.startsWith "--" then opts rest (acc.insert k [v]) pos else opts (v :: rest) acc (pos.push k)
  | [k] => if k.startsWith "--" then .error s!"{k} has no value" else .ok (acc, pos.push k)
  | [] => .ok (acc, pos)

def replayUsage : String :=
  "REQUEST [--shards N] | MODULE THEOREM STATEMENT PREFIX --receipt FILE --toolchain DIR [--shards N] [--document FILE]"

def runReplay (args : List String) : IO UInt32 := do
  let cmd := "replay"
  let .ok (o, pos) := opts args | usage cmd replayUsage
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
  let some receipt := (o["--receipt"]?.bind (·.head?)) <|> docDefault?.map (·.2)
    | usage cmd "--receipt FILE is required"
  let some toolchain ← (match o["--toolchain"]?.bind (·.head?) with
      | some t => pure (some t)
      | none => if docDefault?.isSome then return some (← findSysroot).toString else pure none)
    | usage cmd "--toolchain DIR is required"
  let n ← match o["--shards"]? with
    | some [s] => match digits? s with
      | some n => if n > 0 then pure n else return ← usage cmd s!"--shards {s} is not a positive number"
      | none => return ← usage cmd s!"--shards {s} is not a positive number"
    | _ => pure 1
  for k in o.keys do
    unless ["--receipt", "--document", "--toolchain", "--shards", "--tamper", "--omit"].contains k do
      return ← usage cmd s!"unknown option {k}"
  let tamper := (o["--tamper"]?).bind fun | [a, b] => some (a.toName, b.toName) | _ => none
  let omitted := (o["--omit"]?).bind fun | [a] => some a.toName | _ => none
  let thm := thmS.toName
  let stmt := stmtS.toName
  -- No record of an earlier run may be accounted for as this one's.
  for k in [0:n] do
    for ext in [".plan", ".proofs", ".out", ".status"] do
      let f : System.FilePath := shardBase pre k n ++ ext
      if ← f.pathExists then IO.FS.removeFile f
  let env ← importEnv #[modS.toName]
  let p ← match plan env thm stmt tamper omitted with
    | .ok p => pure p
    | .error msg => return ← refuse cmd msg #[("theorem", .str thmS)]
  let text := p.text
  -- Every shard is a dedicated task of its own, with its own kernel environment.
  let tasks ← (List.range n).mapM fun k =>
    IO.asTask (prio := .dedicated) (runShard p k n)
  let mut statuses := #[]
  for k in [0:n], t in tasks do
    let base := shardBase pre k n
    let (st, out, proofs) ← match ← IO.wait t with
      | .ok r => pure r
      | .error e => pure ((1 : UInt32), p.header ++ s!"replay: shard {k} of {n} failed: {e}\n", #[])
    IO.FS.writeFile (base ++ ".plan") text
    IO.FS.writeFile (base ++ ".proofs") (String.join (proofs.toList.map (s!"{·}\n")))
    IO.FS.writeFile (base ++ ".out") out
    IO.FS.writeFile (base ++ ".status") s!"{st}\n"
    statuses := statuses.push (JVal.ofNat st.toNat)
  let doc? := ((o["--document"]?).bind (·.head?)) <|> docDefault?.map (·.1)
  accountAndWrite cmd pre n receipt thmS stmtS toolchain doc?
    #[("statuses", .arr statuses), ("prefix", .str pre)]

def accountUsage : String :=
  "PREFIX N FILE --theorem THEOREM --statement STATEMENT --toolchain DIR [--document FILE]"

def runAccount (args : List String) : IO UInt32 := do
  let cmd := "replay-account"
  let .ok (o, pos) := opts args | usage cmd accountUsage
  let #[pre, nS, receipt] := pos | usage cmd accountUsage
  let some n := digits? nS | usage cmd s!"the shard count {nS} is not a positive number"
  let (some [thm], some [stmt], some [toolchain]) := (o["--theorem"]?, o["--statement"]?, o["--toolchain"]?)
    | usage cmd accountUsage
  unless o.keys.all (["--theorem", "--statement", "--toolchain", "--document"].contains ·) do
    return ← usage cmd accountUsage
  accountAndWrite cmd pre n receipt thm stmt toolchain ((o["--document"]?).bind (·.head?))

end Certify.Audit.Replay
