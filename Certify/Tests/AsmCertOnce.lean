/-! An `asm_cert` body is decoded once, at its version, into its typed value
(`Certify.Schema.openAsmCert`, `Certify.Schema.readAsmCertChecked`), and every reader selects and
states a certificate from that value. This scan reads every Lean file of the library outside its
tests and the typed reader itself (`Certify/Schema/AsmCert.lean`) and fails on a projection decode
of an `asm_cert`: a structure that decodes its route alone (`RouteOf`, `AsmRouteOf`,
`AsmCertRoute`), a JSON-level upgrade, a wrapper around a body read as JSON, or a JSON reader of
documents (`readChecked`, `openEnvelope`, `PartM.documents`, `decodeDoc`, `fromJson?`) given the
kind `"asm_cert"`. It fails on a missing or empty file, on fewer files than the library has, and
when its matcher misses any of the projection decodes the library had before this check, so it never
passes having read nothing. -/

namespace Certify.Tests.AsmCertOnce

/-- Names of a structure or function that decodes part of an `asm_cert` body, or upgrades it as JSON. -/
def projections : List String := ["RouteOf", "AsmRouteOf", "AsmCertRoute", "AsmCertRead", "upgradeAsmCert24"]

/-- A character of a Lean identifier's component. -/
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- Whether `l` names `p` as a whole name component: not inside a longer identifier, such as
`RouteOf` in `cutRouteOf` (a qualified `Data.AsmCertRoute` still counts). -/
def namesWhole (l p : String) : Bool :=
  let parts := l.splitOn p
  (List.range (parts.length - 1)).any fun i =>
    let before := parts[i]!
    let after := parts[i + 1]!
    (before.isEmpty || !isIdChar before.back) && (after.isEmpty || !isIdChar after.front)

/-- Readers of a document's JSON: on a line with the kind `"asm_cert"`, a read of its body without
its version's typed decoder. -/
def jsonReaders : List String :=
  ["readChecked", "openEnvelope", "documents", "document?", "decodeDoc", "fromJson?", "read?", "decodeBound"]

/-- The projection decodes a line holds. -/
def hitsOf (l : String) : List String :=
  let named := projections.filter (namesWhole l)
  let kind := (l.splitOn "\"asm_cert\"").length > 1
  named ++ (if kind then (jsonReaders.filter (fun p => (l.splitOn p).length > 1)).map (fun p => s!"{p} \"asm_cert\"") else [])

/-- The projection decodes the library had before every read went through the typed reader, each
line as it was written: the matcher must find each of them. -/
def known : List String := [
  "    let r : Except String RouteOf := fromJson? body",
  "  let r : AsmRouteOf ← (fromJson? body).mapError (\"asm_cert: \" ++ ·)",
  "  let docs ← PartM.documents Certify.Data.Doc.AsmCertRoute \"asm_cert\"",
  "      let body ← (readChecked (c.dir / d.path) \"asm_cert\" d.sha256 : IO _)",
  "  match Certify.Schema.openEnvelope \"asm_cert\" j with",
  "  let docs ← (← PartM.documents Json \"asm_cert\").mapM fun body =>",
  "    let a : AsmCertDoc ← IO.ofExcept (decodeDoc \"asm_cert\" (← readChecked (dir / d.path) \"asm_cert\" d.sha256))",
  "    let certs ← documents AsmCertRead \"asm_cert\"",
  "  if e.kind == \"asm_cert\" && v.2 < 5 then return ← upgradeAsmCert24 v e.body"]

/-- Lines of the typed reads, and a line whose name only contains a projection's name (the cut
route's `cutRouteOf`), which the matcher must not count. -/
def typed : List String := [
  "  let docs := (← PartM.asmCerts).map (·.2)",
  "  let a ← readAsmCertChecked p (Sha256.hexDigest (← IO.FS.readBinFile p))",
  "  match Certify.Schema.openAsmCert j with",
  "  let main := ((← req.asmCerts dir).map (·.2)).filter (·.isMain)",
  "  IO.ofExcept ((Stages.Cut.cutRouteOf ps.toList).mapError (s!\"the stage manifest's stages: \" ++ ·))"]

/-- Every Lean file under `dir`, but the tests and the typed reader. -/
def libraryFiles (dir : System.FilePath := "Certify") : IO (Array System.FilePath) := do
  let ps ← dir.walkDir
  let ps := ps.filter fun p => p.extension == some "lean" &&
    !(p.toString.startsWith "Certify/Tests/") && p.toString != "Certify/Schema/AsmCert.lean"
  return ps.qsort (·.toString < ·.toString)

/-- info: the matcher finds 9 of 9 known projection decodes and 0 typed reads
scanned 100 or more library files, 0 projection decodes of an asm_cert -/
#guard_msgs in #eval show IO Unit from do
  if projections.isEmpty || jsonReaders.isEmpty || known.isEmpty || typed.isEmpty then
    throw (IO.userError "nothing to scan for")
  let found := known.filter fun l => !(hitsOf l).isEmpty
  let wrong := typed.filter fun l => !(hitsOf l).isEmpty
  IO.println s!"the matcher finds {found.length} of {known.length} known projection decodes and {wrong.length} typed reads"
  let files ← libraryFiles
  if files.size < 100 then throw (IO.userError s!"only {files.size} library files")
  -- The typed reader and the readers that use it are among the files read.
  for p in ["Certify/Schema/Document.lean", "Certify/Stages/AsmCert.lean", "Certify/Stages/CtxGasPart.lean",
      "Certify/Modules.lean", "Certify/Statement/Request.lean", "Certify/Shape/Common.lean"] do
    unless files.contains p do throw (IO.userError s!"{p} is not scanned")
  let mut hits : Array String := #[]
  for p in files do
    let s ← IO.FS.readFile p
    if s.isEmpty then throw (IO.userError s!"{p} is empty")
    let mut line := 0
    for l in s.splitOn "\n" do
      line := line + 1
      for h in hitsOf l do hits := hits.push s!"{p}:{line}: {h}"
  IO.println s!"scanned 100 or more library files, {hits.size} projection decodes of an asm_cert"
  for h in hits do IO.println h

/-! ## Each function reads the request's `asm_cert` documents once

A request's `asm_cert` documents are read, each from its bytes, by `asmCerts`
(`CertifyRequest.asmCerts`, `PartM.asmCerts`), and by every function that calls a reader: the readers
are closed under calls, by name. A function that calls readers twice reads the same documents twice
(as the statement's gas bounds once did, one `asmGasBound?` per route); the scan fails on one. Its
lines are read with comments and string and character literals blanked, so a reader a comment or a
message names is not a read, and a function is a declaration from a line that starts at column 0 to
the next (`where`, `termination_by` and `decreasing_by` continue it). The scan fails when its
matcher misses the reads of a function that read them twice, counts those of functions that read
them once, or finds no readers beyond the seed and the ones the library has. -/

/-- The text `s` with its comments and its string and character literals blanked (a string's quotes
kept), its lines kept. -/
def strip (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut out : Array Char := #[]
  let mut i := 0
  let mut depth := 0
  let mut inStr := false
  let mut inLine := false
  while i < n do
    let c := cs[i]!
    let d := if i + 1 < n then cs[i + 1]! else ' '
    if c == '\n' then
      out := out.push '\n'
      inLine := false
      i := i + 1
    else if inLine then
      i := i + 1
    else if depth > 0 then
      if c == '/' && d == '-' then
        depth := depth + 1
        i := i + 2
      else if c == '-' && d == '/' then
        depth := depth - 1
        i := i + 2
      else
        i := i + 1
    else if inStr then
      if c == '\\' then
        if d == '\n' then out := out.push '\n'
        i := i + 2
      else
        if c == '"' then
          out := out.push '"'
          inStr := false
        i := i + 1
    else if c == '/' && d == '-' then
      depth := 1
      i := i + 2
    else if c == '-' && d == '-' then
      inLine := true
      i := i + 2
    else if c == '"' then
      out := out.push '"'
      inStr := true
      i := i + 1
    else if c == '\'' && !(out.back?.map isIdChar).getD false && d != '\n' &&
        (d == '\\' || (i + 2 < n && cs[i + 2]! == '\'')) then
      -- A character literal: `'x'` or an escape `'\\n'`, up to its closing quote.
      let mut j := i + 2
      while j < n && cs[j]! != '\'' && cs[j]! != '\n' do j := j + 1
      out := out.push ' '
      i := j + 1
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

/-- How many times `l` names `p` as a whole name component (`namesWhole`). -/
def countWhole (l p : String) : Nat :=
  let parts := l.splitOn p
  ((List.range (parts.length - 1)).filter fun i =>
    let before := parts[i]!
    let after := parts[i + 1]!
    (before.isEmpty || !isIdChar before.back) && (after.isEmpty || !isIdChar after.front)).length

/-- A declaration of a file: its name's last component (when a keyword declares one), its first line
and its lines, stripped. -/
structure Decl where
  name : String
  named : Bool
  line : Nat
  lines : List String

/-- The keywords a declaration's name follows. -/
def declKeywords : List String := ["def", "theorem", "abbrev", "instance", "opaque", "lemma"]

/-- The word after the first declaration keyword of `ws`. -/
def nameAfter : List String → Option String
  | k :: n :: rest => if declKeywords.contains k then some n else nameAfter (n :: rest)
  | _ => none

/-- The last component of the name the declaration line `l` declares, if a keyword declares one. -/
def declName? (l : String) : Option String :=
  (nameAfter ((l.splitOn " ").filter (!·.isEmpty))).map fun n => (n.splitOn ".").getLast!

/-- The declarations of the text `s`, each from a line starting at column 0 to the next one. -/
def decls (s : String) : List Decl := Id.run do
  let mut out : Array Decl := #[]
  let mut cur : Option Decl := none
  let mut k := 0
  for l in (strip s).splitOn "\n" do
    k := k + 1
    let starts := !l.isEmpty && !l.front.isWhitespace &&
      !(["where", "termination_by", "decreasing_by", "|", ")", "]", "}"].any (fun p => l.startsWith p))
    if starts then
      if let some d := cur then out := out.push d
      cur := some { name := (declName? l).getD "", named := (declName? l).isSome, line := k, lines := [l] }
    else if let some d := cur then
      cur := some { d with lines := d.lines ++ [l] }
  if let some d := cur then out := out.push d
  return out.toList

/-- How many reads of `readers` the declaration `d` makes: each reader its lines name, but its own
name where it declares it. -/
def readsOf (readers : List String) (d : Decl) : Nat :=
  let body := match d.lines with
    | h :: t => (h.replace d.name "") :: t
    | [] => []
  body.foldl (fun n l => n + (readers.map (countWhole l)).foldl (· + ·) 0) 0

/-- The reader the scan starts from: the read of a request's `asm_cert` documents from their bytes. -/
def seed : List String := ["asmCerts"]

/-- Whether a call of the name `n` is a call of a library declaration: a compound name (`readAsmCert`,
`asmGasBound?`), not one as short and plain as Lean's own (`read`, `run`, `commands`), whose last
component would match calls of other functions of that name. -/
def distinctive (n : String) : Bool := n.length ≥ 8 && n.any Char.isUpper

/-- The readers of `ds`: `seed`, and every distinctive name whose every declaration in `ds` reads
one, to a fixed point (a name is matched by its last component, so a name declared twice is a reader
only when both declarations read). -/
def readersOf (ds : List Decl) : List String := Id.run do
  let mut rs := seed
  let mut more := true
  while more do
    more := false
    for d in ds do
      if d.named && distinctive d.name && !rs.contains d.name &&
          (ds.filter (·.name == d.name)).all (readsOf rs · > 0) then
        rs := rs ++ [d.name]
        more := true
  return rs

/-- The declarations of `ds` that read the documents more than once, with how many times. -/
def twice (ds : List Decl) : List (Decl × Nat) :=
  let rs := readersOf ds
  (ds.map fun d => (d, readsOf rs d)).filter (·.2 > 1)

/-- The statement's gas bounds as they read the documents twice, one `asmGasBound?` per route (the
lines the library had), and as they read them once: the matcher must find the first and not the
second, nor a reader a comment or a message names. -/
def twiceText : String := "def asmGasBound? (routes : List String) : PartM (Option Nat) := do
  -- Each document is read once, typed at its version (`PartM.asmCerts`).
  let docs := (← PartM.asmCerts).map (·.2)
  match docs.filter (routes.contains ·.route) with
  | _ => return none

def configOfRequest : PartM Config := do
  let some gas ← asmGasBound? [\"loop\", \"known\"] | refuse \"the request names no asm_cert\"
  let anyGas ← if anyCaller then do
      match ← asmGasBound? [\"contexts\"] with
      | some g => pure (some g)
      | none => pure route.gas?
    else pure none
"

def onceText : String := "def asmGasBound? (docs : Array AsmCertJ) (routes : List String) : PartM (Option Nat) := do
  match docs.filter (routes.contains ·.route) with
  | _ => return none

def configOfRequest : PartM Config := do
  -- Not a second read: (`PartM.asmCerts`), asmGasBound? names a function.
  let certs := (← PartM.asmCerts).map (·.2)
  let some gas ← asmGasBound? certs [\"loop\", \"known\"] | refuse \"no PartM.asmCerts asmGasBound?\"
  let c := '\"'
  let anyGas ← if anyCaller then do
      match ← asmGasBound? certs [\"contexts\"] with
      | some g => pure (some g)
      | none => pure route.gas?
    else pure none
"

/-- info: the matcher finds 1 function reading twice of the known one, 0 of the one reading once
the library's readers include asmCertOfRequest, readAsmCert and PartM.asmCerts's callers
scanned 100 or more library files, 0 functions reading the request's asm_cert documents twice -/
#guard_msgs in #eval show IO Unit from do
  let bad := (twice (decls twiceText)).map (·.1.name)
  let good := (twice (decls onceText)).map (·.1.name)
  unless bad == ["configOfRequest"] do throw (IO.userError s!"the matcher finds {bad} in the known second read")
  IO.println s!"the matcher finds {bad.length} function reading twice of the known one, {good.length} of the one reading once"
  let files ← libraryFiles
  if files.size < 100 then throw (IO.userError s!"only {files.size} library files")
  let mut all : Array (System.FilePath × Decl) := #[]
  for p in files do
    let s ← IO.FS.readFile p
    if s.isEmpty then throw (IO.userError s!"{p} is empty")
    for d in decls s do all := all.push (p, d)
  -- The readers are closed over every library file at once: a reader one file declares counts in
  -- another.
  let rs := readersOf (all.toList.map (·.2))
  for r in ["asmCerts", "asmCertOfRequest", "readAsmCert"] do
    unless rs.contains r do throw (IO.userError s!"the readers miss {r}: {rs}")
  if rs.length < 6 then throw (IO.userError s!"only the readers {rs}")
  IO.println "the library's readers include asmCertOfRequest, readAsmCert and PartM.asmCerts's callers"
  let hits := all.filterMap fun (p, d) =>
    let n := readsOf rs d
    if n > 1 then some s!"{p}:{d.line}: {d.name} reads the request's asm_cert documents {n} times" else none
  IO.println s!"scanned 100 or more library files, {hits.size} functions reading the request's asm_cert documents twice"
  for h in hits do IO.println h

end Certify.Tests.AsmCertOnce
