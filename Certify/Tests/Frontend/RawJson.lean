import Certify.Frontend

/-! The front end reads solc's JSON through derived records only (`Ast.lean`'s node records, the
guard's `NodeTypeOf` and `IdOf`, the schema's documents): no source file of it looks up a JSON
field by its name. The scan reads every file of `Certify/Frontend` and fails on a missing or
empty one, so it never passes having read nothing. -/

namespace Certify.Tests.Frontend.RawJson

/-- Lookups that read a JSON field by its name. -/
def namedReads : List String :=
  ["getObjVal?", "getObjValAs?", "getObjValD", "getArrVal?", ".get? \""]

/-- Every Lean file of `Certify/Frontend`. -/
def frontendFiles : IO (Array System.FilePath) := do
  let es ← System.FilePath.readDir "Certify/Frontend"
  let ps := (es.map (·.path)).filter (·.extension == some "lean")
  return ps.qsort (·.toString < ·.toString)

/-- info: scanned 11 files, 0 named reads -/
#guard_msgs in #eval show IO Unit from do
  let mut hits : Array String := #[]
  let mut scanned := 0
  for p in ← frontendFiles do
    let s ← IO.FS.readFile p
    if s.isEmpty then throw (IO.userError s!"{p} is empty")
    scanned := scanned + 1
    let mut line := 0
    for l in s.splitOn "\n" do
      line := line + 1
      for pat in namedReads do
        if (l.splitOn pat).length > 1 then hits := hits.push s!"{p}:{line}: {pat}"
  IO.println s!"scanned {scanned} files, {hits.size} named reads"
  for h in hits do IO.println h

end Certify.Tests.Frontend.RawJson
