/-! Each document a part or test reads is decoded once, into the structure its consumer reads, and
every view of it is derived from that value. This scan reads the sources where a body was decoded
twice (the contract binder's own projections, a stage decoded and dropped before its names were
decoded, an `asm_cert` read as JSON and again as its route, a golden `asm_cert` read again for its
frames) and fails on any of those second decodings. It fails on a missing or empty file, or on an
empty list of files or patterns, so it never passes having read nothing. -/

namespace Certify.Tests.DecodeOnce

/-- The files the scan reads. -/
def files : List System.FilePath :=
  ["Certify/Schema/Document.lean", "Certify/Command.lean", "Certify/Data/CallerRoute.lean",
   "Certify/Loop/Part/Common.lean", "Certify/Loop/Part/Resources.lean", "Certify/Tests/Golden.lean"]

/-- The shapes of a second decoding of a body already decoded. -/
def secondDecodes : List String :=
  ["ContractOfDocument", "ExportedContracts", "bindDocument (c.dir / d.path) kind body",
   "Except String Certify.Data.Stage)", "AsmCertRouteJ", "documents Json \"asm_cert\"",
   "FramesField"]

/-- info: scanned 6 files for 7 shapes, 0 second decodes -/
#guard_msgs in #eval show IO Unit from do
  if files.isEmpty || secondDecodes.isEmpty then throw (IO.userError "nothing to scan")
  let mut hits : Array String := #[]
  for p in files do
    let s ← IO.FS.readFile p
    if s.isEmpty then throw (IO.userError s!"{p} is empty")
    let mut line := 0
    for l in s.splitOn "\n" do
      line := line + 1
      for pat in secondDecodes do
        if (l.splitOn pat).length > 1 then hits := hits.push s!"{p}:{line}: {pat}"
  IO.println s!"scanned {files.length} files for {secondDecodes.length} shapes, {hits.size} second decodes"
  for h in hits do IO.println h

end Certify.Tests.DecodeOnce
