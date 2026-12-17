import Certify.Loop.OblCli
import Certify.Loop.OblEntry

/-! `loop-obligations --files 0` asks for a plan in no proof modules, whose sequents would be proved
nowhere: the command line refuses it as a usage error before importing anything, and the
evaluated entry refuses it too; a positive count is read. -/

namespace Certify.Tests.Loop.OblFiles

open Certify.Loop

#guard match OblCli.parse ["--sel", "1", "--files", "0"] {} with
  | .error e => e == "--files takes a positive number of proof modules, not 0"
  | .ok _ => false

#guard match OblCli.parse ["--files", "3"] {} with
  | .ok o => o.files == 3
  | .error _ => false

#guard OblEntry.filesZero == "--files takes a positive number of proof modules, not 0"

-- `loop-obligations` with `--files 0` exits 2 with the usage error, importing nothing.
#eval show IO Unit from do
  let c ← OblCli.obligations ["--import", "Init", "--files", "0"]
  unless c == 2 do throw (IO.userError s!"--files 0: exit {c}")

end Certify.Tests.Loop.OblFiles
