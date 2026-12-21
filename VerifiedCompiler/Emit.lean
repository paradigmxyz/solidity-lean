import VerifiedCompiler.Compiler

/-!
Command-line evaluation of the reference emitter. This step is not trusted.
`scripts/verified-compiler.py` checks the returned bytes independently in
the kernel. Rejection is not evidence of a counterexample.
-/
open VerifiedCompiler Harvest

namespace VerifiedCompiler.Run

private def profile? : String → Option Profile
  | "word" => some .word
  | "scalar" => some .scalar
  | "arithmetic" => some .arithmetic
  | "packed" => some .packed
  | "product" => some .product
  | "indexed" => some .indexed
  | "keyed" => some .keyed
  | "nested" => some .nested
  | "vector" => some .vector
  | _ => none

private def digit (n : Nat) := Char.ofNat (if n < 10 then n + 48 else n + 87)

private def hex (s : Bytes) :=
  String.ofList (s.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

def emit (fragment source : String) : IO UInt32 := do
  let some p := profile? fragment | throw <| IO.userError "unknown profile"
  let raw ← IO.FS.readBinFile source
  let some m := compile p (raw.data.toList.map UInt8.toBitVec) 0 0 []
    | IO.eprintln "source is outside the selected profile or its representation limits"
      return 2
  IO.println (hex m.target.init)
  IO.println (hex m.target.code)
  IO.println m.reserve.gas
  IO.println m.reserve.steps
  return 0

end VerifiedCompiler.Run

def main : List String → IO UInt32
  | [fragment, source] => VerifiedCompiler.Run.emit fragment source
  | _ => throw <| IO.userError "usage: Emit.lean PROFILE SOURCE"
