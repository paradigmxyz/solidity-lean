import Verify.SourceText.Grammar

/-!
# Scalar declarations in the word reader

Derive the Solidity type, policy type and ABI type from one token.
Canonicalize the two integer aliases in the *signature* as Solidity
does. This says nothing about the correctness of an ABI decoder: the
separate translation proof must still cover dirty arguments and reverts.
-/

namespace SolidCore.Verify.SourceText.Words
open SolidCore.Solidity

structure Scalar where
  source : Ty
  policy : Spec.Ty
  abi : Refinement.Abi.Param
  spelling : List Nat

private def width (digits : List Nat) : Option Nat := do
  if digits.isEmpty then return 256
  guard (digits.length ≤ 3 && digits.head? != some 48 && digits.all isDigit)
  let n := digitsVal digits
  guard (0 < n && n ≤ 256 && n % 8 == 0)
  return n

/-- The only accepted spellings are bool, address, uint/int, or a
decimal multiple of eight up to 256 following uint/int. -/
def scalar (token : List Nat) : Option Scalar := do
  if token == kwUint256 || str token == "uint" then
    return ⟨uintTy, .uint 256, .uint 256, kwUint256⟩
  if str token == "bool" then return ⟨.bool, .bool, .bool, token⟩
  if str token == "address" then return ⟨.address false, .address, .uint 160, token⟩
  if let some ds := stripPrefix [117, 105, 110, 116] token then
    let n ← width ds
    return ⟨.uint n, .uint n, .uint n, token⟩
  let ds ← stripPrefix [105, 110, 116] token
  let n ← width ds
  return ⟨.int n, .int n, .int n, if ds.isEmpty then token ++ [50, 53, 54] else token⟩

structure Argument where
  name : List Nat
  ty : Scalar

def Argument.source (a : Argument) : Parameter :=
  { name := some (str a.name), ty := a.ty.source }

def inputs : Nat → List Tok → Option (List Argument × List Tok)
  | 0, _ => none
  | _ + 1, .sym [41] :: rest => some ([], rest)
  | n + 1, .ident t :: .ident x :: ts => do
    let a : Argument := ⟨x, ← scalar t⟩
    match ts with
    | .sym [41] :: tail => some ([a], tail)
    | .sym [44] :: rest@(.ident _ :: _) =>
      do let (more, tail) ← inputs n rest
         return (a :: more, tail)
    | _ => none
  | _, _ => none

def abiName (name : List Nat) (args : List Argument) : List Nat :=
  name ++ [40] ++ List.intercalate [44] (args.map (·.ty.spelling)) ++ [41]

def externEntry (name : List Nat) (args : List Argument) :
    List Nat × List Refinement.Abi.Param :=
  (abiName name args, args.map (·.ty.abi))

def externalFunction (e : List Nat × List Refinement.Abi.Param) :
    String × Refinement.Abi.Fn :=
  (str e.1, ⟨selector e.1, e.2⟩)

end SolidCore.Verify.SourceText.Words
