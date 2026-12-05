import Std.Data.HashMap

/-! # Line matching for the negative tests

The negative tests of a lowered MIR pass edit only what the pass wrote: the lines of its output
that a line matching of its input and output does not pair with an input line. This is
`difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes()` over sequences of line
numbers (equal numbers are equal lines), ported so that the cases pick the same lines as the
earlier driver did: the longest matching block first (earliest in `a`, then in `b`), recursively
left and right of it, adjacent blocks merged. -/

namespace Certify.Negative.Diff

/-- What an opcode does to `a[i1:i2]` to make `b[j1:j2]`. -/
inductive Tag where
  | equal | replace | delete | insert
  deriving BEq, Repr, Inhabited

structure Opcode where
  tag : Tag
  i1 : Nat
  i2 : Nat
  j1 : Nat
  j2 : Nat
  deriving Repr, Inhabited

/-- The longest block of `a[alo:ahi]` equal to a block of `b[blo:bhi]`, earliest in `a`, then in
`b`: `(i, j, size)`. -/
def longest (a b : Array Nat) (index : Std.HashMap Nat (Array Nat))
    (alo ahi blo bhi : Nat) : Nat × Nat × Nat := Id.run do
  let mut besti := alo
  let mut bestj := blo
  let mut bestsize := 0
  let mut j2len : Std.HashMap Nat Nat := {}
  for i in [alo:ahi] do
    let mut next : Std.HashMap Nat Nat := {}
    for j in index.getD a[i]! #[] do
      if j < blo then continue
      if j ≥ bhi then break
      let k := (if j = 0 then 0 else j2len.getD (j - 1) 0) + 1
      next := next.insert j k
      if k > bestsize then
        besti := i + 1 - k
        bestj := j + 1 - k
        bestsize := k
    j2len := next
  while besti > alo && bestj > blo && a[besti - 1]! == b[bestj - 1]! do
    besti := besti - 1
    bestj := bestj - 1
    bestsize := bestsize + 1
  while besti + bestsize < ahi && bestj + bestsize < bhi &&
      a[besti + bestsize]! == b[bestj + bestsize]! do
    bestsize := bestsize + 1
  return (besti, bestj, bestsize)

private def lexLt (x y : Nat × Nat × Nat) : Bool :=
  x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 < y.2.2)))

/-- The opcodes that turn `a` into `b`. -/
def opcodes (a b : Array Nat) : Array Opcode := Id.run do
  let mut index : Std.HashMap Nat (Array Nat) := {}
  for j in [0:b.size] do
    index := index.insert b[j]! ((index.getD b[j]! #[]).push j)
  let mut queue : Array (Nat × Nat × Nat × Nat) := #[(0, a.size, 0, b.size)]
  let mut found : Array (Nat × Nat × Nat) := #[]
  while !queue.isEmpty do
    let (alo, ahi, blo, bhi) := queue.back!
    queue := queue.pop
    let (i, j, k) := longest a b index alo ahi blo bhi
    if k > 0 then
      found := found.push (i, j, k)
      if alo < i && blo < j then queue := queue.push (alo, i, blo, j)
      if i + k < ahi && j + k < bhi then queue := queue.push (i + k, ahi, j + k, bhi)
  let sorted := found.qsort lexLt
  let mut i1 := 0
  let mut j1 := 0
  let mut k1 := 0
  let mut blocks : Array (Nat × Nat × Nat) := #[]
  for (i2, j2, k2) in sorted do
    if i1 + k1 == i2 && j1 + k1 == j2 then
      k1 := k1 + k2
    else
      if k1 > 0 then blocks := blocks.push (i1, j1, k1)
      i1 := i2
      j1 := j2
      k1 := k2
  if k1 > 0 then blocks := blocks.push (i1, j1, k1)
  blocks := blocks.push (a.size, b.size, 0)
  let mut i := 0
  let mut j := 0
  let mut out : Array Opcode := #[]
  for (ai, bj, size) in blocks do
    let tag? : Option Tag :=
      if i < ai && j < bj then some .replace
      else if i < ai then some .delete
      else if j < bj then some .insert
      else none
    if let some tag := tag? then out := out.push ⟨tag, i, ai, j, bj⟩
    i := ai + size
    j := bj + size
    if size > 0 then out := out.push ⟨.equal, ai, i, bj, j⟩
  return out

end Certify.Negative.Diff
