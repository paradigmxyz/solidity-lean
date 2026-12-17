# The statement digest

A published statement's identity across the interchange is `statement_sha256`: the SHA-256 of the
UTF-8 bytes of the canonical printing of the statement's value (`Certify/Audit/Canon.lean`,
`canon false`), as lowercase hex. `replay_receipt.statement_sha256`, check-final's
`statement_sha256` probe, the statement part's record and `statement-dump` all carry it. A reader
outside Lean that recomputes it prints an expression exactly as follows.

## Expressions

| Expression | Printing |
| --- | --- |
| `bvar i` | `#i` |
| `fvar f` | `(fvar N)`, `N` the name of `f` |
| `mvar m` | `(mvar N)`, `N` the name of `m` |
| `sort l` | `(sort L)` |
| `const n ls` | `(const N [L₁ … Lₖ])`, the levels separated by one space, `[]` for none |
| `app f a` | `(app F A)` |
| `lam n t b bi` | `(lam N BI T B)` |
| `forallE n t b bi` | `(pi N BI T B)` |
| `letE n t v b nd` | `(let N ND T V B)`, `ND` `true` or `false` |
| `lit (natVal n)` | `(nat n)` |
| `lit (strVal s)` | `(str k:s)`, `k` the UTF-8 byte length of `s`, then its bytes verbatim |
| `mdata m e` | `(mdata k E)`, `k` the number of entries of `m` (their values are not printed) |
| `proj s i e` | `(proj N i E)`, `N` the structure's name |

Numbers are decimal without leading zeros. `BI` is `Lean.BinderInfo.default`,
`Lean.BinderInfo.implicit`, `Lean.BinderInfo.strictImplicit` or `Lean.BinderInfo.instImplicit`.
Pieces are separated by one space. Under `canon false` a binder's name has its macro scopes erased
(`Name.eraseMacroScopes`) before it is printed; `canon true` prints it as it is.

## Names

A name is `(name C₁ … Cₙ)`: `(name`, then for each component from the root a space and the
component, then `)`. A string component `s` is `s`, the UTF-8 byte length of `s` in decimal,
`:` and the bytes of `s` verbatim (no escaping); a numeric component `i` is `n` and `i` in
decimal. The anonymous name is `(name)`. For example `Nat.add` is `(name s3:Nat s3:add)`,
`«?a.b»` is `(name s4:?a.b)`, `«?a».b` is `(name s2:?a s1:b)` and `x.1` is `(name s1:x n1)`.

## Levels

`zero` is `z`, `succ l` is `(succ L)`, `max a b` is `(max A B)`, `imax a b` is `(imax A B)`,
`param n` is `(param N)` and `mvar m` is `(lmvar N)`, `N` a name as above. So the level `1` is
`(succ z)`.

## Why it is injective

Every piece's end is known from its own text: a parenthesized piece has a fixed number of
sub-pieces, a number ends at the first character that is not a digit, and a string (a literal or a
name component) ends after the number of bytes its length prefix gives, whatever those bytes are. So
two different names, levels or expressions never print alike. `Name.toString` is not used: its
escaping is not injective (`«?a.b»` and `«?a».b` both print `?a.b`).
