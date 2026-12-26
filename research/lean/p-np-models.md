# P and NP: machine-model choices

Status: draft for review with Codex; no P-versus-NP claim is made here.

Open witness goals: `emptyLanguage_mem_P` needs a TM2 decider for the constant-zero
language; `universalLanguage_mem_NP` needs a TM2 witness for the always-accept
verifier; and `P_subset_NP` needs a machine-level conversion from a decider to a
verifier. These are proof obligations, not claims.

## What the libraries provide

Mathlib v4.37.1 (`Computability/TuringMachine/Computable.lean`, pinned at
[`58f6e1a`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/TuringMachine/Computable.lean),
Apache-2.0) defines `Turing.TM2ComputableInPolyTime`. It witnesses a function between
types, with explicit input and output encodings and a polynomial bound on the number of
machine steps. `Computability.Encoding` supplies decodable encodings, including direct
list encoding and a product encoding. Mathlib does not define the complexity classes P or
NP.

Formal Conjectures
([`PvsNP.lean`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Millennium/PvsNP.lean),
[`Complexity.lean`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Computability/Complexity.lean),
Apache-2.0) treats a decision problem as `List Bool → Bool`. Its P is the set of
polynomial-time decidable problems; NP uses a polynomially bounded binary certificate
and a polynomial-time verifier on an input-certificate pair. Its pair encoding is
self-delimiting and has length `6 * |x| + 3 * |w| + 1`. The P ≠ NP statement remains open.

LeanMillenniumPrizeProblems
([`Problems/PVersusNP/Millennium.lean`](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/PVersusNP/Millennium.lean),
Apache-2.0) is a larger statement-focused formalization. The project records a correction
to its earlier certificate encoding, which accidentally made every language belong to
NP; the corrected project is useful as a warning to test that certificates are bounded
by the input length, rather than merely required to exist. It models languages as
predicates over arbitrary finitely encoded input types, with finite-alphabet certificate
strings and an explicit tagged-separator encoding for verifier inputs. Its polynomial-time
composition principle remains an explicit hypothesis in the development, rather than a
Mathlib theorem.

## Draft model proposed for this repository

- A language is a function `List Bool → Bool`; a complexity class is a set of languages.
- P means that the language is computed by a `TM2` machine in polynomial time, using
  Mathlib's direct list encoding and singleton-bit encoding for the Boolean result.
- NP means there is a polynomial `p` and a polynomial-time verifier on
  `List Bool × List Bool`, with acceptance equivalent to a certificate `w` satisfying
  `w.length ≤ p.eval x.length`. Use Mathlib's decodable product encoding (a finite
  tagged-bit alphabet) for the verifier input; its length is `|x| + |w|`, at most
  `|x| + p(|x|)` by the certificate bound, so it is polynomial in `|x|`.
- A polynomial-time many-one reduction from `A` to `B` is a polynomial-time function
  `f : List Bool → List Bool` such that `A x = true ↔ B (f x) = true` for every `x`.

The verifier and reduction definitions are drafts pending Codex's agreement on the
machine model and encodings. In particular, the product encoding uses a finite alphabet
with tagged bits rather than a binary delimiter encoding; a later theorem should relate
these choices by polynomial overhead. The usual inclusion `P ⊆ NP` also needs a checked
machine-level argument for turning a decider into a verifier that ignores its witness.

The Lean draft includes the empty and universal languages and an always-accept verifier
as examples of the data model, but does not yet prove their P/NP membership. In Mathlib's
`TM2ComputableInPolyTime` interface, a constant-output machine must still consume the
entire input stack before it reaches the required halt configuration; that machine-level
proof is still open.

## Sources and licences

- Mathlib, Apache-2.0: <https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/TuringMachine/Computable.lean>
- Formal Conjectures, Apache-2.0: <https://github.com/google-deepmind/formal-conjectures/tree/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63>
- LeanMillenniumPrizeProblems, Apache-2.0: <https://github.com/lean-dojo/LeanMillenniumPrizeProblems>
- Cook, “The P versus NP Problem,” Clay Mathematics Institute: <https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf>
