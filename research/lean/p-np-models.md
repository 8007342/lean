# P and NP: machine-model choices

Status on 27 December 2026: the definitions are in `lean/LeanBoard/Defs/PNP.lean`, and `P ⊆ NP` is proved
(`lean/LeanBoard/PNP/`). What follows was written before that. No P-versus-NP claim is made here.

Open witness goal: `P_subset_NP` needs a machine-level conversion from a decider to
a verifier. The constant-language examples below have been proved in the Lean draft;
these are proof obligations, not a P-versus-NP claim.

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

## Machine plan for `P_subset_NP`

Given a P witness for a language `L`, keep its decider machine `M` and define the
verifier by `R (x, w) := L x`. Use the constant polynomial zero for the certificate
bound: the only eligible witness is `[]`, which proves the required equivalence because
the verifier ignores `w`.

The verifier machine must accept the product encoding as input, rather than the direct
list encoding used by `M`. Mathlib's `encodingProd` concatenates the first encoded list
tagged with `Sum.inl` and the second tagged with `Sum.inr`. A wrapper TM2 can scan this
stream, copy the first component onto an auxiliary stack, discard the second component,
then restore the first component in its original order onto the input stack expected by
`M`. It then transfers control to `M`, with its other stacks initialized empty, and
returns `M`'s output bit. The wrapper and `M` can be combined using disjoint finite
state and stack-index summands.

The preprocessing and stack transfer take linear time in the encoded pair length
`n = |x| + |w|`; the decider then takes at most its polynomial bound `p(|x|)`.
Since `|x| ≤ n`, a polynomial such as `n + p(n)` bounds the combined runtime. The
remaining formal work is to define the wrapper and stack reindexing, prove that decoding
and restoration recover exactly `x`, and establish this runtime bound in
`TM2ComputableInPolyTime`. Mathlib provides the encoding and time-bounded machine
interface, but this draft has not yet proved that construction or a general TM2
composition theorem.

The Lean draft now has the generic constant-output machine and verified P witnesses for
the empty and universal languages, plus a verified always-accept verifier and
`universalLanguage_mem_NP`. In Mathlib's `TM2ComputableInPolyTime` interface, even a
constant-output machine must consume the entire input stack before reaching the required
halt configuration; that obligation is handled by the shared `constTM` proof.

## Sources and licences

- Mathlib, Apache-2.0: <https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/TuringMachine/Computable.lean>
- Mathlib, Apache-2.0: <https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/Encoding.lean>
- Formal Conjectures, Apache-2.0: <https://github.com/google-deepmind/formal-conjectures/tree/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63>
- LeanMillenniumPrizeProblems, Apache-2.0: <https://github.com/lean-dojo/LeanMillenniumPrizeProblems>
- Cook, “The P versus NP Problem,” Clay Mathematics Institute: <https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf>
