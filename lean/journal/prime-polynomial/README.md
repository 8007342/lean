# No polynomial gives only primes: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `prime-polynomial`.

- **Known before starting:** yes. Later books give it to Christian Goldbach, 1752. We did not open a letter of his that has it.
- **Proved in Lean before us:** the theorem, in `facebookresearch/atlas-lean`, dated 10 December 2026; found after the page was made. A part, `prop_2_2_i` in `rndmx/SPCL`, is dated 9 August 2026.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | some value from every place on is not a prime | `research/lean/flow-candidates.md`, row Y, on the branch `work/4188-idea` | Antigravity |
| Proof | more: as many different prime factors as one likes, by steps of the square of a value | `lean/LeanBoard/PrimePoly/Composite.lean` | Claude |
| Tests | Euler's polynomial, the constant 2, the values 0 and ±1, a polynomial with fractions | `lean/LeanBoard/PrimePoly/Test.lean` | Claude |
| Search | the sources, and the part in SPCL | `research/lean/bars-polynomial-prior-art.md` | a subagent of Claude |
| Attack | no gap; it built the files and tried ten more checks in Lean | `research/lean/prime-polynomial-attack.md` | Antigravity |
| Board | the statement and the short proof around it | `Statements/PrimePolynomial.lean`, `Proofs/PrimePolynomial.lean` | Claude; the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `c13d7ddd` | 2026-12-27, 13:14 | the proposal |
| `1d1e7478` | 2026-12-27, 13:17 | the proof, the tests and the statement |
| `7b105e4c` | 2026-12-27, 14:20 | the search |
| `72a2ad80` | 2026-12-27, 14:21 | the attack |
| `1a5cf4be` | 2026-12-27, 14:26 | the sources and the earlier Lean proof, named in the statement file |

## What the facts around it show

| Fact | Shows |
|---|---|
| `euler_primes`, `euler_forty` | forty primes in a row, and `41 · 41` right after them |
| `constant_fails` | for the constant polynomial 2 the claim is false, so "not constant" is needed |
| `zero_not_composite`, `one_not_composite`, `prime_not_composite` | the conclusion leaves out 0, 1, −1, and primes with either sign |
| `triangular_composite` | the proof also covers `n (n + 1) / 2`, with fractions in front and whole values |
| `positive_only_at_zeros` | why a polynomial in several variables can have exactly the primes as its positive values |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- The code of the ten extra checks of the attack. The report describes them.
- No person has read the statement.
- We could not open the paper of Jones, Sato, Wada and Wiens.
