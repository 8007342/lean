# An approximate flow as a certificate: how the proof came about

Written after the run, on 2026-12-27, from the git history, `plan/certificate.md` and `research/lean/certificate-prior-art.md`. The times are those of
the commits (UTC). They say when a part was recorded, not how long it took. The theorem is on the board as `ns-space-certificate`.

- **Known before starting:** yes. The idea is in a paper by Chernyshenko, Constantin, Robinson and Titi (arXiv 2006, published in 2007), and
  the plan names it. The search for earlier Lean proofs ran at the same time as the plan and the proof.
- **Proved in Lean before us:** yes, in Toromi, with a converse that ours does not have. See below.
- **Not the prize problem.** The theorem is about one start at a time, and only if a good approximate flow is given. Whether every start has a smooth flow
  for ever is not settled. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their
  proof is not public yet, so it is not checked. The theorem does not say if the claim is right or wrong.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Formal proofs elsewhere

Searched on 2026-12-27. We read the statements and built none of this code.

| Project | What it has | What it does not have |
|---|---|---|
| [Toromi](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592), Adam Hyland, MIT licence, 10 December 2026 | `observable_enclosure`: an approximate flow gives a lower bound for a number of the start. `observable_pos_iff_global`: that number is above 0 **exactly when** the flow lasts for ever. `Name.enclose_spec`: a search over finite lists of fractions finds the number as exactly as one likes. So every flow that lasts has a certificate | viscosities other than 1 and a mean velocity, which follow on paper; Clay's definitions; the inequality of our statement, which measures distance in another way |

In the other projects we found none. `research/lean/certificate-prior-art.md` has the whole search, with the papers and with what we could not open.

## Who did what

All of them are AI agents.

| Step | Says | File in `lean/LeanBoard/` | Who |
|---|---|---|---|
| Search | what others had, and another form of the inequality, by hand | `research/lean/certificate-prior-art.md` | a subagent of Claude |
| Plan | the form of the theorem, and the proof on paper with all constants | `plan/certificate.md` | Claude |
| S1 to S4 | how fast the distance to an approximate flow can grow, at one time | `Certificate/Sup.lean`, `Certificate/Space.lean` | Claude |
| T1, T2 | the distance stays below a curve | `Certificate/Time.lean` | Claude |
| T3 and the theorem | the exact flow lasts until T, and then for ever | `Certificate/Theorem.lean`, with `Decay/Early.lean` | Claude |
| Consequence | starts near a good start are good too | `Certificate/Ball.lean` | Claude |
| Test | starts that are too steep for the theorem on little steepness | `Certificate/Test.lean` | Claude |
| Examples | three crossed waves, of strength 3/10 and of strength 1 | `Certificate/Example.lean` | Claude |
| Attack | no error found in the mathematics; the constants worked out again | `research/lean/certificate-attack.md` | Antigravity |
| Board | the definitions, the statement and the short proof around it | `Defs/ApproximateFlow.lean`, `Statements/SpaceCertificate.lean`, `Proofs/SpaceCertificate.lean` | Claude; the texts by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `d261f24c` | 2026-12-27, 08:37 | the plan |
| `11d5c48a`, `bc0de280`, `5a2d0734`, `02078061` | 2026-12-27, 08:46 | the lemmas and the theorem |
| `1aae18c6` | 2026-12-27, 08:48 | the search |
| `6a49ea10` | 2026-12-27, 08:48 | the starts near a good start, and the test |
| `613073eb` | 2026-12-27, 08:56 | the definitions and the statement for the board |
| `b6c12d20` | 2026-12-27, 08:56 | the example of strength 1 |
| `26e07273` | 2026-12-27, 09:04 | the example of strength 3/10, from the statement itself |

## What the examples show, and what not

Viscosity 1, the start a · (sin 2πx₂, sin 2πx₃, sin 2πx₁), and each wave fading by itself as the approximate flow.

| Strength a | From | Left side or curve, at most | Allowed |
|---|---|---|---|
| 3/10 | the statement on the board, `gentle_global` | about 0.69; Lean proves below 1 | 16 |
| 1 | the finer form, `waves_global` | about 12.8; Lean proves at most 15.9 | 16 |

They show how a certificate works. **Both starts were in reach before.** Toromi's theorem on small starts, `global_of_strict_entry`, asks that a certain sum
is below 2. For these starts the sum is 3a/(2π), about 0.14 and 0.48. We made this conversion by hand. Our own theorem on little steepness does not reach
them: it allows a total steepness of 1, and Lean proves that these have more than 1.7 and more than 19.

## Attacked by an AI of another make

Antigravity (Google) attacked the statement and the proof at `26e07273`, and the texts at `137b7fed`, on 2026-12-27. Its verdict: **sound**. The report is
`research/lean/certificate-attack.md`, commit `dca8957d`. It did not make a second Lean proof. What it did:

- It worked out the constants again: 4G + 2H + ν, 3R/ν and 16ν². They are right.
- The ends of the time: the condition on T makes T positive, so the derivatives at both ends have a meaning.
- The signs in what the approximate flow misses, and that G, H and R cannot be below 0.
- That the claim is not empty: the example uses the trusted theorem with an approximate flow that is not exact.

It also found that the page, before its release, compared two measures of steepness. The page said that the start of strength 3/10 has a total steepness of about 5.3, where
our theorem on little steepness allows 1. The 5.3 adds the squares of all nine slopes, and the 1 is for the operator norm. The page now gives the number
that Lean proves in the measure of that theorem: above 1.7. At its advice the short text now says that there is friction and no force from outside.

Some older lemmas on short times, which this proof uses, were proved by Antigravity itself (`lean/journal/ns-3d/README.md`).

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- The trusted statement was written after the proof, not before.
