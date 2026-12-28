# SAT is in NP: how the proof came about

Written after the run, on 2026-12-28, from the git history and `plan/sat-in-np.md`. The times are those of the commits (UTC). They say when a part was
recorded, not how long it took. The theorem is on the board as `sat-in-np`.

- **Known before starting:** yes, a textbook fact. Stephen Cook's text for Clay gives the reason.
- **Proved in a prover before us:** yes, many times: in Rocq (Lennard Gäher and Fabian Kunze), in Isabelle (Frank J. Balbach, 2023) and in at least 14
  Lean projects, eight of them with Mathlib's stack machines. The list is in `research/lean/sat-in-np-prior-art.md`.
- **The easy half.** That every problem in NP reduces to SAT is the hard half of the theorem of Cook and Levin. It is not proved here. Others have proved it, for example
  mcmorrod-web in lean-complexity-theory.
- **Not the prize problem.** The theorem says nothing about whether P and NP are equal.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

Claude, an AI agent, did all of it.

| Step | Says | File in `lean/LeanBoard/` |
|---|---|---|
| Definitions | formulas, their code in bits, the problem SAT | `Defs/SAT.lean` |
| Reading a code | no two formulas have the same code | `PNP/SATCode.lean` |
| Lookup machine | it finds the value of each literal, in quadratic time | `PNP/SATLookup.lean` |
| Checker | the certificate, and that it is right for formulas | `PNP/SATCheck.lean` |
| Theorem | two questions in NP, joined by "and" | `Statements/SATInNP.lean`, `Proofs/SATInNP.lean` |
| Tests | known answers, strings that are no code, certificates | `PNP/SATTest.lean` |

| Commit | Recorded | What |
|---|---|---|
| `95baa984d` | 2026-12-28, 01:45 | the definitions, the statement and tests |
| `657ee37d5` | 2026-12-28, 01:45 | the plan of the machine |
| `240822b5f` | 2026-12-28, 01:50 | the machine that puts the values in |
| `c4dd50da9` | 2026-12-28, 01:50 | the checker and the proof |
| `c33f7936a` | 2026-12-28, 01:52 | a comment and a test about certificates, corrected |

The search for earlier proofs was recorded at 02:23 (`357be76f7`), after the proof.

## A mistake in a comment

A comment said that the mark in a certificate ends a name. It stands in front of the name. One test named the wrong variable and passed anyway, because
the answer was no in both cases. It was found while the page was written. The statement, the definitions and the theorem were not affected. The tests now
say which variables are true.

## Not done yet

The attack by an AI of another make, and the kernel check of the theorem. No person has read the statement.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
