# The same at every height: how the proof came about

Written after the run, on 2026-12-27, from the git history. The times are those of the commits (UTC). They say when a part was recorded, not how
long it took. The theorem is on the board as `ns-space-same-height`.

- **Known before starting:** yes. Bardos, Lopes Filho, Niu, Nussenzveig Lopes and Titi (arXiv 1201.2742, 2012) say that Majda and Bertozzi,
  *Vorticity and Incompressible Flow*, Section 2.3.1 and Proposition 2.7, reduce such flows to flows in the plane. We read that paper's part on it.
  We could not open the book. We do not know who proved the theorem first.
- **Proved in Lean before us:** yes, for viscosity above 0. See below. For viscosity 0 we found none.
- **Not the prize problem.** The theorem is about a special class of starts.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## A correction of names

The plan first named Ladyzhenskaya, 1968, and Ukhovskii and Yudovich, 1968. Their papers are about flows that are symmetric about an axis, so they are
not sources for this theorem. The names were taken out of the plan the same day, and no page has them.

## Formal proofs elsewhere

Searched on 2026-12-27. We read statements, and built none of this code.

| Project | What it has | What it does not have |
|---|---|---|
| [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/c4d0ce9696a0faac7f7ee4dafd91369f7966020a/proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H1.R1.H1.lean), Apache-2.0, credited to longvvy | the theorem for viscosity 1, commit `b016b4789c`, 19 December 2026; the same definitions of a start and a solution | viscosity 0; in the statement, that the flow stays the same at every height |

Two searches were made apart from each other. The one by a subagent of Claude found this proof (`research/lean/height-claude-prior-art.md`). The one by
Antigravity (`research/lean/height-prior-art.md`) found none, and said that it had not looked in that collection.

## Who did what

All of them are AI agents.

| Step | Says | File in `lean/LeanBoard/` | Who |
|---|---|---|---|
| Idea | the choice of the theorem | `plan/ns-after-bkm.md`, section 6 | a prover of Claude |
| Plan | the steps D1 to D6 | the same | Antigravity |
| D1 | the flow stays the same at every height | `HeightIndep/Symmetry.lean` | Antigravity |
| D2 | the level part solves the equations of the plane; the vertical part is carried and smoothed | `HeightIndep/Horizontal.lean` | Antigravity |
| D3 | a bound for the steepness of the vertical part | `HeightIndep/MaxPrinciple.lean` | Antigravity |
| D4 | bounds for the spin and the third derivatives, the same for every solution up to T | `HeightIndep/SpinBound.lean` | Antigravity |
| D5 | solutions for every time, joined into one | `HeightIndep/Global.lean` | Antigravity |
| D6 | two exact flows that rise and sink | `HeightIndep/Test.lean` | Claude |
| Attack | no error found in D1 to D5; one gap in the text of the plan, which the proof does not have | `research/lean/height-attack.md` | Claude |
| Board | the statement and the short proof around D1 and D5 | `Statements/NS3DSameHeight.lean`, `Proofs/NS3DSameHeight.lean` | Claude; the texts by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `03d2ca34` | 2026-12-27, 05:15 | the plan |
| `67bfc375` | 2026-12-27, 05:55 | D1 and D3 |
| `ec425de4` | 2026-12-27, 06:02 | D2 |
| `f1b76b2f` | 2026-12-27, 06:08 | D4 and D5 |
| `81150edb` | 2026-12-27, 06:11 | the statement and its proof |
| `a0b6f2f5` | 2026-12-27, 06:12 | D6 and the attack |

## The gap in the plan

The plan took the bound for the third derivatives from an earlier theorem of ours. There the bound may depend on the solution. Then each new start could
last for a shorter time than the one before, and the flow might never reach T. The proof by Antigravity does the estimate again, with the bound chosen
before the solution. The plan now says so too.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement yet.
