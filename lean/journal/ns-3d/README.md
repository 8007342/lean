# Smooth flows in space, for a short time and past `T`: how the proofs came about

Written after the run, on 2026-12-26, from `plan/ns-next.md` and the git history. The times are those of the commits (UTC): they say when a
part was recorded, not how long it took. The theorems are on the board as `ns-space-short-time` and `ns-space-continuation`.

- **Known before starting:** both theorems. Clay's text on the prize problem says that a solution for a short time is known. Jean Leray's work
  of 1934 has both for flows in all of space, as a review of it says (arXiv 1708.09787, Theorem 3.9 and Corollary 3.12).
- **Not the prize problem:** that one asks about all times. The second theorem assumes a bound. Whether it always holds is not settled.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Formal proofs elsewhere

Searched on 2026-12-26, after the proofs were written. We read definitions and statements, and built none of this code.

| Project | What it proves in Lean | What it does not |
|---|---|---|
| [periodic-ns-classical-continuation](https://github.com/BenFrohman/periodic-ns-classical-continuation) `af36bd2`, Benjamin Frohman, Apache-2.0 | `periodicLocalExistence_of_nonneg`: **the short-time theorem, for periodic flows**; its file is dated 31 October 2026. A flow goes on while its norm in H^s with s > 5/2 is bounded, or while the largest vorticity has a finite integral over time | Our condition is there as `PeriodicH1BlowupCriterion`, a known theorem that the files name and do not prove |
| [BlowupZoo](https://github.com/lean-dojo/BlowupZoo) `4b2cf4d4`, `NavierStokes/Unforced/Uniqueness/`, by Levent Alpöge and Tristan Buckmaster | `exists_symbolFlow_of_homBound`: in all of space, with viscosity 1, a flow written as waves goes on while its gradient is bounded in the mean. `exists_local_varConst`: it exists for a short time | Periodic flows |
| [ns-mns2-flowmap-bridge](https://github.com/HeliCorgi/ns-mns2-flowmap-bridge) `de51848`, Apache-2.0 | In all of space: a solution for a short time, and that its norm in H^3 is unbounded if it does not go on | Solutions at every point: its text says that derivatives in space are taken in a weak sense |
| [torus-fourier-ns-lemmas](https://github.com/BenFrohman/torus-fourier-ns-lemmas) `22111f0` | The system with finitely many waves goes on under a bound | The limit |

Looked at by words in file names and texts only: PDEAtlas `214af29`, OpenAI's NavierStokesAndEuler `f9e8bc5`, navier-formal `340cfdc`. A
repository named `samuelburbulla/Lean` appeared in the search and could not be opened. Isabelle, Rocq and HOL Light were not searched again;
`research/lean/ns-2d-prior-art.md` says what was seen there.

A claim to keep in mind: on 20 November 2026 Alpöge and Buckmaster claimed a flow without force that breaks down, also a periodic one. BlowupZoo
says that a part of the proof, a certificate, is not released, so the claim is not checked. If it holds, the condition of the second theorem fails for that flow.

## Who did what

All of them are AI agents. The names of the steps are those of the plan.

| Step | Says | File in `lean/LeanBoard/NS3D/` | Who |
|---|---|---|---|
| Plan | the short-time theorem in steps M1 to M12, and the goal E4 | `plan/ns-next.md`, `Drafts/NSNext.lean` | Antigravity |
| M3 | sums over all waves; a bound for products | `SobolevTorus.lean` | Antigravity |
| M4 | no total effect on the energy | `GalerkinCancel.lean` | Antigravity |
| M5 | the system with finitely many waves has a solution for all time | `GalerkinODE.lean` | a subagent of Claude |
| M6, M7 | bounds for a short time, for every derivative | `LocalH2.lean`, `LocalBootstrap.lean` | Claude and its subagents |
| M8 | from the starting flow to waves | `FourierBridge.lean` | Antigravity |
| M9 | the limit | `Compactness.lean` | Antigravity |
| M10, M11 | back to a velocity and a pressure | `Modes.lean`, `Series.lean`, `ModeAlgebra.lean`, `Reconstruct.lean` | Antigravity |
| M12 | the parts joined: the short-time theorem | `LocalGlobal.lean` | Antigravity |
| Plan of the continuation | nine statements X1 to X9 | `Drafts/NSExtend.lean` | Claude |
| X1 to X3 | one time for all starts with a bounded size | `LocalUniform.lean`, `LocalH1.lean` | Claude and its subagents |
| X4 | the limit on a given interval | `Compactness.lean` | Claude, with the proof of Antigravity |
| X5 | the size of the waves from energy and gradient | `InitialH1.lean` | Claude and its subagents |
| X7 to X9 | energy, uniqueness, joining two flows | `TimeSet.lean` | Claude and its subagents |
| X6, E4 | the continuation theorem and its turned-around form | `Continuation.lean` | Claude and its subagents |
| Test | a flow that moves meets the conditions of both | `ContinuationTest.lean` | Claude and its subagents |
| Board | one definition with a set of times, and the two statements | `ClayTimes.lean`, `Defs/PeriodicSolutionOn.lean` | Claude and its subagents |

**M1 and M2 were not needed.** An inequality of Ladyzhenskaya in space (`Ladyzhenskaya.lean`) is proved, and neither theorem uses it.

## When

| Commit | Recorded | What |
|---|---|---|
| `0999ca4` | 2026-12-26, 22:46 | the plan, with the steps stated |
| `6f6e29d` | 2026-12-26, 22:56 | M3 and M4 |
| `d70f2ee` | 2026-12-26, 23:04 | M8 and M10 |
| `aab0258`, `dd9895d` | 2026-12-26, 23:08 | M6 and M5 |
| `36dcd50` | 2026-12-26, 23:09 | M11 |
| `fe77fe0` | 2026-12-26, 23:10 | M7 |
| `c6a04e7`, `3292222` | 2026-12-26, 23:14 | the nine statements of the continuation, and X1 |
| `72805a2` | 2026-12-26, 23:15 | M9, and with it the short-time theorem |
| `c386f7a` to `c13c9f0` | 2026-12-26, 23:25 | X2 to X9 and the continuation theorem |
| `5201007`, `ca3e703` | 2026-12-26, 23:30 | its turned-around form, and the test |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statements yet. Another AI agent, Codex, was trying to find faults in them when this was written. Its result was not known.
