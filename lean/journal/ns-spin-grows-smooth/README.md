# Spin can grow without end, and still nothing breaks: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `ns-spin-grows-smooth`.

- **Known before starting:** yes. The flow is credited to DiPerna and Majda (1987), and the growth of its spin to Yudovich (2000).
- **Proved in Lean before us:** none found. Where we looked is in `research/lean/spin-grows-prior-art.md`
  and `research/lean/atlas-paperlib-check.md`.
- **Not the prize problem.** It is one flow, without friction.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| The flow, as a test | it solves the equations, and its spin at one place is at least `4π²t` | `lean/LeanBoard/HeightIndep/Test.lean` | Claude, for the theorem `ns-space-same-height` |
| Proposal | make it a theorem of its own | `research/lean/flow-candidates.md` (row O) | a subagent of Claude |
| The spin at every place | the curl written out, the upper bound, the speed, the criterion | `lean/LeanBoard/HeightIndep/SpinGrows.lean` | Claude |
| Board | the statement and the short proof around it | `Statements/SpinGrowsSmooth.lean`, `Proofs/SpinGrowsSmooth.lean` | Claude; the texts and the search by a subagent of Claude |
| Attack | sound; two sentences of the docstring were made more careful | `research/lean/spin-grows-attack.md` | Antigravity |

| Commit | Recorded | What |
|---|---|---|
| `a0b6f2f5` | 2026-12-27, 06:12 | the flow, as a test for another theorem |
| `10e7b905` | 2026-12-27, 10:32 | the spin at every place, and the statement for the board |

## What the facts around it show

| Fact | Shows |
|---|---|
| `stretch_speed_le` | the speed is never more than 2: only the spin grows |
| `spin_passes_every_bound` | for every number, the greatest spin is above it from some time on |
| `criterion_not_touched` | up to every time, the spin has a bound with a finite integral |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- We could not open the paper of 1987. What it contains we know from Bardos and Titi.
