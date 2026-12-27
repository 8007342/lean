# In the plane, the greatest spin never grows: how the proof came about

Written after the run, on 2026-12-27, from the git history, `research/lean/plane-spin-attack.md` and `research/lean/plane-spin-prior-art.md`. The times are
those of the commits (UTC). They say when a part was recorded, not how long it took. The theorem is on the board as `ns-plane-max-spin`.

- **Known before starting:** yes. It is the maximum principle for the equation of the spin in the plane. Row C of `research/lean/flow-candidates.md`
  proposed it, with the parts that others had.
- **Proved in Lean before us:** in parts. See below.
- **Not the prize problem.** It is about the plane, and about a flow that is given.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Formal proofs elsewhere

Searched on 2026-12-27. We read these two files at the source, and built none of this code.

| Project | What it has | What it does not have |
|---|---|---|
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/c564c6809e20ce0e993ffd41f1f2b6197a11b1ac/TauCeti/Analysis/PDE/Incompressible/CauchyFormula.lean#L216), Apache-2.0, commit `a18396b30c`, 1 December 2026 | without friction, `scalarVorticity_flow_eq`: each particle keeps its spin. `eLpNorm_scalarVorticity_eq`: the greatest size is kept, and so is the total squared spin of the whole plane | friction. The flow need not repeat. It asks for one bound on the steepness, which a flow that repeats has on a finite stretch of time. So the case without friction follows from it, on paper |
| [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/c4d0ce9696a0faac7f7ee4dafd91369f7966020a/proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H1.R1.H1.lean#L332), credited to longvvy, commit `d34507fc90`, 18 December 2026 | viscosity 1, flows in space that repeat and are the same at every height. Its theorem says that some number bounds the upright spin up to a time T. The proof takes the greatest size at the start as this number | in the statement, that the number is the greatest size at the start; viscosity 0. Other viscosities above 0 follow with new units, on paper |

`plane-spin-prior-art.md` says "no exact match found". This speaks of Toromi and A pulso only. They bound the total squared spin, and not the greatest spin.
**So our theorem puts these parts into one statement.** It covers every viscosity from 0 on, both ends of the range, and any two times.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | the statement in words, and who had parts of it | `research/lean/flow-candidates.md` | a subagent of Claude |
| The equation of the spin | carried along and spread out | `lean/LeanBoard/Proofs/Enstrophy/` | subagents of Claude, for an earlier theorem |
| The maximum principle | for flows in the plane that repeat, viscosity 0 or more | `lean/LeanBoard/HeightIndep/MaxPrinciple.lean` | Antigravity, for an earlier theorem |
| Proof | the range is kept; the clock may start later; the greatest size | `lean/LeanBoard/PlaneSpin/MaxSpin.lean` | Antigravity |
| Test | sliding layers, with and without friction | `lean/LeanBoard/PlaneSpin/Test.lean` | Antigravity |
| Attack | no gap found; three more tests | `research/lean/plane-spin-attack.md`, `lean/LeanBoard/PlaneSpin/Attack.lean` | Claude |
| Board | the statement and the short proof around it | `Statements/PlaneMaxSpin.lean`, `Proofs/PlaneMaxSpin.lean` | Claude; the texts by a subagent of Claude |
| Remark | without friction the total squared spin is kept | `lean/LeanBoard/PlaneSpin/EnstrophyConserved.lean` | Antigravity. Claude attacked it: no gap, two more tests in `PlaneSpin/EnstrophyAttack.lean` |

| Commit | Recorded | What |
|---|---|---|
| `a57ec03a` | 2026-12-27, 09:30 | the proof and its test |
| `d005a443` | 2026-12-27, 09:40 | the attack |
| `0fa0dc6c` | 2026-12-27, 09:40 | the statement for the board |
| `97f9d09a` | 2026-12-27, 09:40 | the remark on the total squared spin |
| `8e77de71` | 2026-12-27, 09:50 | the attack on that remark |

## What the tests show

| Test | Shows |
|---|---|
| `shear_sharp_inviscid` | without friction the greatest spin can stay the same for ever |
| `shear_strict_decay` | with friction it falls, for this one flow |
| `drift_moves` | at one place the spin can go from the lowest value to the highest |
| `false_for_negative_viscosity` | the condition ν ≥ 0 is needed |
| `false_in_space` | in space the claim is false |
| `drift_keeps_total` | without friction the total squared spin is kept while the spin moves |
| `false_with_friction` | with friction the total falls, for the sliding layers |

The first test of the proof had a gap: in its flow nothing is carried anywhere that matters. The attack found this and added `drift_moves`.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- The trusted statement was written after the proof and the attack, not before.
