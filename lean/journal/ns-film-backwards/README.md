# Without friction, the film of a flow can run backwards: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `ns-film-backwards`.

- **Known before starting:** yes, an old remark. Row N of `research/lean/flow-candidates.md` proposed it as a contrast to the theorem that friction brings a flow to rest.
- **Proved in Lean before us:** none found. Where we looked is in `research/lean/euler-reversal-prior-art.md`
  and `research/lean/atlas-paperlib-check.md`.
- **Not the prize problem.** It is about flows without friction, and about a flow that is given.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | the statement in words | `research/lean/flow-candidates.md` | a subagent of Claude |
| Proof | the film run backwards solves the equations, in every dimension | `lean/LeanBoard/EulerReverse/TimeReversal.lean` | Antigravity |
| Test | sliding layers, without friction and with it | `lean/LeanBoard/EulerReverse/Test.lean` | Antigravity |
| Attack | no gap; two weak tests, both closed | `research/lean/film-backwards-attack.md`, `lean/LeanBoard/EulerReverse/Attack.lean` | Claude |
| The contrast, now on the board as `ns-friction-arrow` | with friction only a steady wind runs both ways | `lean/LeanBoard/EulerReverse/Friction.lean` | Claude |
| Attack on the contrast | no gap | `research/lean/arrow-attack.md` | Antigravity |
| Board | the statement and the short proof around it | `Statements/FilmBackwards.lean`, `Proofs/FilmBackwards.lean` | Claude; the texts and the wider search by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `d6ab536e` | 2026-12-27, 09:45 | the proof, its test and a search in three projects |
| `4686085d` | 2026-12-27, 09:50 | the attack and the contrast |
| `9b13d18a` | 2026-12-27, 09:50 | the statement for the board |
| `639acbc1` | 2026-12-27, 10:03 | the attack on the contrast |

## What the tests show

| Test | Shows |
|---|---|
| `drift_reverses` | a flow that changes in time, and its film run backwards |
| `velocity_must_turn` | the opposite order alone is not enough, whatever the pressure |
| `reversed_shear_not_ns_any` | with friction, the film of the sliding layers cannot run backwards, whatever the pressure |

The first test had a gap: its flow without friction does not change in time. A wrong theorem, without the turned velocities, would have passed it. The attack found this.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- The trusted statement was written after the proof and the attack, not before.
