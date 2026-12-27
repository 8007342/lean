# With friction, only a steady wind can run both ways in time: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `ns-friction-arrow`. Its counterpart without friction is `ns-film-backwards`.

- **Known before starting:** yes. It follows from the decay of the energy, which is on the board as `ns-comes-to-rest`.
- **Proved in Lean before us:** none found. Where we looked is in `research/lean/euler-reversal-prior-art.md`,
  `research/lean/atlas-paperlib-check.md` and `research/lean/arrow-attack.md`.
- **Not the prize problem.** The flow is given.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proof | with friction, only a constant velocity runs both ways, whatever the two pressures | `lean/LeanBoard/EulerReverse/Friction.lean` | Claude, while it attacked the theorem without friction |
| The step before it | a flow with friction comes to rest | `lean/LeanBoard/Decay/Rest.lean` | see `lean/journal/ns-comes-to-rest/README.md` |
| Attack | no gap | `research/lean/arrow-attack.md` | Antigravity, an AI of another make |
| Board | the statement and the one line that points to the proof | `Statements/FrictionArrow.lean`, `Proofs/FrictionArrow.lean` | Claude; the texts and the wider search by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `4686085d` | 2026-12-27, 09:50 | the theorem, with the tests |
| `9591e078` | 2026-12-27, 10:01 | the statement for the board |
| `639acbc1` | 2026-12-27, 10:03 | the attack |

**The attack is on the theorem in the library** (`only_rest_reverses`, at `9b13d18a`). The file with the statement was not there yet. The proof of the statement only applies that theorem.

## What the tests show

| Test | Shows |
|---|---|
| `reversed_shear_not_ns_any` | with friction, the film of the sliding layers cannot run backwards, whatever the pressure |
| `drift_reverses` | without friction a flow that is no steady wind runs both ways: the condition on the friction is needed |

`lean/LeanBoard/EulerReverse/Attack.lean` also shows that a steady wind meets both conditions. So the theorem is not empty.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- The trusted statement was written after the proof, not before.
