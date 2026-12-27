# A mirror symmetry stays, and the mirror is a wall: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `ns-mirror-walls`.

- **Known before starting:** yes. That a symmetry stays, by uniqueness, is called well known in the papers that we read.
- **Proved in Lean before us:** the symmetry, for dimension 3, friction above 0 and the mirror `x₃ = 0`. It is `mirror_invariant` in `chubbybrookloachh/navier-stokes-lean`, public since 24 November 2026.
- **What ours adds:** every dimension and direction, flows without friction, and the two walls.
- **Not the prize problem.** The flow is assumed.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | mirror symmetry stays; none found in six projects | `research/lean/flow-candidates.md` (row P) | Antigravity |
| Wider search | the earlier proof exists | `research/lean/mirror-prior-art.md` | a subagent of Claude |
| Proof | the mirror picture is a flow, then uniqueness, then the walls | `lean/LeanBoard/Mirror/Symmetry.lean` | Antigravity |
| Tests | the whirls, and a flow that crosses | `lean/LeanBoard/Mirror/Test.lean` | Antigravity |
| Attack | no gap; the test flows were weak, so one that moves was added | `research/lean/mirror-attack.md`, `lean/LeanBoard/Mirror/Attack.lean` | Claude |
| Board | the definition of the mirror, the statement, the short proof around it | `Defs/Mirror.lean`, `Statements/MirrorWalls.lean`, `Proofs/MirrorWalls.lean` | Claude; the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `79c854b8` | 2026-12-27, 11:14 | the search that found the earlier proof |
| `97395bec` | 2026-12-27, 11:20 | the proof, the tests, and "no rhythm with friction" |
| `0dcd9a84` | 2026-12-27, 11:25 | the attack |
| `d5ca5b05` | 2026-12-27, 11:25 | the definition and the statement for the board |

## What the facts around it show

| Fact | Shows |
|---|---|
| `wall_lets_slide` | the wall does not brake: the speed along it has no slope across it |
| `moving_cells` | whirls that move along the wall, with friction and without; the walls stay |
| `crossVel_breaks_symmetry` | without a symmetric start the claim is false |
| `needs_no_force`, `needs_periodic_pressure` | with a force, or with a pressure that does not repeat, it is false |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- That no drop crosses the wall is not proved.
- We could not open the paper of Taylor and Green (1937), so we do not say what it has.
