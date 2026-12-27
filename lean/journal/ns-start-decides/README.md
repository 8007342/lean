# Nearby starts stay near, for a while: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `ns-start-decides`.

- **Known before starting:** yes: a balance of energy, and Grönwall's inequality. Row D of `research/lean/flow-candidates.md` proposed it.
- **Proved in Lean before us:** the same bound for flows in all of space. Tau Ceti has it (8 December 2026), and OpenAI has it without friction (8 September 2026).
  For flows that repeat, in every dimension: none found. The list is in `research/lean/stability-prior-art.md`.
  formal-papers has equal flows for equal starts, in a channel in the plane: `research/lean/atlas-paperlib-check.md`.
- **Our first search was wrong on one point.** It said that Tau Ceti has no version without friction. The wider search found one.
- **Not the prize problem.** Both flows are given.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | the statement in words | `research/lean/flow-candidates.md` | a subagent of Claude |
| Proof | the distance grows by the factor `e^(2Gt)` at most | `lean/LeanBoard/Stability/ContinuousDep.lean` | Antigravity |
| Older parts | what pressure, friction and transport do to the difference | `lean/LeanBoard/Proofs/PeriodicUniqueness/` | the proof of `ns-periodic-uniqueness` |
| Test | a slow drift moves two flows apart | `lean/LeanBoard/Stability/Test.lean` | Antigravity |
| Attack | no gap; five more tests | `research/lean/stability-attack.md`, `lean/LeanBoard/Stability/Attack.lean` | Claude, an AI of another make |
| Board | the statement and the one line that points to the proof | `Statements/NearbyStarts.lean`, `Proofs/NearbyStarts.lean` | Claude; the texts and the wider search by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `b05457a7` | 2026-12-27, 09:56 | the proof, its test and a search in four projects |
| `d8021064` | 2026-12-27, 10:01 | the attack |
| `9e961dd4` | 2026-12-27, 10:01 | the statement for the board |

## What the tests show

| Test | Shows |
|---|---|
| `drift_shear_grows` | the distance is `a²` at the start and `a² + 2` at the time `1/(2\|a\|)`, for every drift `a` that is not 0 |
| `either_flow` | a bound on the slope of either flow will do |
| `friction_applies` | the theorem at work with friction |
| `false_for_negative_viscosity` | with a negative viscosity the claim is false |
| `needs_same_force` | with two different forces the claim is false |
| `factor_must_grow` | no factor that stays the same for all flows `v` and times will do |

Still missing: a test with two flows whose pressure is not 0.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- The trusted statement was written after the proof, not before.
