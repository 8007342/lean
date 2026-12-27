# Whole-number distances force a line: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `anning-erdos`.

- **Known before starting:** yes. It is a theorem of Norman Anning and Paul Erdős, from 1945.
- **Proved in Lean before us:** yes, the same statement by the same idea, in `zblore/fc-anning-erdos`, public since 7 November 2026.
  Formal-conjectures names this proof by its Palomar number. We could not open that entry, so we found the project itself only after our proof was written.
- **What ours adds:** the bound `card_le`, at most `2(2a + 1)(2b + 1)` points. We found no such bound with these numbers in Lean.
- **Not new:** large finite sets (`as_many_as_you_like`). The project open-math-agents had them before.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal and plan | the statement is in formal-conjectures; a quadratic equation instead of curves | `research/lean/flow-candidates.md`, row T, on the branch `work/4166-cand` | Antigravity |
| Proof | the equation, two points for each pair, the bound, the line | `lean/LeanBoard/Anning/Bound.lean` | Claude |
| Tests | a line, a triangle, a circle with fractions, large finite sets | `lean/LeanBoard/Anning/Test.lean` | Claude |
| Attack | no error found | `research/lean/anning-attack.md` | Antigravity |
| Search | the earlier proof, and other near finds | `research/lean/orchard-anning-prior-art.md` | a subagent of Claude |
| Board | the statement as in the source, and the short proof around it | `Statements/AnningErdos.lean`, `Proofs/AnningErdos.lean` | Claude; the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `0ce92bd4` | 2026-12-27, 12:04 | the proof, the tests and the statement for the board |
| `804b9370` | 2026-12-27, 12:04 | the statement is locked |
| `f1961496` | 2026-12-27, 12:11 | the attack |
| `6f8d43eb` | 2026-12-27, 12:23 | the search that found the earlier proof |

## What the facts around it show

| Fact | Shows |
|---|---|
| `whole_line` | the conditions can be met: the points `(n, 0)` |
| `triangle` | “infinitely many” is needed |
| `rational_circle` | “whole number” cannot be replaced by “fraction” |
| `as_many_as_you_like` | no single bound serves for all finite sets |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- We could not open the two papers of 1945.
- The locked statement file still says that we could not read the earlier proof. That was true when it was written.
