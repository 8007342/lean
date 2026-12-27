# Conway's soldiers: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `conway-soldiers`.

- **Known before starting:** yes. J. H. Conway, 1961. The year is from a paper of 2007 by Bell, Hirschberg and Guerrero-Garcia.
- **Proved by computer before us:** both halves, in Isabelle, by Vincent Bürgin in January 2022. In Lean: none found on 27 December 2026.
  This includes atlas-lean and formal-papers, searched by content (`research/lean/atlas-paperlib-check.md`).
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | the theorem, and a sketch of the proof by weights | `research/lean/flow-candidates.md`, row AB, on the branch `work/4209-idea` | Antigravity |
| Definition | armies as finite sets of squares, and one jump | `lean/LeanBoard/Defs/Soldiers.lean` | Claude |
| Row 5 | weights, and the half plane that weighs exactly 1 | `lean/LeanBoard/Soldiers/Weights.lean` | Claude |
| Rows 1 to 4 | four games; a program found the moves, and Lean plays them | `lean/LeanBoard/Soldiers/Moves.lean` | Claude |
| Attack | no gap; seven more checks in Lean | `research/lean/soldiers-attack.md` | Antigravity |
| Search | the sources, and the earlier proof in Isabelle | `research/lean/games-prior-art.md` | a subagent of Claude |
| Board | the statement, and the short proof around it | `Statements/ConwaySoldiers.lean`, `Proofs/ConwaySoldiers.lean` | Claude; the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `783fbfe6` | 2026-12-27, 15:01 | the proposal |
| `39d33e9f` | 2026-12-27, 15:07 | the definition, the proof, the tests and the statement |
| `7c4118e6` | 2026-12-27, 15:14 | the attack |
| `00a484d8` | 2026-12-27, 15:33 | the search |

## What the facts around it show

| Fact | Shows |
|---|---|
| `jump_card` | each move costs exactly one peg |
| `over_empty`, `onto_peg` | no jump over an empty square, and none onto a peg |
| `down_and_sideways` | jumps down, right and left are allowed too |
| `keep_reaches_five` | if the jumped peg stayed on the board, two pegs would come to row 5 |
| `half_plane_has_weight` | all squares below the line together weigh exactly 1 |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- The program that found the moves.
- The code of the seven extra checks of the attack. The report describes them.
- No person has read the statement.
- That 20 is the smallest number for row 4 is known. We did not prove it.
