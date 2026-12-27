# L-shaped tiles and a missing square: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `l-tiles`.

- **Known before starting:** yes. J. M. Ash and S. W. Golomb, 2004, for all boards; S. W. Golomb, 1954, for the sides 2, 4, 8, 16 and so on. We could not
  open these papers. We took the statement from arXiv cs/0606059, Theorem 2.
- **Proved in a prover before us:** the second part. In Isabelle in 2008 (T. Nipkow and L. Paulson), and in Lean on 15 December 2026 (`tamnd/math3-lean`).
  For a missing corner, `slef/TilingPolyomino` has the answer for all boards in Lean.
- **In Lean** we found no proof of the first part on 27 December 2026. We could not search inside all files of GitHub.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | the sides 2, 4, 8, 16 and so on | `research/lean/flow-candidates.md`, row AC, on the branch `work/4232-idea` | Antigravity |
| First proof | the second part | `lean/LeanBoard/Tromino/Tiling.lean` | Antigravity |
| Search | the second part is in Lean already; the larger theorem was not found there; a plan for its proof | `research/lean/boards-prior-art.md`, section AC | a subagent of Claude |
| Second proof | the first part, for all boards | `lean/LeanBoard/Tromino/Rectangles.lean` | Antigravity |
| Attack | no gap in both proofs | `research/lean/tromino-attack.md`, `lean/LeanBoard/Tromino/Attack.lean` | Claude |
| Definitions | written for readers, and proved to say the same as those of the proofs | `lean/LeanBoard/Defs/LTiles.lean`, `Tromino/Link.lean` | Claude |
| Board | the statement, and the short proof around it | `Statements/LTiles.lean`, `Proofs/LTiles.lean` | Claude; the cards and the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `7733ff54` | 2026-12-27, 16:35 | the proposal |
| `e148c799` | 2026-12-27, 16:53 | the proof of the second part |
| `81d3ce1c` | 2026-12-27, 16:54 | the search |
| `f2781342` | 2026-12-27, 17:10 | the proof of the first part |
| `03465327` | 2026-12-27, 17:19 | the attack, the definitions and the statement |

## What the facts around it show

| Fact | Shows |
|---|---|
| `five_corner` | 5 by 5 can be covered without a corner, and not without the square `(2, 1)` |
| `one_row` | the condition `2 ≤ m` is needed: 1 by 4 meets the others, and no tile fits |
| `never` | if `m * n` does not leave the remainder 1, no missing square works |
| `only_overlap` | tiles that overlap are refused, even if all else is right |
| `checker_refuses`, `condition_needed` | the program that tries the written lists refuses wrong ones, and needs a missing square on the board |
| `isL_iff`, `covers_iff`, `alwaysCovered_iff` | the definitions for readers and those of the proofs say the same |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- The program that found the written lists for 7 by 7 and 11 by 11.
- The search program of the attack. The report describes it, but the code is not in the repository.
- No person has read the statement.
