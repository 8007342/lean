# Knight's tours: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `knight-tour`.

- **Known before starting:** yes. A. J. Schwenk, 1991, for closed tours. We could not open his paper. We compared part 1 with Theorem 1.1 of arXiv 1202.5291,
  which quotes it.
- **Proved in a prover before us:** in part. Lukas Koller, in Isabelle, January 2022: tours exist if both sides are at least 5. He joins two boards at the same
  squares as we do. In Lean, `matheus-fsc/KnightMove` had the exchange of two steps on 24 December 2026, three days before us.
- **In Lean** we found no proof of parts 1 and 2 on 27 December 2026. We could not search inside all files of GitHub.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | no closed tour on an odd board; tours on 6 by 6 and 5 by 5 | `research/lean/flow-candidates.md`, row AE, on the branch `work/4232-idea` | Antigravity |
| Definitions | a knight's move, a tour, a closed tour | `lean/LeanBoard/Defs/KnightTour.lean` | Claude |
| First proof | the colours, the odd boards, the ends of a tour | `lean/LeanBoard/Knight/Tour.lean` | Claude |
| Larger boards | two tours become one; 18 written tours; all boards from 5 by 5 on | `lean/LeanBoard/Knight/Glue.lean`, `Large.lean` | Claude |
| Attack | no gap in the part for sides from 5 on | `research/lean/knight-attack.md` | Antigravity |
| Whole answer | 1, 2 and 4 rows; 3 rows | `lean/LeanBoard/Knight/Cycle.lean`, `All.lean` | Claude |
| Second attack | no gap in `Cycle.lean`, `All.lean` and the whole statement | `research/lean/knight-attack.md` | Antigravity |
| Search | who proved it before us | `research/lean/boards-prior-art.md`, section AE | a subagent of Claude |
| Board | the statement, and the short proof around it | `Statements/KnightTour.lean`, `Proofs/KnightTour.lean` | Claude; the cards and the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `7733ff54` | 2026-12-27, 16:35 | the proposal |
| `b6eaebfd` | 2026-12-27, 16:43 | the definitions, the odd boards, two written tours, the tests |
| `e2a73032` | 2026-12-27, 16:47 | all boards with both sides at least 5 |
| `a5a03ef0` | 2026-12-27, 16:54 | the whole answer, with 1, 2, 3 and 4 rows |
| `9e5fcd8e` | 2026-12-27, 16:54 | the attack on the part for sides from 5 on |
| `81d3ce1c` | 2026-12-27, 16:54 | the search |
| `77e46976` | 2026-12-27, 16:57 | the search, finished: our joining of tours beside the two earlier ones |
| `8170465e` | 2026-12-27, 17:02 | the second attack, on the whole answer |

## What the facts around it show

| Fact | Shows |
|---|---|
| `wrong_move`, `square_twice`, `square_left_out`, `off_the_board` | a list that breaks one rule is no tour |
| `five_not_closed` | the written tour of 5 by 5 is not closed |
| `one_square`, `empty_board` | one square has a tour and no closed one; so has a board without squares |
| `no_tour_three` | the board of 3 by 3 has no tour at all |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- The program that searched for the written tours.
- The extra Lean checks of the two attacks. The report describes them, but the code is not in the repository.
- No person has read the statement.
