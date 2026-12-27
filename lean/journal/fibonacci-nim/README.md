# Fibonacci Nim: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `fibonacci-nim`.

- **Known before starting:** yes. M. J. Whinihan, 1963. We could not open that paper, and know it from later ones.
- **Proved in Lean before us:** yes, in `facebookresearch/atlas-lean`, merged on 18 December 2026, for every limit of the first move. We found it after
  our proof was written.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | who wins | `research/lean/flow-candidates.md`, row Z, on the branch `work/4209-idea` | Antigravity |
| Proof | who wins and how, for every pile and every limit | `lean/LeanBoard/FibNim/Game.lean` | Antigravity |
| Attack | no gap; two small gaps in the tests, filled | `research/lean/fibonacci-nim-attack.md`, `lean/LeanBoard/FibNim/Attack.lean` | Claude |
| Definitions | the game, a winning first move, and the split | `lean/LeanBoard/Defs/FibonacciNim.lean` | Claude |
| Plans | "can force a win" means a winning plan; the split is the only one | `lean/LeanBoard/FibNim/Link.lean` | Claude |
| Second attack | no gap in the definitions and in `Link.lean`; eight more checks in Lean | `research/lean/fibonacci-nim-attack-2.md` | Antigravity |
| Search | the sources, and the earlier Lean proof | `research/lean/games-prior-art.md` | a subagent of Claude |
| Board | the statement, and the short proof around it | `Statements/FibonacciNim.lean`, `Proofs/FibonacciNim.lean` | Claude; the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `783fbfe6` | 2026-12-27, 15:01 | the proposal |
| `49ce097c` | 2026-12-27, 15:13 | the proof |
| `06495bef` | 2026-12-27, 15:17 | the attack, the definitions, the proof about plans and the statement |
| `9cc6177f` | 2026-12-27, 15:20 | the second attack |
| `c96e4e0c` | 2026-12-27, 15:34 | the search |

## What the facts around it show

| Fact | Shows |
|---|---|
| `canWin_iff_strategy` | the definition step by step and a winning plan mean the same |
| `split_unique` | a number has only one split without neighbours |
| `small_piles` | all games from 2 to 21 coins, played by a program: only 2, 3, 5, 8, 13 and 21 are lost |
| `two_good_moves` | from 17 coins exactly the first moves 1 and 4 win |
| `must_leave_something` | without the rule for the first move, every pile would be a win |
| `limit_is_last_move`, `total_differs` | the limit is twice the last move, and with the total the answer would be another one |
| `last_coin_loses_differs` | if whoever takes the last coin lost, 2 coins would be a win |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- The code of the eight extra checks of the second attack. The report describes them.
- No person has read the statement.
