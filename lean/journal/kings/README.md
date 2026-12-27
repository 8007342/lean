# Kings of a league: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `kings`.

- **Known before starting:** yes. H. G. Landau, 1953; D. L. Silverman and J. W. Moon, 1961 and 1962; the word "king" from S. B. Maurer, 1980. We could not
  open these papers, and know them from Moon's book of 1968 and later papers.
- **Proved in Lean before us:** yes, all four parts and “never exactly two”, in `google-deepmind/formal-papers` (PaperLib). We read it at commit `a83cc06`, of 24 December 2026.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | a king, and two kings if no team won every game | `research/lean/flow-candidates.md`, row AA, on the branch `work/4209-idea` | Antigravity |
| Search | the known theorem says three kings; PaperLib has it all | `research/lean/games-prior-art.md`, section 3 | a subagent of Claude |
| Proof | most wins makes a king; the next king; three kings | `lean/LeanBoard/Kings/Tournament.lean` | Antigravity |
| Attack | no gap in the proof | `research/lean/kings-attack.md`, `lean/LeanBoard/Kings/Attack.lean` | Claude |
| Definitions | a league, a king, a champion, the number of wins | `lean/LeanBoard/Defs/Kings.lean` | Claude |
| Champion | a champion is the only king; never exactly two kings | `lean/LeanBoard/Kings/Link.lean` | Claude |
| Attack | no gap in the definitions, `Link.lean` and `Attack.lean` | `research/lean/kings-attack-2.md` | Antigravity |
| Board | the statement, and the short proof around it | `Statements/Kings.lean`, `Proofs/Kings.lean` | Claude; the cards and the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `783fbfe6` | 2026-12-27, 15:01 | the proposal |
| `c96e4e0c` | 2026-12-27, 15:34 | the search |
| `fe4c8c63` | 2026-12-27, 15:50 | the proof |
| `50b6e994` | 2026-12-27, 16:03 | the attack, the definitions, the part on champions and the statement |

## What the facts around it show

| Fact | Shows |
|---|---|
| `three_exactly` | a league of four teams with exactly three kings, so "at least three" cannot be made better |
| `king_with_few_wins` | a king with one win, in a league where another team has two |
| `win_no_king` | a team with one win that is no king, so the number of wins does not decide |
| `one_exactly`, `two_teams` | leagues with one king |
| `not_exactly_two` | no finite league has exactly two kings |
| `draw_breaks`, `no_teams`, `infinite_breaks` | without each of the three conditions there need not be a king |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
