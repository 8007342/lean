# Peg solitaire: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `peg-solitaire`.

- **Known before starting:** yes. The argument with colours is in papers by George Bell (arXiv 1608.01609 and 0903.3696), who credits a book by John Beasley. We did
  not open the book. The 16 first holes of the French board are listed in the French Wikipedia, without a proof. We found no text with the full answers.
- **Proved in a prover before us:** we found no proof for these two boards on 27 December 2026. `shad0wtime/verified-math-results` treats other boards, in Lean. We could not search inside all files of
  GitHub, nor in the Palomar registry.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | the case that the middle is empty at the start, with a sketch of the known proof | `research/lean/next-candidates.md`, section AH | Antigravity |
| Search | none found for these boards; its own program solved all 125 and all 64 allowed pairs | `research/lean/lamps-bricks-pegs-prior-art.md`, section AH | a subagent of Claude |
| Definitions and statement | both boards, one jump, and the answer for every first empty hole | `lean/LeanBoard/Defs/PegSolitaire.lean`, `Statements/PegSolitaire.lean` | Claude |
| What is impossible | the product of the signs never changes | `lean/LeanBoard/Solitaire/Invariant.lean` | Claude |
| What is possible | a program that replays a game, and why it is right; turned boards | `lean/LeanBoard/Solitaire/Replay.lean` | Claude |
| The games | 21 on the English board, 10 on the French one | `lean/LeanBoard/Solitaire/Games.lean` | found by a program of ours, checked by Lean |
| Attack | sound; its own program replayed all 1,001 jumps | `research/lean/solitaire-attack.md` | Antigravity |
| Board | the entry, the cards and the page | | a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `7a2292fd` | 2026-12-27, 17:27 | the proposal |
| `ffa7974e` | 2026-12-27, 17:50 | the definitions, the statement, the proof and the tests |
| `617b3c9f` | 2026-12-27, 17:56 | the search |

## What the facts around it show

| Fact | Shows |
|---|---|
| `holes`, `rows` | the boards have 33 and 37 holes, in the right shape |
| `refused` | the program refuses jumps that break a rule: diagonal, onto a peg, over an empty hole, off the board, or to the next hole |
| `one_left_out` | a written game without its last jump does not end with one peg |
| `diagonal_breaks`, `staying_breaks` | the rules matter: with other rules the signs would change |
| `one_less` | every jump takes away exactly one peg, so a game has 31 jumps or 35 |
| `colours` | with the middle empty, the numbers of pegs are 10, 11, 11 and 12, 12, 12 |
| `sixteen`, `english_every` | on the French board 16 first holes work, and on the English one all of them do |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- The program that found the 31 games. It is not in the repository.
- No person has read the statement.
