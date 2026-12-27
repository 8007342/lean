# Dominoes and missing squares: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `dominoes`.

- **Known before starting:** in part. For two missing squares it is a theorem of R. Gomory, published in 1973. We know it from Wikipedia. For three it
  follows in a few lines from a theorem on paths by Itai, Papadimitriou and Szwarcfiter, 1982. We found no text that says it for three.
- **Proved in a prover before us:** two missing squares, in Lean, in `miolini/xerj-math-formalizations` (11 December 2026), and for 8 by 8 in
  `TuriMath/gomory-theorem`. That the numbers of dark and light squares must be equal: in Isabelle (2008) and in Lean. The theorem on paths: in Lean, in
  `zzyzek/GridHam2D-Lean` (21 October 2026). We could not search inside all files of GitHub, nor in the Palomar registry.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | two missing squares, as a backup | `research/lean/next-candidates.md`, section AI | Antigravity |
| Search | two exist in Lean; one statement for at most three, and a short proof with two new rows | `research/lean/domino-prior-art.md` | a subagent of Claude |
| Two new rows, and the way back | the argument of the search, in Lean | `lean/LeanBoard/Gomory/Tiling.lean`, `Main.lean` | Antigravity |
| The small boards | 65 boards with their coverings, and none is forgotten | `lean/LeanBoard/Gomory/Bases.lean` | Antigravity |
| Definitions and statement | words for readers, and that they say the same | `lean/LeanBoard/Defs/Dominoes.lean`, `Statements/Dominoes.lean` | Claude |
| Four missing squares | on every board with an even number of squares, except 2 by 2 | `lean/LeanBoard/Gomory/Link.lean` | Claude |
| Attack | it stands; a second program looked at all boards with sides from 2 to 6 | `research/lean/domino-attack.md` | Claude |
| Board | the entry, the cards and the page | | a subagent of Claude |

**The attack is not independent in one point.** The argument with two new rows came from Claude, and Claude attacked the proof. The attack did not read the
65 coverings one by one. Lean goes through them.

| Commit | Recorded | What |
|---|---|---|
| `7a2292fd` | 2026-12-27, 17:27 | the proposal |
| `f19a5c72` | 2026-12-27, 18:13 | the search, with the short proof |
| `f27e5dd3` | 2026-12-27, 18:36 | the proof for at most three missing squares, and the tests |
| `1fb08fb4` | 2026-12-27, 18:38 | the statement for readers, four missing squares, and the attack |

## What the facts around it show

| Fact | Shows |
|---|---|
| `mutilated_8x8_fail` | the chessboard without two opposite corners cannot be covered |
| `ok_8x8_two`, `ok_5x9_three`, `ok_9x9_three` | boards larger than the 65 small ones, with two or three missing squares, can be covered |
| `four_missing_fail_2x3`, `four_missing_fail_4x4` | four missing squares can spoil it, although the numbers are equal |
| `one_by_four_fail` | with a single row, two missing squares can spoil it already |
| `hostile_not_domino_diag`, `hostile_not_domino_gap` | two squares at a slant, or with a gap between them, are no domino |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- The program that found the 65 coverings, and the program of the attack.
- No person has read the statement.
