# Hidden squares in the orchard: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `hidden-orchard-squares`.

- **Known before starting:** yes. It follows from the Chinese remainder theorem. It is theorem 5.29 in a textbook by Tom Apostol of 1976, as a later paper says.
- **Proved in Lean before us:** none found on 27 December 2026. This includes atlas-lean and formal-papers, searched by content (`research/lean/atlas-paperlib-check.md`).
  Who had it first on paper is not settled by our search.
- **What we added to the statement's proof:** a bound for the place, hidden cubes, and the nearest square of four.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | the square, and the example at `(14, 20)` | `research/lean/flow-candidates.md`, row R, on the branch `work/4166-cand` | Antigravity |
| Proof | a prime for every tree, then the Chinese remainder theorem | `lean/LeanBoard/Orchard/Hidden.lean` | Antigravity |
| Tests | the four trees in front | `lean/LeanBoard/Orchard/Test.lean` | Antigravity |
| Attack | no gap; “hidden” means what a reader expects | `research/lean/orchard-attack.md`, `lean/LeanBoard/Orchard/Attack.lean` | Claude |
| More | a bound, cubes, squares beyond every distance | `lean/LeanBoard/Orchard/Cube.lean` | Claude |
| Search | none found in Lean; where the mathematics is written | `research/lean/orchard-anning-prior-art.md` | a subagent of Claude |
| Board | the statement, and the short proof around it | `Statements/HiddenOrchardSquares.lean`, `Proofs/HiddenOrchardSquares.lean` | Claude; the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `c2af29ad` | 2026-12-27, 12:10 | the proof |
| `ec3cff2f` | 2026-12-27, 12:13 | the attack, the cubes and the bound |
| `ebd27347` | 2026-12-27, 12:13 | the statement for the board |
| `6f8d43eb` | 2026-12-27, 12:23 | the search |

## What the facts around it show

| Fact | Shows |
|---|---|
| `blocked_iff_between` | hidden means: another tree stands strictly between you and this one |
| `front_tree` | on the line to every tree there is one that you can see |
| `nearest_two_square` | no hidden square of four is nearer than `(14, 20)` and `(20, 14)` |
| `hidden_square_with_bound` | the place is at most the product of the first `k²` primes; for `k = 2` that is 210 |
| `exists_hidden_cube` | the same in every number of directions |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- We did not open Apostol's book, the paper of Herzog and Stewart, or the book of Hardy and Wright.
- That about 61 of 100 trees can be seen is not proved here.
