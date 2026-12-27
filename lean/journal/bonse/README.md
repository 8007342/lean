# 30 is the last number of its kind: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `bonse`.

- **Known before starting:** yes. S. Schatunowsky had the fact about 30 in 1893, P. Wolfskehl in 1901. The inequality is by H. Bonse, 1907.
- **Proved in Lean before us:** both halves, in `facebookresearch/atlas-lean`, dated 5 October and 22 November 2026; found after the page was made. Also a stronger inequality for large primes, `cube_le_primorial` in `thatnealpatel/proofs`, public by 21 October 2026. We found it
  after our proof was written.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | Bonse's inequality, with a sketch of the pigeonhole proof | `research/lean/flow-candidates.md`, row W, on the branch `work/4188-idea` | Antigravity |
| Proof | the inequality in two ways, and the number 30 from it | `lean/LeanBoard/Bonse/Inequality.lean` | Claude |
| Tests | the small cases, the list up to 30, the number 60 | `lean/LeanBoard/Bonse/Test.lean` | Claude |
| Attack | no gap; the number 0 has the property too. It read the files and did not run Lean | [`bonse-attack.md`](../../../research/lean/bonse-attack.md) | Codex, by OpenAI |
| Search | the sources, and the stronger inequality in Lean | `research/lean/bars-polynomial-prior-art.md` | a subagent of Claude |
| Board | the statement and the short proof around it | `Statements/Bonse.lean`, `Proofs/Bonse.lean` | Claude; the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `c13d7ddd` | 2026-12-27, 13:14 | the proposal |
| `8a864962` | 2026-12-27, 13:39 | both proofs, the tests and the statement |
| `dbad00b6` | 2026-12-27, 13:46 | the case 0, found by Codex |
| `7b105e4c` | 2026-12-27, 14:20 | the search |
| `1a5cf4be` | 2026-12-27, 14:26 | the sources and the earlier Lean proof, named in the statement file |

## What the facts around it show

| Fact | Shows |
|---|---|
| `fails_one`, `fails_two`, `fails_three` | the inequality is false for `n = 1, 2, 3`, so "from 4 on" is needed |
| `holds_four`, `holds_five` | both sides for `n = 4` and `n = 5`, computed and not taken from the theorem |
| `all_of_the_kind` | the positive numbers with the property are 1, 2, 3, 4, 6, 8, 12, 18, 24, 30 |
| `zero_of_the_kind` | 0 has it too, for an empty reason |
| `sixty_fails` | 60 has the same prime factors as 30, and 49 spoils it |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- We could not open the papers of Schatunowsky, Wolfskehl and Bonse.
