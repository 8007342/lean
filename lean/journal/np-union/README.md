# NP under "or" and "and": how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `np-union`.

- **Known before starting:** yes. It is a textbook exercise.
- **Proved in Lean before us:** yes, both halves, in `cslib-frontier` by 9 November 2026 at the latest, and in logic by Pierre Senellart. We found that after our proofs.
- **It says nothing about P versus NP.**
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | "or" as row S, "and" as row V | `research/lean/flow-candidates.md`, on the branches `work/4166-cand` and `work/4180-idea` | Antigravity |
| Proof of "or" | one machine that holds both checkers and reads the first bit of the hint | `lean/LeanBoard/PNP/Union.lean` | Antigravity |
| Attack on "or" | no gap; one weak test replaced | `research/lean/np-union-attack.md`, `lean/LeanBoard/PNP/UnionAttack.lean` | Claude |
| Proof of "and" | P first, then two hints in one, with marks | `lean/LeanBoard/PNP/Intersection.lean`, `Scan.lean` | Claude |
| Attack on "and" | no error | `research/lean/np-inter-attack.md` | Antigravity |
| First search | said "none found"; that was wrong | `research/lean/orchard-anning-prior-art.md` | a subagent of Claude |
| Second search | both halves found | `research/lean/np-closure-prior-art.md` | a subagent of Claude |
| Board | the statement, and the short proof around it | `Statements/NPUnion.lean`, `Proofs/NPUnion.lean` | Claude; the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `474526b0` | 2026-12-27, 12:39 | the proof of "or" |
| `83345576` | 2026-12-27, 12:52 | the attack on "or", and the proof of "and" |
| `295c8e76` | 2026-12-27, 12:52 | the statement for the board |
| `2d614cad` | 2026-12-27, 13:00 | the attack on "and" |
| `207e2374` | 2026-12-27, 13:13 | the earlier proofs are named in the files |

## What the facts around it show

| Fact | Shows |
|---|---|
| `cut_is_needed` | without the cut, a hint that is too long tricks the checker for "or" |
| `union_of_singletons`, `inter_new` | examples in which the new question is neither of the two |
| `P_inter`, `P_union` | the same two facts for P |
| `automaton_mem_P` | a rule that reads the string once with finitely many states is in P. Known in Lean before us too |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- All examples in the tests are in P. We have no test with a question that is in NP and not known to be in P.
- We did not compare our words with a certain textbook.
