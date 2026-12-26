# Sperner's lemma: how the proof came about

Written after the run, on 2026-12-26, from `plan/sperner.md` and the git history. The times are those of the commits (UTC): they say when
a part was recorded, not how long it took.

- **Known before starting:** the lemma is Emanuel Sperner's, 1928, and its proof by counting doors is in textbooks. The version for
  the standard simplex was proved in Lean 4 elsewhere on 2026-12-02 (`Solpin-manai/sperner-lean`). Ours is for a simplex with any corners. It
  follows from that version by a change of coordinates, so it is not a new theorem. In our search we found no formal proof of this form for
  arbitrary triangulations; that does not show that there is none.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

| Part | Says | File in `lean/LeanBoard/Sperner/` | Who |
|---|---|---|---|
| Search and drafts | what exists elsewhere, and three candidate statements, A, B and C | `plan/sperner.md` | Claude |
| Steps | the way from B to C in seven steps, C1 to C7 | `plan/sperner.md`, section 6 | Codex |
| B | the counting step, without geometry | `Parity.lean` | Big Pickle, in OpenCode |
| C6 | the faces on one facet triangulate that facet | `Facet.lean` | a subagent of Claude |
| C4, C5 | a side lies in at most two cells, and in exactly one only on the boundary | `Incidence.lean` | a subagent of Claude |
| C1 to C3, C7 | faces with all colours, the colour rule on a facet, the induction | `Simplex.lean` | a subagent of Claude |
| Tests | small cases counted by hand; our colour rule is the usual one | `SimplexTest.lean` | a subagent of Claude |

Claude checked B, and Codex checked its edge cases. Big Pickle also found the bound that a face has at most n + 1 vertices.

## When

| Commit | Recorded | What |
|---|---|---|
| `27487cb` | 2026-12-26, 20:49 | B proved, its statement as drafted |
| `a0aa25c` | 2026-12-26, 21:17 | C6 |
| `88f5b3c` | 2026-12-26, 21:21 | C4 and C5 |
| `66d6874` | 2026-12-26, 21:22 | C, as drafted: `sperner_simplex` |
| `e2027b4` | 2026-12-26, 21:26 | the tests |

The board entry came afterwards. Its trusted statement is C word for word. So C was written down before its proof, but its
fingerprint was recorded only after the proof.

## Audit

Antigravity, another AI agent, audited the statement and the proof before the board entry (`research/lean/sperner-audit.md`): it found them sound,
with no hidden assumption, and gives a counterexample for each hypothesis that is left out. An audit by Codex was also asked for; it
had not come back when this was written. No person has read the statement yet.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
