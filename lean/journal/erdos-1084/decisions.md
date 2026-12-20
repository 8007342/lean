# Decisions

Times are UTC on 2026-12-20. Planner span times are derived from its reported duration.

## 1. Plan (08:44)

**Chosen.** Point each unit-distance pair upwards, or to the right if it is level. Upward directions
lie in [0°, 180°), which splits into three 60° sectors. Two neighbours in one sector would be less
than 1 apart, so each point has at most three upward neighbours, and a top point has none. That gives
at most 3(n − 1) pairs. Sectors are read from the first coordinate, so no angles are needed.

| Lemma | Says | Guess |
|---|---|---|
| `SectorInner` | Two unit vectors in the same upper sector have inner product above 1/2 | medium |
| `DistOfInner` | Then their end points are less than 1 apart | easy |
| `CountByOrientation` | Pairs number at most the sum of the upward degrees | medium |
| `ExistsTop` | A nonempty finite set has a top point | easy |
| `FLe` | A bound for every admissible set bounds `f` | easy |

**Dropped on paper, never tried in Lean.**

- Six neighbours per point, then halve: needs double counting and a separate argument for strictness.
- Induction removing an extreme point: needs the same three-neighbour bound and more bookkeeping.
- Angles or `arccos`: more branch cases.
- Proving the supremum bounded: unnecessary, because `ciSup_le'` works in ℕ without it.

**Checked by the coordinator.** The assembly compiles without its own `sorry`, and the statement
equals the locked one.

## 2. Assignment

One prover per lemma, each seeing only its own file. The three "easy" lemmas go to the smallest model
(`haiku`) and the two "medium" ones to the middle model (`sonnet`). Limit: 12 compile attempts each.

## 3. Lemmas proved (08:45)

All five were proved at the first assignment. No lemma was changed, split or dropped.

| Lemma | Model | Seconds | Tokens | Compile attempts |
|---|---|---|---|---|
| `SectorInner` | Sonnet 5.5 | 45 | 43,626 | 2 |
| `DistOfInner` | Haiku 5.5 | 24 | 41,600 | 1 |
| `CountByOrientation` | Sonnet 5.5 | 26 | 42,530 | 3 |
| `ExistsTop` | Haiku 5.5 | 26 | 40,937 | 1 |
| `FLe` | Haiku 5.5 | 17 | 40,904 | 1 |

**Failed attempts inside lemmas.**

- `SectorInner`, middle sector: `nlinarith` could not get `b*d ≥ 3/4` from `b² ≥ 3/4` and `d² ≥ 3/4`.
  Arguing by contradiction, through `(b*d)²`, worked.
- `CountByOrientation`: an explicit argument was missing for `Finset.mem_sym2_iff`, and the swapped case
  needed a `show` before rewriting.

## 4. Check

`scripts/check_proofs.lua`: kernel-checked, six files replayed, standard axioms only.

## What this run shows, and what it does not

- Planning took 97 seconds and the provers 45 seconds side by side. One after another, the provers
  would have taken 138 seconds.
- The agents used 265,403 tokens in total. The coordinating session's own tokens, and the time spent
  porting the statement, are **not** counted.
- It is one run of one easy theorem, with no single-agent run to compare with. It does not show that the
  split is faster or cheaper.
- Each prover used about 41,000 tokens even for a short proof, so most of the cost looks like fixed
  overhead per agent. Splitting small lemmas further would probably cost more.
- Nobody has reviewed the Lean statement yet.
- Times are derived from each agent's reported duration and its file's last change, so they are accurate
  to a few seconds.
- Provers were requested by tier (`haiku`, `sonnet`), and the planner ran on the session's own model.
  The exact versions written here are the current ones for those tiers, not read back from the agents.
