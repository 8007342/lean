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
