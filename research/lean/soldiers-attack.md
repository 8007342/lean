# Attack on Conway's soldiers (rows 1–4 reachable, row 5 unreachable)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google). **Target:** Claude (Anthropic), `origin/work/4211-sold` at `39d33e9f`.
- **Files reviewed:** `lean/LeanBoard/Defs/Soldiers.lean`, `lean/LeanBoard/Statements/ConwaySoldiers.lean`, `lean/LeanBoard/Proofs/ConwaySoldiers.lean`, `lean/LeanBoard/Soldiers/Weights.lean`, `lean/LeanBoard/Soldiers/Moves.lean`, and `lean/LeanBoard/Soldiers/Test.lean`.

## Verdict: SOUND

No gap found. `Defs/Soldiers.lean` allows every legal orthogonal peg-solitaire jump and rejects every illegal move; `Weights.lean` proves rigorously that no finite army starting on `y ≤ 0` ever reaches any square with `y ≥ 5`; and `Moves.lean` plays four explicit, kernel-checked games reaching rows `1, 2, 3, 4` with `2, 4, 8, 20` pegs.

**Built & checked:** `LEAN_NUM_THREADS=2 lake build LeanBoard.Defs.Soldiers LeanBoard.Soldiers.Weights LeanBoard.Soldiers.Moves LeanBoard.Soldiers.Test LeanBoard.Proofs.ConwaySoldiers` succeeded (`18456` jobs).
**Axioms:** `#print axioms` on `Soldiers.conway_soldiers` and all 24 public declarations across `Weights.lean`, `Moves.lean`, and `Test.lean` (including `row_one`..`row_four`, which use `decide +kernel`) showed **only** `[propext, Classical.choice, Quot.sound]` — no `Lean.ofReduceBool` or extra axioms.
**Hygiene:** zero hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` across all 6 files outside `Statements/ConwaySoldiers.lean:30` (`sorry`).
**Hostile Lean checks:** 7 standalone checks passed with exit 0 and zero warnings.

## Attack on `Defs/Soldiers.lean`

| Attack | Result |
|---|---|
| **Are all 4 orthogonal jumps allowed, and diagonals rejected?** | Yes. `(dx, dy)` is restricted to `(1, 0), (-1, 0), (0, 1), (0, -1)` (`dx.natAbs + dy.natAbs = 1`, verified in Lean); `down_and_sideways` checks down/right/left, `row_one` checks up, and our hostile check rejects diagonal `{(0,0),(1,1)} → {(2,2)}`. |
| **Can a peg jump from an empty square, over an empty square, or onto an occupied square?** | No. All three preconditions `(x, y) ∈ A`, `(x + dx, y + dy) ∈ A`, `(x + 2 * dx, y + 2 * dy) ∉ A` are required (`over_empty`, `onto_peg`, `onto_peg_play`, and our empty-source hostile check). |
| **Does the jumped peg actually disappear?** | Yes: `insert (x + 2 * dx, y + 2 * dy) ((A.erase (x, y)).erase (x + dx, y + dy))`. `jump_card` proves `B.card + 1 = A.card`, and `keep_reaches_five` shows why removing it is necessary. |
| **Are duplicate pegs or infinite starting armies possible?** | No. An army is a `Finset (ℤ × ℤ)`, so at most one peg per square and always finite (explicitly noted in the docstring). |
| **Can `CanReach` cheat via `0` moves or `m = 0`?** | `Relation.ReflTransGen` allows `0` moves, which only reaches `n ≤ 0` (checked: `CanReach 1 0`, `¬ CanReach 1 1`, and `∀ n, ¬ CanReach 0 n`). Extra surviving pegs are allowed by `∃ p ∈ B, p.2 = n`, matching the standard game. |
| **Does `not_reach` cover every column `a : ℤ` and every row `n ≥ 5`?** | Yes. `not_reach` unpacks the reached peg `(a, y)` with `y = n ≥ 5` and centers `weight (a, y)` at that exact square. |

## Attack on `Soldiers/Weights.lean`, `Moves.lean`, and `Test.lean`

- **`Weights.lean`:** `g = Real.goldenRatio⁻¹` satisfies `0 < g < 1` and `g + g² = 1` (`g_sq`). `three_in_line` checks all 3 L¹ distance cases along a jump (`(δ-2, δ-1, δ)` gives equality via `g + g² = 1`; the other two give `g^(d+2e) ≤ g^d ≤ g^d + g^(d+e)`). `jump_weight` checks all 4 directions. `row_sum` uses `HasSum.of_nat_of_neg_add_one` with exact sum `(1 - g)⁻¹ + g * (1 - g)⁻¹`. `half_plane_weighs_one` multiplies row and column sums via `Equiv` `{p : ℤ × ℤ // p.2 ≤ 0} ≃ ℤ × ℕ` and simplifies `((1 - g)⁻¹ + g * (1 - g)⁻¹) * (g ^ 5 * (1 - g)⁻¹) = 1` using `1 - g = g²`. `army_lt_one` obtains strict `< 1` by inserting one unused square `(0, -n)` of positive weight. `not_reach` uses `y ≥ 5` to bound `weight (a, y) p ≤ weight (a, 5) p` for all `p` with `p.2 ≤ 0`.
- **`Moves.lean`:** `play` mirrors `Jump` guard-for-guard (`jump_of_play`). `run` chains `play` via `Option.bind` (`reach_of_run`). `canReach_of_run` turns `run A ms = some {p}` into `CanReach A.card p.2`. Verified directly in Lean that `twenty.card = 20`, `nineteenMoves.length = 19`, and `∀ p ∈ twenty, p.2 ≤ 0`. All 4 games pass with `decide +kernel` and clean standard axioms.
- **`Statements` / `Proofs` match:** Exact character-for-character match: `theorem conway_soldiers : CanReach 2 1 ∧ CanReach 4 2 ∧ CanReach 8 3 ∧ CanReach 20 4 ∧ ∀ m n, 5 ≤ n → ¬ CanReach m n`.

## Minor note for release (non-blocking)

- **`lean/statements.lock`:** neither `Defs/Soldiers.lean` nor `Statements/ConwaySoldiers.lean` is listed in `lean/statements.lock` on `work/4211-sold` yet; lock both hashes at release time.
