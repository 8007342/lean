# Attack 2 on "bars on a board" (set-based definition and colouring proof)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google). **Target:** Claude (Anthropic), `origin/work/4202-bpair` at `cfa31bdc`.
- **Files reviewed:** `lean/LeanBoard/Defs/BarTiling.lean`, `lean/LeanBoard/Statements/BarTiling.lean`, `lean/LeanBoard/Proofs/BarTiling.lean`, `lean/LeanBoard/Bars/Colours.lean`, `lean/LeanBoard/Bars/Attack.lean`, and the 1-line wrap in `lean/LeanBoard/Bars/Tiling.lean`.

## Verdict: SOUND

No gap found. The set-based definition `BarTiling.CanTile` prevents gaps, overlaps (even outside the board), sticking out, non-bar shapes, and stray bars on empty boards (`k ≥ 1`). The colouring proof `dvd_of_tileable_by_colours` is fully independent of the roots-of-unity proof and agrees with `bar_tiling` for every `k ≥ 1`.

**Built & checked:** `LEAN_NUM_THREADS=2 lake build LeanBoard.Defs.BarTiling LeanBoard.Bars.Colours LeanBoard.Bars.Attack LeanBoard.Proofs.BarTiling` succeeded (`18456` jobs).
**Axioms:** `#print axioms` on `BarTiling.bar_tiling`, all 8 public declarations in `Colours.lean`, and all 8 tests in `Attack.lean` showed only `[propext, Classical.choice, Quot.sound]` (with `empty_board` on `[propext, Quot.sound]`).
**Hygiene:** zero hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` across all reviewed files outside `Statements/BarTiling.lean:31` (`sorry`).
**Hostile Lean checks:** 8 standalone checks passed with exit 0 and zero warnings.

## Attack on `Defs/BarTiling.lean`

| Attack | Result |
|---|---|
| **Gap (uncovered square)** | Rejected by `∀ r < a, ∀ c < b, ∃! B, B ∈ T ∧ (r, c) ∈ B`. |
| **Overlap (inside or outside the board)** | Rejected. Uniqueness (`∃!`) forbids two distinct sets in `T` sharing any board square, and `hin` confines every square of every bar in `T` to the board — so distinct bars in `T` are disjoint everywhere (verified in Lean). |
| **Sticking out** | Rejected by `∀ B ∈ T, ∀ p ∈ B, p.1 < a ∧ p.2 < b` (also tested in `Attack.sticks_out` and `Attack.too_long`). |
| **`k = 0`** | `IsBar 0 B ↔ B = ∅` (verified in Lean), so `CanTile a b 0 ↔ a = 0 ∨ b = 0` and `¬ CanTile 1 1 0`. Note: on an empty board with `k = 0`, both `T = ∅` and `T = {∅}` technically satisfy `CanTile` since `∅` is an empty bar with no cells to stick out — harmless because `a = 0 ∨ b = 0` is already the intended truth value. |
| **`k = 1`** | `flat 1 r c = upright 1 r c = {(r, c)}` (`Attack.one_square`), so there is only one set representation per `1 × 1` bar, and `CanTile a b 1` holds for all `a, b`. |
| **Stray bar on empty board (`a = 0`, `k ≥ 1`)** | Impossible: every `k`-bar (`k ≥ 1`) contains `(r, c)`, which violates `p.1 < 0`. Verified in Lean that only `T = ∅` satisfies the predicate. |
| **Non-bar shapes (e.g. L-tromino)** | Rejected: `IsBar 3 {(0,0),(0,1),(1,0)}` is false (verified in Lean). |
| **Infinite `T` / duplicate bars** | `T` is a `Set` so duplicates cannot exist; for `k ≥ 1`, `T` is automatically finite via injection of each bar to one of its board squares (verified in Lean). |
| **Exact `Statements` / `Proofs` match** | Yes, character-for-character: `theorem bar_tiling (a b k : ℕ) : CanTile a b k ↔ k ∣ a ∨ k ∣ b`. |

## Attack on `Bars/Colours.lean` and `Bars/Attack.lean`

- **`canTile_iff`:** Handles both `k = 0` and `k = 1` cleanly via `name : Finset (ℕ × ℕ) → Bar k` choosing one canonical `Bar k` constructor per cell set. Both directions checked line by line.
- **`one_of_each`:** `(i + k - m % k) % k` avoids natural-number underflow because `m % k < k` (`Nat.mod_lt m hk`), and `Nat.ModEq.add_left_cancel'` proves uniqueness among `Finset.range k`.
- **`colour_count`:** Matches `colourCount` via `Finset.sum_product` and `Finset.sum_biUnion`, applying `one_of_each` to both horizontal and vertical bars.
- **`cut_strips`:** The stripped count `a * (b / k) + b % k * (a / k)` is independent of colour `i < k`, so `Nat.add_left_cancel` transfers equal frequency directly to the remainder corner `(a % k) × (b % k)`.
- **`corner`:** For `0 < s ≤ t < k`, `t - 1 < k - 1` (since `t < k`). Every row `r < s` has `r + (t - 1 - r) = t - 1` with `0 ≤ t - 1 - r < t` (since `r < s ≤ t`), so colour `t - 1` appears at least once per row. Colour `k - 1` appears at most once per row (subset of a `k`-long run) and zero times in row `0` (since `c < t < k` gives `0 + c < k - 1`). Strictly less: `colourCount k s t (k - 1) < colourCount k s t (t - 1)`.
- **`dvd_of_tileable_by_colours`:** Uses no complex numbers or roots of unity; symmetry `colourCount_comm` handles `s > t`. Matches `bar_tiling` for all `k ≥ 1`.
- **`Bars/Attack.lean`:** Verified `mixed` (3×2 board with `2 ∣ 2` and `2 ∤ 3`), `sticks_out`, `overlap`, `too_long`, `one_square`, `empty_board`, `area_is_not_enough`, and `colours_six` (`colourCount 4 6 6 1 = 10 ∧ colourCount 4 6 6 3 = 8`).

## Minor note for release (non-blocking)

- **`lean/statements.lock`:** neither `Defs/BarTiling.lean` nor `Statements/BarTiling.lean` is listed in `lean/statements.lock` on `work/4202-bpair` yet; lock both hashes at release time.
