# Attack on Knight's Tours (`Glue.lean`, `Large.lean`, `Tour.lean`, `Test.lean`, `Defs`/`Statements`)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google). **Target:** Claude (Anthropic), `origin/work/4239-nrel` at `72754255`.
- **Files reviewed:** `lean/LeanBoard/Defs/KnightTour.lean`, `lean/LeanBoard/Statements/KnightTour.lean`, `lean/LeanBoard/Proofs/KnightTour.lean`, `lean/LeanBoard/Knight/Tour.lean`, `lean/LeanBoard/Knight/Test.lean`, `lean/LeanBoard/Knight/Glue.lean`, and `lean/LeanBoard/Knight/Large.lean`.

## Verdict: SOUND

No gap found. `glue_lists`, `glue_border`, `Covers` (`count`-based uniqueness & bounds), the 18 base tours, the `+5` / `+6` strong-induction coverage of all boards `m, n ≥ 5`, `no_closed_tour`, `ends_even`, `more_even`, and the `Statements`/`Proofs` match are all sound.

**Built & checked:** `LEAN_NUM_THREADS=2 lake build LeanBoard.Defs.KnightTour LeanBoard.Knight.Tour LeanBoard.Knight.Test LeanBoard.Knight.Glue LeanBoard.Knight.Large LeanBoard.Proofs.KnightTour` succeeded (`18458` jobs, zero errors; only standard `module` import notices).
**Axioms:** `#print axioms` on all 44 public declarations across `Defs`, `Proofs`, `Tour`, `Test`, `Glue`, and `Large` showed **only** subsets of `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero `Lean.ofReduceBool`:
- `KnightTour.knight_tour`, `no_closed_tour`, `ends_even`, `more_even`, `glue_lists`, `glue_border`, `Closed.swap`, `Open.swap`, `Closed.glue`, `Open.glue`, `closed_of_even`, `open_of_odd`, `closed_tour_iff`: `[propext, Classical.choice, Quot.sound]`
- All **18 base tours** (`closed_six_{five..nine}`, `closed_eight_{five,seven,eight,nine}`, `closed_ten_{five,seven,nine}`, `open_five_{five,seven,nine}`, `open_seven_{seven,nine}`, `open_nine_nine`): `[propext, Quot.sound]` only
- `closed_six`, `open_five`, `Test.{wrong_move,square_twice,square_left_out,off_the_board}`, `Closed.isClosedTour`, `Open.isTour`: `[propext]` only
- `Test.{five_not_closed,one_square,empty_board,no_tour_three,moves}`: `[propext, Classical.choice, Quot.sound]`

**Hygiene:** zero hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `csimp`, `Decidable.decide`, or `Lean.ofReduceBool` across all 7 files outside `lean/LeanBoard/Statements/KnightTour.lean:33` (`sorry`).
**Hostile Lean checks:** standalone verification script `_check_knight_attack.lean` passed with exit `0` (`ALL HOSTILE CHECKS PASSED`; deleted after run).

## What we attacked

| Attack | Result |
|---|---|
| **`glue_lists` (`Glue.lean:105`)** | Sound. Given `Has T x y` (`[x, y] <:+: T ∨ [y, x] <:+: T`), `main` splits `T = l₁ ++ x :: y :: l₂` and replaces the single step `x → y` with `x :: (M ++ y :: l₂)` (using `M.reverse` when `[y, x] <:+: T`). Preserves `Perm (T ++ M)` (exact multiplicities), `IsChain KnightMove` (`glue_forward`), `head?`, `getLast?`, every edge of `M`, and every edge of `T` except `(x, y)`/`(y, x)` (`infix_split`, checked for both `l₁ = []` and `l₁ = a :: l`). Does not need disjointness itself — `Covers.append` enforces disjointness via `shift p`. |
| **Border step (`glue_border`, `Glue.lean:251`)** | Sound. Left board `m × p` (`p ≥ 5`) drops `(1, p - 2) ↔ (3, p - 1)`; right board `m × q` (`q ≥ 5`) is shifted by `shift p` (`(r, c) ↦ (r, p + c)`), starting at `(0, p)` and ending at `(2, p + 1)`. Both splice edges are exact knight moves: `(1, p - 2) → (0, p)` (`|Δr|=1, |Δc|=2`) and `(3, p - 1) → (2, p + 1)` (`|Δr|=1, |Δc|=2`). Right board's seam `(1, q - 2) ↔ (3, q - 1)` sits inside `M` (not touching `(0, 0)`) and shifts to `(1, p + q - 2) ↔ (3, p + q - 1)`. Left board's bottom seam `(m - 2, 1) ↔ (m - 1, 3)` is disjoint from the removed seam because `p ≥ 5` gives `p - 2 ≥ 3 > 1` and `p - 1 ≥ 4 > 3`. Hostile check verified `closed_six_five.glue closed_six_five : Closed 6 10` (smallest allowed `p = q = 5`) and rejected a wrong splice `(1, 3) → shift 5 (0, 1)`. |
| **`count` & `Covers` (`Glue.lean:143`, `Tour.lean:64`)** | Sound. `Covers m n L` asserts `∀ s ∈ L, s.1 < m ∧ s.2 < n` and `∀ r < m, ∀ c < n, L.count (r, c) = 1`. Together with `Covers.perm` (using `List.Perm.count_eq`) and `Covers.append` (using `shift_injective` and `c < p` split), every glued list covers every square of `m × (p + q)` once with no duplicates, gaps, or out-of-bounds entries. Verified `tour_length` (`L.length = m * n`), `tour_nodup`, and hostile checks that `Covers 2 2` rejects duplicate and missing squares. |
| **18 base tours (`Large.lean:24–166`)** | All 18 verified in-kernel (`decide +kernel`, axioms `[propext, Quot.sound]` only): **12 closed** — `(6,5), (6,6), (6,7), (6,8), (6,9), (8,5), (8,7), (8,8), (8,9), (10,5), (10,7), (10,9)` — and **6 open** — `(5,5), (5,7), (5,9), (7,7), (7,9), (9,9)`. Missing even-row entries `(8,6)`, `(10,6)`, `(10,8)` come from `.swap` on `closed_six_eight`, `closed_six_rows 10`, and `closed_eight_rows 10`. |
| **Induction coverage (`Large.lean:170–249`)** | Sound, no gaps for `m ≥ 5, n ≥ 5`. `closed_rows` covers all `n ≥ 5` from `{5,6,7,8,9}` by gluing `m × 5` (`n - 5 ≥ 5`). `closed_even_rows` covers all even `m ≥ 6` from `{6,8,10}` by gluing `6 × n` (`m - 6 ≥ 6`). `closed_of_even` uses `Even (m * n) → Even m ∨ Even n` and `.swap`. `open_rows` covers all odd `n ≥ 5` from `{5,7,9}` by gluing `(closed_six_rows m hm).swap` (`m × 6`, `n - 6 ≥ 5`). `open_of_odd` covers all odd `m, n ≥ 5`. Hostile Lean checks instantiated `closed_tour_iff` on `5×6`, `5×8`, `6×6`, `6×9`, `9×10`, `10×10`, `13×14`, `16×17`, and `13×15` (no closed tour, open tour exists). |
| **Definitions & `Tour.lean` / `Test.lean`** | Sound. `KnightMove` checks `|Δr|=1 ∧ |Δc|=2 ∨ |Δr|=2 ∧ |Δc|=1`; `IsClosedTour` requires `head?`, `getLast?`, and wrap-around `KnightMove last first` (so `[]` on `0 × 0` and `[(0, 0)]` on `1 × 1` are not closed tours). `sign_move`, `sign_chain`, `no_closed_tour`, `ends_even`, and `more_even` all check out cleanly. All 9 tests in `Knight/Test.lean` pass with standard axioms. |
| **Exact `Statements` / `Proofs` match** | Verified in Lean via explicit type-checking `example ... := KnightTour.knight_tour` matching `Statements/KnightTour.lean` character-for-character. |

## Minor notes for release (non-blocking)

- **`Statements/KnightTour.lean` vs. `Large.lean`:** at `72754255`, `Statements/KnightTour.lean` still holds the earlier statement (saying *"We do not prove [Schwenk] here"*), while `Large.lean` already proves `closed_tour_iff` for all `m, n ≥ 5` (matching Claude's note that `work/4240-kall` may update the statement).
- **`lean/statements.lock`:** neither `Defs/KnightTour.lean` nor `Statements/KnightTour.lean` is listed in `lean/statements.lock` at `72754255` yet; lock both hashes at release time.

## Second attack: Schwenk's full theorem (`origin/work/4240-kall` at `d928597b`)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google). **Target:** Claude (Anthropic), `origin/work/4240-kall` at `d928597b`.
- **New/updated files reviewed:** `lean/LeanBoard/Statements/KnightTour.lean`, `lean/LeanBoard/Proofs/KnightTour.lean`, `lean/LeanBoard/Knight/Cycle.lean`, and `lean/LeanBoard/Knight/All.lean`.

### Verdict: SOUND

No gap found. `no_closed_of_certificate` is completely rigorous (including negative weights in `y`), `no_closed_three_eight` and its `weightEight` certificate pass both Lean kernel replay and independent Lua verification, `Three.add_four` / `three_even` / `closed_iff` / `closed_swap` cover every `1 ≤ m ≤ n` exactly, and `Statements`/`Proofs` match character-for-character.

**Built & checked:** `LEAN_NUM_THREADS=2 lake build LeanBoard.Knight.Cycle LeanBoard.Knight.All LeanBoard.Proofs.KnightTour` succeeded (`18460` jobs, zero errors; only standard `module` import notices).
**Axioms:** `#print axioms` on all 17 new/updated public declarations showed **only** subsets of `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero `Lean.ofReduceBool`:
- `KnightTour.knight_tour`, `exists_walk`, `two_le_cross`, `no_closed_of_certificate`, `no_closed_one`, `no_closed_two`, `no_closed_four`, `no_closed_three_four`, `no_closed_three_six`, `no_closed_three_eight`, `Three.add_four`, `three_even`, `closed_iff`, `closed_swap`: `[propext, Classical.choice, Quot.sound]`
- `three_ten`, `three_twelve`: `[propext, Quot.sound]`
- `Three.isClosedTour`: `[propext]`

**Hygiene:** zero hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `csimp`, `Decidable.decide`, or `Lean.ofReduceBool` across the 4 updated files outside `lean/LeanBoard/Statements/KnightTour.lean:47` (`sorry`).
**Hostile Lean checks:** `_check_knight_attack2.lean` passed with exit `0` (`ALL SCHWENK CHECKS PASSED`; deleted after run).

### What we attacked (part 2)

| Attack | Result |
|---|---|
| **`no_closed_of_certificate` (`Cycle.lean:143`)** | Sound, even with **negative weights** in `y`. `exists_walk` turns any closed tour into a periodic walk `p : ℕ → ℕ × ℕ` with period `N = L.length > 0`, visiting every board square and preserving `∑ g (p i) = ∑_{board} g s` (`w.sum`). For each set `S` with both an inside and outside board square, `two_le_cross` writes `cross = 2 u - (f (p i) - f (p (i+1)))`; the difference telescopes via `w.sum_next`, and `∑ u ≥ 1` because if `u = 0` everywhere the walk could never leave `S` (`w.forall_of_lt` + `w.period_mul`), contradicting `w.all`. Summing `hmove` over `i ∈ range N` gives `2 * sets.length ≤ ∑ (y (p i) + y (p (i+1))) = 2 * ∑_{board} y s`, contradicting `hsum`. |
| **`no_closed_one`, `no_closed_two`, `no_closed_four` (`Cycle.lean:169–245`)** | Sound. `1 × n`: no knight move possible between row-0 squares. `2 × n` (`n ≥ 2`): `hmove` checks all four `(r, r', Δc)` cases and `sum_ite_eq'` works whether `(1, 2)` is on the board (`sum = 1 < 2`) or not (`sum = 0 < 2`). `4 × n` (`n ≥ 2`): `outer` (`+1` on rows `0, 3`, `-1` on rows `1, 2`) satisfies `outer (p i) + outer (p (i+1)) ≤ 0` and sums to `0`, forcing alternation; combined with `sign_move` this makes `sign * outer` constant, contradicted by `(0, 0)` vs `(0, 1)`. |
| **`no_closed_three_four`, `no_closed_three_six`, `no_closed_three_eight` (`Cycle.lean:254–275`)** | Sound. All three check `hin`, `hout`, `hmove`, and `hsum` via `decide +kernel` (standard axioms only). Verified independently in Lean that `∑ s ∈ range 3 ×ˢ range 8, weightEight s = 6 < 7`, and independently in Lua that all 7 sets of `3 × 8` are proper and nonempty on `3 × 8` and every knight-move edge satisfies `cross ≤ w(u) + w(v)` (`max (cross - rhs) = 0`). |
| **Independent Lua exhaustive search** | Exhaustive backtracking (Warnsdorff-ordered with exact safe dead-end pruning, fixing start `(0, 0)` and symmetry-breaking the 2 corner moves) confirmed: **`3×4`: none** (24 nodes), **`3×6`: none** (129 nodes), **`3×8`: none** (7,439 nodes), **`4×4`: none** (227 nodes), **`4×5`: none** (1,784 nodes), **`3×10`: exists** (14,528 nodes). |
| **`Three.add_four`, `tourTen`, `tourTwelve`, `three_even` (`All.lean:21–78`)** | Sound. `strip` (`3 × 4` open tour from `(1, 0)` to `(2, 0)` containing `(2, 2) ↔ (0, 3)`) is shifted right by `n ≥ 5` and spliced into `(2, n - 2) ↔ (0, n - 1)` via `glue_lists`: `(2, n - 2) → (1, n)` (`|Δr|=1, |Δc|=2`) and `(0, n - 1) → (2, n)` (`|Δr|=2, |Δc|=1`). Endpoints `a, b` and wrap-around move `b → a` are preserved, and the new right seam `(2, n + 2) ↔ (0, n + 3)` is inherited from `strip`. Strong induction from `three_ten` and `three_twelve` covers every even `n ≥ 10`. |
| **`closed_iff`, `closed_swap` (`All.lean:80–116`)** | Sound. Checked every `1 ≤ m ≤ n` boundary case in Lean (`(1,1), (1,2), (2,2), (2,4), (3,3), (3,4), (3,6), (3,8), (4,4), (4,6), (4,10), (5,5)` all `False`; `(3,10), (3,12), (3,14), (3,16), (5,6)` all `True`) and `closed_swap` on `(10,3), (4,3), (6,3), (8,3)`. |
| **Exact `Statements` / `Proofs` match** | Verified in Lean via `example ... := KnightTour.knight_tour` matching `Statements/KnightTour.lean` character-for-character (Schwenk's full `iff`, plus open tours for `5 ≤ m, 5 ≤ n`, plus `ends_even` for odd `m * n`). |

### Minor note for release (non-blocking)

- **`lean/statements.lock`:** lock the updated `lean/LeanBoard/Statements/KnightTour.lean` and `lean/LeanBoard/Defs/KnightTour.lean` hashes at release time.
