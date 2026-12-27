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
