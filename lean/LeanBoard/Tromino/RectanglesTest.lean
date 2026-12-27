import LeanBoard.Tromino.Rectangles

/-!
# Tests for the Deficient Rectangle Theorem (Ash and Golomb, 2004)

* Concrete failing exceptions (matching `research/lean/boards-prior-art.md`, 0-indexed):
  - `5 × 5` missing `(2, 1)` (1-indexed `(3, 2)`)
  - `5 × 8` missing `(2, 1)` (1-indexed `(3, 2)`)
  - `2 × 5` missing `(0, 2)` (1-indexed `(1, 3)`)
* Concrete working non-`2 ^ n` boards: `7 × 7`, `11 × 11`, `4 × 7`, `8 × 11`, `13 × 19`.
* Full `ash_golomb_iff` checks on `2 × 2` (true), `3 × 4` (false), `5 × 8` (false), `2 × 5` (false).
-/

namespace LeanBoard.Tromino.RectanglesTest

theorem fail_5x5 : ¬ ∃ T, IsTiling 5 5 (2, 1) T :=
  no_tiling_five_by_ge_two (by norm_num)

theorem fail_5x8 : ¬ ∃ T, IsTiling 5 8 (2, 1) T :=
  no_tiling_five_by_ge_two (by norm_num)

theorem fail_2x5 : ¬ ∃ T, IsTiling 2 5 (0, 2) T :=
  no_tiling_two_by_ge_three (by norm_num)

theorem ok_7x7 {hole : Square} (hh : hole ∈ rect 7 7) : ∃ T, IsTiling 7 7 hole T :=
  (ash_golomb_iff (by norm_num) (by norm_num)).2 (by decide) hole hh

theorem ok_11x11 {hole : Square} (hh : hole ∈ rect 11 11) : ∃ T, IsTiling 11 11 hole T :=
  (ash_golomb_iff (by norm_num) (by norm_num)).2 (by decide) hole hh

theorem ok_4x7 {hole : Square} (hh : hole ∈ rect 4 7) : ∃ T, IsTiling 4 7 hole T :=
  (ash_golomb_iff (by norm_num) (by norm_num)).2 (by decide) hole hh

theorem ok_8x11 {hole : Square} (hh : hole ∈ rect 8 11) : ∃ T, IsTiling 8 11 hole T :=
  (ash_golomb_iff (by norm_num) (by norm_num)).2 (by decide) hole hh

theorem ok_13x19 {hole : Square} (hh : hole ∈ rect 13 19) : ∃ T, IsTiling 13 19 hole T :=
  (ash_golomb_iff (by norm_num) (by norm_num)).2 (by decide) hole hh

theorem iff_2x2 : ∀ hole ∈ rect 2 2, ∃ T, IsTiling 2 2 hole T :=
  (ash_golomb_iff (by norm_num) (by norm_num)).2 (by decide)

theorem iff_not_3x4 : ¬ ∀ hole ∈ rect 3 4, ∃ T, IsTiling 3 4 hole T := fun h => by
  have := (ash_golomb_iff (m := 3) (n := 4) (by norm_num) (by norm_num)).1 h
  revert this; decide

theorem iff_not_5x8 : ¬ ∀ hole ∈ rect 5 8, ∃ T, IsTiling 5 8 hole T := fun h => by
  have := (ash_golomb_iff (m := 5) (n := 8) (by norm_num) (by norm_num)).1 h
  revert this; decide

theorem iff_not_2x5 : ¬ ∀ hole ∈ rect 2 5, ∃ T, IsTiling 2 5 hole T := fun h => by
  have := (ash_golomb_iff (m := 2) (n := 5) (by norm_num) (by norm_num)).1 h
  revert this; decide

end LeanBoard.Tromino.RectanglesTest
