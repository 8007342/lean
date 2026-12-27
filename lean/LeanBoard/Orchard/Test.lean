import LeanBoard.Orchard.Hidden

/-!
# Tests for Euclid's orchard hidden squares

1. **Positive `2 × 2` witness at `(14, 20)`:** every point in `{14, 15} × {20, 21}` is blocked
   from the origin, with explicit closer trees `(7, 10)`, `(2, 3)`, `(3, 4)`, and `(5, 7)`.
2. **Minimality of `(14, 20)`:** no positive `2 × 2` square with `x + y < 34` is completely hidden.
3. **Visible-square failure:** the `2 × 2` square at `(1, 1)` fails (in fact `(1, 1)` is visible),
   every tree `(1, y)` in the first column is visible, and every tree `(x, x + 1)` just above the
   main diagonal is visible.
-/

namespace LeanBoard.Orchard.Test

/-- The `2 × 2` square starting at `(14, 20)` is completely hidden from the origin, with
explicit blockers `(7, 10)`, `(2, 3)`, `(3, 4)`, and `(5, 7)`. -/
theorem hidden_square_two_at_14_20 :
    ∀ i < 2, ∀ j < 2, BlockedFromOrigin (14 + i) (20 + j) := by
  intro i hi j hj
  interval_cases i <;> interval_cases j
  · exact ⟨7, 10, by omega, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨2, 3, by omega, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨3, 4, by omega, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨5, 7, by omega, by omega, by omega, by omega, by norm_num⟩

/-- `(14, 20)` (and its mirror `(20, 14)`) achieves the minimum possible coordinate sum `x + y = 34`
among all completely hidden `2 × 2` squares in the positive quadrant. -/
theorem no_hidden_two_square_before_14_20 :
    ∀ x y : ℕ, 0 < x → 0 < y → x + y < 34 →
      ¬(∀ i < 2, ∀ j < 2, BlockedFromOrigin (x + i) (y + j)) := by
  intro x y hx hy hsum hblock
  have h00 : 1 < Nat.gcd x y := (blocked_iff_one_lt_gcd hx hy).mp (hblock 0 (by omega) 0 (by omega))
  have h01 : 1 < Nat.gcd x (y + 1) :=
    (blocked_iff_one_lt_gcd hx (by omega)).mp (hblock 0 (by omega) 1 (by omega))
  have h10 : 1 < Nat.gcd (x + 1) y :=
    (blocked_iff_one_lt_gcd (by omega) hy).mp (hblock 1 (by omega) 0 (by omega))
  have h11 : 1 < Nat.gcd (x + 1) (y + 1) :=
    (blocked_iff_one_lt_gcd (by omega) (by omega)).mp (hblock 1 (by omega) 1 (by omega))
  have check : ∀ a ∈ Finset.Ico 1 34, ∀ b ∈ Finset.Ico 1 (34 - a),
      ¬(1 < Nat.gcd a b ∧ 1 < Nat.gcd a (b + 1) ∧ 1 < Nat.gcd (a + 1) b ∧ 1 < Nat.gcd (a + 1) (b + 1)) := by
    decide
  exact check x (Finset.mem_Ico.mpr ⟨hx, by omega⟩) y (Finset.mem_Ico.mpr ⟨hy, by omega⟩)
    ⟨h00, h01, h10, h11⟩

/-- Every tree `(1, y)` in the first column is visible from the origin. -/
theorem first_column_visible {y : ℕ} (hy : 0 < y) : ¬BlockedFromOrigin 1 y := by
  rw [blocked_iff_one_lt_gcd (by omega) hy]
  simp

/-- The tree `(1, 1)` is visible from the origin. -/
theorem origin_neighbor_visible : ¬BlockedFromOrigin 1 1 :=
  first_column_visible (by omega)

/-- A concrete visible-square failure: the `2 × 2` square at `(1, 1)` is not hidden. -/
theorem visible_square_fails_at_one :
    ¬(∀ i < 2, ∀ j < 2, BlockedFromOrigin (1 + i) (1 + j)) := fun h =>
  origin_neighbor_visible (h 0 (by omega) 0 (by omega))

/-- Every tree `(x, x + 1)` just above the main diagonal is visible (`gcd(x, x + 1) = 1`). -/
theorem superdiagonal_visible {x : ℕ} (hx : 0 < x) : ¬BlockedFromOrigin x (x + 1) := by
  rw [blocked_iff_one_lt_gcd hx (by omega)]
  have : Nat.gcd x (x + 1) = 1 := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).gcd_eq_one
  omega

/-- No `k × k` square touching the diagonal `(x, x)` with `k ≥ 2` can be completely hidden,
because its upper neighbor `(x, x + 1)` is visible. -/
theorem no_hidden_square_on_diagonal {x k : ℕ} (hx : 0 < x) (hk : 2 ≤ k) :
    ¬(∀ i < k, ∀ j < k, BlockedFromOrigin (x + i) (x + j)) := fun h =>
  superdiagonal_visible hx (h 0 (by omega) 1 (by omega))

end LeanBoard.Orchard.Test
