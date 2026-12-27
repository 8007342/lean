import Mathlib.Analysis.Convex.Between
import LeanBoard.Orchard.Cube
import LeanBoard.Orchard.Test

/-!
# Hostile tests for the hidden squares in the orchard

* `blocked_iff_between`: hidden means what a reader expects: some tree lies strictly between the eye and this tree, on
  the straight line.
* `front_tree`: on the line to every tree there is a first tree, and that one can be seen.
* `axis_not_counted`: the definition says that a tree on an axis is never hidden. In a real orchard with trees on the
  axes, `(0, 5)` would be behind `(0, 1)`. The theorem speaks of trees with both coordinates above 0 only.
* `axes_do_not_matter`: trees on the axes could not hide any other tree. So nothing changes if they are there.
* `nearest_two_square`: the square at `(14, 20)` and its mirror picture are the nearest hidden squares with two trees
  along each side, also by the straight distance. `no_hidden_two_square_before_14_20` compares the sum `x + y` only.
* `size_zero`, `size_one`: for `k = 0` the claim is empty; for `k = 1` it is the tree `(2, 2)`.
-/

open Finset

namespace LeanBoard.Orchard.Attack

/-- **Hidden means: a tree strictly between.** -/
theorem blocked_iff_between {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : BlockedFromOrigin x y ↔
    ∃ a b : ℕ, Sbtw ℝ (0 : ℝ × ℝ) (a, b) (x, y) := by
  rw [blocked_iff_exists_ratio hx hy]
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  constructor
  · rintro ⟨t, h0, h1, a, b, ha, hb⟩
    refine ⟨a, b, ⟨t, ⟨h0.le, h1.le⟩, ?_⟩, ?_, ?_⟩
    · simp [AffineMap.lineMap_apply, ha, hb]
    · intro h
      have : (a : ℝ) = 0 := congrArg Prod.fst h
      nlinarith
    · intro h
      have : (a : ℝ) = x := congrArg Prod.fst h
      nlinarith
  · rintro ⟨a, b, ⟨t, ⟨h0, h1⟩, ht⟩, hne0, hne1⟩
    have ha : t * x = a := by simpa [AffineMap.lineMap_apply] using congrArg Prod.fst ht
    have hb : t * y = b := by simpa [AffineMap.lineMap_apply] using congrArg Prod.snd ht
    refine ⟨t, lt_of_le_of_ne h0 fun h => hne0 ?_, lt_of_le_of_ne h1 fun h => hne1 ?_, a, b, ha.symm, hb.symm⟩
    · rw [← ha, ← hb, ← h]
      simp
    · rw [← ha, ← hb, h]
      simp

/-- On the line to a tree there is a first tree, and that one can be seen. -/
theorem front_tree {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : ∃ a b : ℕ, 0 < a ∧ a ≤ x ∧ 0 < b ∧ b ≤ y ∧ a * y = b * x ∧
    ¬ BlockedFromOrigin a b := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have ha := Nat.div_pos (Nat.gcd_le_left y hx) hg
  have hb := Nat.div_pos (Nat.gcd_le_right x hy) hg
  refine ⟨x / x.gcd y, y / x.gcd y, ha, Nat.div_le_self _ _, hb, Nat.div_le_self _ _, ?_, ?_⟩
  · calc x / x.gcd y * y = x / x.gcd y * (y / x.gcd y * x.gcd y) := by rw [h2]
      _ = y / x.gcd y * (x / x.gcd y * x.gcd y) := by ring
      _ = y / x.gcd y * x := by rw [h1]
  · rw [blocked_iff_one_lt_gcd ha hb, Nat.gcd_div (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y), Nat.div_self hg]
    exact lt_irrefl 1

/-- The definition calls no tree on an axis hidden. -/
theorem axis_not_counted (y : ℕ) : ¬ BlockedFromOrigin 0 y ∧ ¬ BlockedFromOrigin y 0 := by
  constructor
  · rintro ⟨a, b, -, h, -⟩
    omega
  · rintro ⟨a, b, -, -, -, h, -⟩
    omega

/-- A tree on an axis is never on the line to a tree inside. -/
theorem axes_do_not_matter {x y a b : ℕ} (hx : 0 < x) (hy : 0 < y) (h : a * y = b * x) : a = 0 ↔ b = 0 := by
  constructor
  · rintro rfl
    simpa [hx.ne'] using h
  · rintro rfl
    simpa [hy.ne'] using h

/-- **The nearest hidden square with two trees along each side**, by the straight distance of its first corner:
`14² + 20² = 596`. Every other one is farther, except the mirror picture. -/
theorem nearest_two_square {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : x ^ 2 + y ^ 2 ≤ 14 ^ 2 + 20 ^ 2)
    (h : ∀ i < 2, ∀ j < 2, BlockedFromOrigin (x + i) (y + j)) : (x = 14 ∧ y = 20) ∨ (x = 20 ∧ y = 14) := by
  have g : ∀ i < 2, ∀ j < 2, 1 < Nat.gcd (x + i) (y + j) := fun i hi j hj =>
    (blocked_iff_one_lt_gcd (by omega) (by omega)).1 (h i hi j hj)
  have check : ∀ a ∈ Ico 1 25, ∀ b ∈ Ico 1 25, 1 < Nat.gcd a b → 1 < Nat.gcd a (b + 1) → 1 < Nat.gcd (a + 1) b →
      1 < Nat.gcd (a + 1) (b + 1) → (a = 14 ∧ b = 20) ∨ (a = 20 ∧ b = 14) := by
    decide
  exact check x (mem_Ico.2 ⟨hx, by nlinarith⟩) y (mem_Ico.2 ⟨hy, by nlinarith⟩) (g 0 (by simp) 0 (by simp))
    (g 0 (by simp) 1 (by simp)) (g 1 (by simp) 0 (by simp)) (g 1 (by simp) 1 (by simp))

/-- For `k = 0` there is nothing to hide: every place will do. -/
theorem size_zero (x y : ℕ) : ∀ i < 0, ∀ j < 0, BlockedFromOrigin (x + i) (y + j) := fun _ h => absurd h (by simp)

/-- For `k = 1`: the tree `(2, 2)` is behind `(1, 1)`. -/
theorem size_one : BlockedFromOrigin 2 2 := ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

/-- The bound of `hidden_square_with_bound` for `k = 2` is 210. -/
theorem bound_two : ∏ n ∈ range (2 ^ 2), Nat.nth Nat.Prime n = 210 := by
  simp [prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven]

end LeanBoard.Orchard.Attack
