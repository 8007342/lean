import Mathlib

namespace FermatRightTriangle

/-- A solution in nonzero integers gives one with `x` and `y` coprime and `|x|` no larger: divide by their gcd. -/
theorem exists_coprime {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ IsCoprime x' y' ∧ x'.natAbs ≤ x.natAbs ∧
      x' ^ 4 - y' ^ 4 = z' ^ 2 := by
  obtain ⟨g, a, b, hg, hab, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx)
  have hd : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hdvd : ((g : ℤ) ^ 2) ^ 2 ∣ z ^ 2 := ⟨a ^ 4 - b ^ 4, by rw [← h]; ring⟩
  obtain ⟨c, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hdvd
  refine ⟨a, b, c, ?_, ?_, ?_, Int.isCoprime_iff_gcd_eq_one.2 hab, ?_, ?_⟩
  · rintro rfl; simp at hx
  · rintro rfl; simp at hy
  · rintro rfl; simp at hz
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ hg
  · have : (g : ℤ) ^ 4 * (a ^ 4 - b ^ 4) = (g : ℤ) ^ 4 * c ^ 2 := by linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 4 hd) this

end FermatRightTriangle
