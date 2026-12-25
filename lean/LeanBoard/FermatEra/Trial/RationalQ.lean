import LeanBoard.FermatEra.Library.Books

/-! Trial 1, target 1, the form with Mathlib's `ℚ`: rational and integer solutions are the same question. -/

namespace LeanBoard.FermatEra.Trial

theorem rat_iff_int (n : ℕ) :
    (∃ x y z : ℚ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n) ↔
      (∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n) := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    refine ⟨x.num * y.den * z.den, y.num * x.den * z.den, z.num * x.den * y.den, ?_, ?_, ?_, ?_⟩
    · simp [hx, hy, hz]
    · simp [hx, hy, hz]
    · simp [hx, hy, hz]
    · have key : ((x.num * y.den * z.den : ℤ) : ℚ) ^ n + ((y.num * x.den * z.den : ℤ) : ℚ) ^ n
          = ((z.num * x.den * y.den : ℤ) : ℚ) ^ n := by
        have e1 : ((x.num * y.den * z.den : ℤ) : ℚ) = x * (x.den * y.den * z.den) := by
          rw [show x * (x.den * y.den * z.den : ℚ) = (x * x.den) * (y.den * z.den) by ring, Rat.mul_den_eq_num]
          push_cast; ring
        have e2 : ((y.num * x.den * z.den : ℤ) : ℚ) = y * (x.den * y.den * z.den) := by
          rw [show y * (x.den * y.den * z.den : ℚ) = (y * y.den) * (x.den * z.den) by ring, Rat.mul_den_eq_num]
          push_cast; ring
        have e3 : ((z.num * x.den * y.den : ℤ) : ℚ) = z * (x.den * y.den * z.den) := by
          rw [show z * (x.den * y.den * z.den : ℚ) = (z * z.den) * (x.den * y.den) by ring, Rat.mul_den_eq_num]
          push_cast; ring
        rw [e1, e2, e3, mul_pow (x : ℚ), mul_pow y, mul_pow z, ← add_mul, h]
      exact_mod_cast key
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    exact ⟨x, y, z, by exact_mod_cast hx, by exact_mod_cast hy, by exact_mod_cast hz, by exact_mod_cast h⟩

end LeanBoard.FermatEra.Trial
