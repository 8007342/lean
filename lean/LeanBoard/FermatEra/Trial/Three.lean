import LeanBoard.FermatEra.Trial.OddPrime

/-!
# Trial 1, target 5: the exponent 3, as far as the books reach

**Not a proof of the exponent 3.** Proved: the first case (`flt_three_case_one`, in `OddPrime.lean`); the factorisation
`x³ + y³ = (x + y)(x² − xy + y²)`; a common measure of the two factors measures `3y²`; and the second factor is a
number of the form `p² + 3q²` up to the factor 4, `4(x² − xy + y²) = (2x − y)² + 3y²`. Euler (1770) continues: a cube
of the form `p² + 3q²` with `p`, `q` prime to one another has `p = a³ − 9ab²`, `q = 3a²b − 3b³`, which he obtained by
computing with `p + q√−3` as if its factorisation were unique. Neither that ring nor the theory of the forms `p² + 3q²`
(Fermat claimed it, Euler proved it later) is in the era library, nor is "a product of two numbers prime to one
another that is a cube has cube factors" (the library has it for squares only, `coprime_mul_eq_sq`).
-/

namespace LeanBoard.FermatEra.Trial

theorem cube_add_factor (x y : ℤ) : x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) := by ring

/-- `S_1 = x² − xy + y²` is the second factor. -/
theorem oddSum_one (x y : ℤ) : oddSum x y 1 = x ^ 2 - x * y + y ^ 2 := by
  rw [oddSum_succ, oddSum_zero]
  ring

/-- A common measure of `x + y` and `x² − xy + y²` measures `3y²`. -/
theorem common_dvd_cube_factors {x y q : ℤ} (h1 : q ∣ x + y) (h2 : q ∣ x ^ 2 - x * y + y ^ 2) : q ∣ 3 * y ^ 2 := by
  have h := common_dvd_factors 1 h1 (by rw [oddSum_one]; exact h2)
  rw [show oddCount 1 = 3 from rfl] at h
  exact h

/-- The second factor and the form `p² + 3q²`. -/
theorem four_mul_second_factor (x y : ℤ) : 4 * (x ^ 2 - x * y + y ^ 2) = (2 * x - y) ^ 2 + 3 * y ^ 2 := by ring

end LeanBoard.FermatEra.Trial
