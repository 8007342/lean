import Mathlib

open Complex

namespace ZetaZeros

/-- On the line `Re s = 2`, zeta stays away from 0. -/
theorem one_third_le_norm_zeta {s : ℂ} (hs : s.re = 2) : 1 / 3 ≤ ‖riemannZeta s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s := by
    have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs1)
    simpa using this
  have hreal : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    simpa [add_assoc, one_add_one_eq_two] using h
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsum.tsum_eq_zero_add]
  have tail : ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    refine tsum_of_norm_bounded hreal fun n => le_of_eq ?_
    have hp : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have e : (((n + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 1 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hp, hs, Real.rpow_two]
  have hpi : Real.pi ^ 2 / 6 - 1 ≤ 2 / 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h0 : (1 : ℂ) / (((0 : ℕ) : ℂ) + 1) ^ s = 1 := by simp
  rw [h0]
  have := norm_sub_le_norm_add (1 : ℂ) (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s)
  rw [norm_one] at this
  linarith

end ZetaZeros
