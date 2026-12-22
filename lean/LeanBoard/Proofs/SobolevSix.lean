import LeanBoard.Defs.NavierStokes

/-!
# Sobolev's inequality in space

Mathlib's Gagliardo–Nirenberg–Sobolev inequality with exponents 2 and 6 in dimension 3, written with integrals.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NavierStokes

/-- One constant `C` works for every `C¹` field `u` with compact support in space:
`∫ |u|⁶ ≤ C (∫ |Du|²)³`. The size of `Du x` is its operator norm. -/
theorem sobolev_six : ∃ C : ℝ, ∀ u : Space 3 → Space 3, ContDiff ℝ 1 u → HasCompactSupport u →
    ∫ x, ‖u x‖ ^ 6 ≤ C * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ 3 := by
  let K : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Space 3)) 2
  refine ⟨K ^ 6, fun u hu hc => ?_⟩
  have sob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (Space 3)) hu hc
    (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)
  have mu : MemLp u 6 := hu.continuous.memLp_of_hasCompactSupport hc
  have mD : MemLp (fderiv ℝ u) 2 := (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have a0 : 0 ≤ ∫ x, ‖u x‖ ^ 6 := integral_nonneg fun x => by positivity
  have b0 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun x => by positivity
  have eu : eLpNorm u 6 = ENNReal.ofReal ((∫ x, ‖u x‖ ^ 6) ^ (6 : ℝ)⁻¹) := by
    rw [mu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  have eD : eLpNorm (fderiv ℝ u) 2 = ENNReal.ofReal ((∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ (2 : ℝ)⁻¹) := by
    rw [mD.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  have main : (∫ x, ‖u x‖ ^ 6) ^ (6 : ℝ)⁻¹ ≤ K * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ (2 : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    rw [← eu, ← eD]
    exact_mod_cast sob
  have h6 := pow_le_pow_left₀ (by positivity) main 6
  have p1 : ((∫ x, ‖u x‖ ^ 6) ^ (6 : ℝ)⁻¹) ^ 6 = ∫ x, ‖u x‖ ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul a0]; norm_num
  have p2 : ((∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ (2 : ℝ)⁻¹) ^ 6 = (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul b0, ← Real.rpow_natCast]; norm_num
  rwa [p1, mul_pow, p2] at h6

end NavierStokes
