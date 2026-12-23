import LeanBoard.Defs.NavierStokes

open MeasureTheory

namespace NavierStokes

/-- One constant `C` works for every `C¹` field `u` with compact support in space:
`∫ |u|⁶ ≤ C (∫ |Du|²)³`. The size of `Du x` is its operator norm. -/
theorem sobolev_six : ∃ C : ℝ, ∀ u : Space 3 → Space 3, ContDiff ℝ 1 u → HasCompactSupport u →
    ∫ x, ‖u x‖ ^ 6 ≤ C * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ 3 := by
  refine ⟨(eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Space 3)) (2 : NNReal) : ℝ) ^ 6,
    fun u hu hc => ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (Space 3)) hu hc
    (p := 2) (p' := 6) (by norm_num) (by simp [Space]) (by simp [Space]; norm_num)
  have h1 : MemLp u ((6 : NNReal) : ENNReal) volume :=
    hu.continuous.memLp_of_hasCompactSupport hc
  have h2 : MemLp (fderiv ℝ u) ((2 : NNReal) : ENNReal) volume :=
    (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  rw [h1.eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
    h2.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)] at h
  generalize eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Space 3)) (2 : NNReal) = K at *
  have e6 : ((6 : NNReal) : ENNReal).toReal = (6 : ℕ) := by simp
  have e2 : ((2 : NNReal) : ENNReal).toReal = (2 : ℕ) := by simp
  simp only [e6, e2, Real.rpow_natCast] at h
  have hA : 0 ≤ ∫ x, ‖u x‖ ^ 6 := by positivity
  have hB : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by positivity
  generalize (∫ x, ‖u x‖ ^ 6) = A at *
  generalize (∫ x, ‖fderiv ℝ u x‖ ^ 2) = B at *
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h6 := pow_le_pow_left₀ (by positivity) h 6
  rw [mul_pow, Real.rpow_inv_natCast_pow hA (by norm_num)] at h6
  have hb : (B ^ ((2 : ℕ) : ℝ)⁻¹) ^ 6 = B ^ 3 := by
    rw [show 6 = 2 * 3 from rfl, pow_mul, Real.rpow_inv_natCast_pow hB (by norm_num)]
  rwa [hb] at h6

end NavierStokes
