import LeanBoard.Defs.NavierStokes

/-!
# Ladyzhenskaya's inequality in the plane

Apply Mathlib's Sobolev inequality to `|u|²`, whose derivative is at most `2 |u| |Du|`, then Cauchy–Schwarz.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NavierStokes

/-- One constant `C` works for every `C¹` field `u` with compact support in the plane:
`∫ |u|⁴ ≤ C (∫ |u|²) (∫ |Du|²)`. The size of `Du x` is its operator norm. -/
theorem ladyzhenskaya : ∃ C : ℝ, ∀ u : Space 2 → Space 2, ContDiff ℝ 1 u → HasCompactSupport u →
    ∫ x, ‖u x‖ ^ 4 ≤ C * (∫ x, ‖u x‖ ^ 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  let K : ℝ≥0 := lintegralPowLePowLIntegralFDerivConst (volume : Measure (Space 2)) 2
  refine ⟨4 * K, fun u hu hc => ?_⟩
  let f : Space 2 → ℝ := fun x => ‖u x‖ ^ 2
  have hf : ContDiff ℝ 1 f := hu.norm_sq ℝ
  have hfc : HasCompactSupport f := hc.comp_left (g := fun y => ‖y‖ ^ 2) (by simp)
  have hDu : Continuous fun x => fderiv ℝ u x := hu.continuous_fderiv (by simp)
  have hDc : HasCompactSupport fun x => fderiv ℝ u x := hc.fderiv ℝ
  have hbd : ∀ x, ‖fderiv ℝ f x‖ₑ ≤ 2 * (‖u x‖ₑ * ‖fderiv ℝ u x‖ₑ) := by
    intro x
    have h := ((hu.differentiable (by simp)) x).hasFDerivAt.norm_sq
    have h2 : ‖fderiv ℝ f x‖ ≤ 2 * (‖u x‖ * ‖fderiv ℝ u x‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      have e : fderiv ℝ f x w = 2 * inner ℝ (u x) (fderiv ℝ u x w) := by
        rw [show f = fun x => ‖u x‖ ^ 2 from rfl, h.fderiv]; simp
      rw [e, norm_mul]
      have a := norm_inner_le_norm (𝕜 := ℝ) (u x) (fderiv ℝ u x w)
      have b := (fderiv ℝ u x).le_opNorm w
      have := mul_le_mul_of_nonneg_left b (norm_nonneg (u x))
      simp only [Real.norm_ofNat]
      nlinarith
    have := ENNReal.ofReal_le_ofReal h2
    rwa [ofReal_norm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, ofReal_norm, ENNReal.ofReal_ofNat] at this
  have sob := lintegral_pow_le_pow_lintegral_fderiv (volume : Measure (Space 2)) hf hfc
    (p := 2) (by simpa using Real.HolderConjugate.two_two)
  have holder : (∫⁻ x, ‖u x‖ₑ * ‖fderiv ℝ u x‖ₑ) ^ 2 ≤
      (∫⁻ x, ‖u x‖ₑ ^ 2) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ 2 := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hu.continuous.eNorm.aemeasurable hDu.eNorm.aemeasurable
    have h' := pow_le_pow_left h 2
    simp only [Pi.mul_apply, mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h'
    simpa using h'
  have main : ∫⁻ x, ‖u x‖ₑ ^ 4 ≤
      4 * K * (∫⁻ x, ‖u x‖ₑ ^ 2) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ 2 := by
    calc ∫⁻ x, ‖u x‖ₑ ^ 4 = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
          congr 1; ext x
          have : ‖f x‖ₑ = ‖u x‖ₑ ^ 2 := by simp [f]
          rw [this]; norm_cast; rw [← pow_mul]
      _ ≤ K * (∫⁻ x, ‖fderiv ℝ f x‖ₑ) ^ (2 : ℝ) := sob
      _ ≤ K * (∫⁻ x, 2 * (‖u x‖ₑ * ‖fderiv ℝ u x‖ₑ)) ^ (2 : ℝ) := by
          gcongr with x; exact hbd x
      _ = 4 * K * (∫⁻ x, ‖u x‖ₑ * ‖fderiv ℝ u x‖ₑ) ^ 2 := by
          rw [lintegral_const_mul' _ _ (by simp)]
          norm_cast; rw [mul_pow]; push_cast; ring
      _ ≤ _ := by rw [mul_assoc (4 * (K : ℝ≥0∞))]; gcongr
  have conv : ∀ {G : Type} [NormedAddCommGroup G] (g : Space 2 → G) (k : ℕ), k ≠ 0 → Continuous g →
      HasCompactSupport g → ∫⁻ x, ‖g x‖ₑ ^ k = ENNReal.ofReal (∫ x, ‖g x‖ ^ k) := by
    intro G _ g k hk hg hgc
    rw [ofReal_integral_eq_lintegral_ofReal]
    · congr 1; ext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · exact (hg.norm.pow k).integrable_of_hasCompactSupport
        (hgc.comp_left (g := fun y => ‖y‖ ^ k) (by simp [hk]))
    · exact Filter.Eventually.of_forall fun x => by positivity
  rw [conv u 4 (by norm_num) hu.continuous hc, conv u 2 (by norm_num) hu.continuous hc,
    conv _ 2 (by norm_num) hDu hDc] at main
  have i1 : 0 ≤ ∫ x, ‖u x‖ ^ 2 := integral_nonneg fun x => by positivity
  have i2 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun x => by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
  simpa using main

end NavierStokes
