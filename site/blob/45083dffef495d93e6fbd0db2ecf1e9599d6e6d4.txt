import LeanBoard.Defs.NavierStokes

open MeasureTheory

namespace NavierStokes

/-- For a continuous `g` with compact support, the `L^n` seminorm to the power `n` is `∫ |g|ⁿ`. -/
lemma eLpNorm_pow_eq_ofReal {F : Type*} [NormedAddCommGroup F] {g : Space 3 → F}
    (hg : Continuous g) (hs : HasCompactSupport g) (n : ℕ) (hn : n ≠ 0) :
    eLpNorm g ((n : NNReal) : ENNReal) volume ^ n = ENNReal.ofReal (∫ x, ‖g x‖ ^ n) := by
  have hi : Integrable (fun x => ‖g x‖ ^ n) :=
    (hg.norm.pow n).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun y => ‖y‖ ^ n) (by simp [hn]))
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := g) (p := (n : NNReal))
    (by exact_mod_cast hn) hg.aestronglyMeasurable
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => by positivity)]
  simp only [NNReal.coe_natCast, ENNReal.rpow_natCast] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- One constant `C` works for every `C¹` field `u` with compact support in space:
`∫ |u|⁶ ≤ C (∫ |Du|²)³`. The size of `Du x` is its operator norm. -/
theorem sobolev_six : ∃ C : ℝ, ∀ u : Space 3 → Space 3, ContDiff ℝ 1 u → HasCompactSupport u →
    ∫ x, ‖u x‖ ^ 6 ≤ C * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ 3 := by
  let K : NNReal := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Space 3)) ((2 : ℕ) : NNReal)
  refine ⟨(K : ℝ) ^ 6, fun u hu hs => ?_⟩
  have h : eLpNorm u (((6 : ℕ) : NNReal) : ENNReal) volume ≤
      K * eLpNorm (fderiv ℝ u) (((2 : ℕ) : NNReal) : ENNReal) volume :=
    eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hu hs (by norm_num)
      (by simp [Space]) (by simp [Space]; norm_num)
  have h6 := pow_le_pow_left' h 6
  have h2 := eLpNorm_pow_eq_ofReal (hu.continuous_fderiv one_ne_zero) (hs.fderiv ℝ) 2 two_ne_zero
  have hB : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun x => by positivity
  rw [eLpNorm_pow_eq_ofReal hu.continuous hs 6 (by norm_num), mul_pow,
    show 6 = 2 * 3 from rfl, pow_mul (eLpNorm _ _ _), h2, ← ENNReal.ofReal_pow hB,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow K.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)] at h6
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6

end NavierStokes
