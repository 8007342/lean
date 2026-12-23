import LeanBoard.Proofs.ZetaZeros.Growth

/-!
# What is needed about zeta

The pole at 1, the inequality with 3, 4 and 1 for the logarithmic derivative, and the size of zeta in a disc.
-/

open Complex Metric

namespace ClassicalZeroFree

theorem zeta₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h : s = 1
  · simp [h]
  · intro h0
    apply riemannZeta_ne_zero_of_one_le_re hs
    rw [riemannZeta_eq_inv_sub_mul h, h0, mul_zero]

theorem logDeriv_zeta_eq {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    logDeriv riemannZeta s = -(s - 1)⁻¹ + logDeriv riemannZeta₁ s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have he : riemannZeta =ᶠ[nhds s] fun z => (z - 1)⁻¹ * riemannZeta₁ z := by
    filter_upwards [isOpen_ne.mem_nhds h1] with z hz using riemannZeta_eq_inv_sub_mul hz
  have hd : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-1 / (s - 1) ^ 2) s :=
    ((hasDerivAt_id s).sub_const 1).fun_inv hs1
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply (fun z => (z - 1)⁻¹ * riemannZeta₁ z)]
  change logDeriv ((fun z : ℂ => (z - 1)⁻¹) * riemannZeta₁) s = _
  rw [logDeriv_mul (f := fun z : ℂ => (z - 1)⁻¹) s (inv_ne_zero hs1) (zeta₁_ne_zero hs) hd.differentiableAt
      (differentiable_riemannZeta₁ s),
    logDeriv_apply (fun z : ℂ => (z - 1)⁻¹), hd.deriv]
  field_simp

/-- The pole of zeta at 1 is simple, so near 1 the logarithmic derivative is `-1 / (σ - 1)` up to a constant. -/
theorem neg_re_logDeriv_zeta_le_pole : ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C := by
  have hc : ContinuousOn (fun σ : ℝ => logDeriv riemannZeta₁ (σ : ℂ)) (Set.Icc 1 2) := by
    have hd : Continuous (deriv riemannZeta₁) :=
      (differentiable_riemannZeta₁.contDiff (n := 1)).continuous_deriv le_rfl
    exact (hd.comp continuous_ofReal).continuousOn.div
      (differentiable_riemannZeta₁.continuous.comp continuous_ofReal).continuousOn
      fun σ hσ => zeta₁_ne_zero (by simpa using hσ.1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, fun σ h1 h2 => ?_⟩
  have hb := (abs_re_le_norm _).trans (hC σ ⟨h1.le, h2⟩)
  have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast h1.ne'
  have hre : ((σ : ℂ) - 1)⁻¹.re = 1 / (σ - 1) := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, ofReal_re, one_div]
  rw [logDeriv_zeta_eq (by simpa using h1.le) hne, add_re, neg_re, hre]
  linarith [neg_abs_le (logDeriv riemannZeta₁ (σ : ℂ)).re, le_abs_self C]

open ArithmeticFunction in
theorem hasSum_logDeriv {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (fun n : ℕ => vonMangoldt n * Real.exp (-(σ * Real.log n)) * Real.cos (t * Real.log n))
      (-(logDeriv riemannZeta (σ + t * I)).re) := by
  have hs : 1 < (σ + t * I : ℂ).re := by simpa using hσ
  have h := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs).hasSum
  have e : (∑' n, LSeries.term (fun n => (vonMangoldt n : ℂ)) (σ + t * I) n).re =
      -(logDeriv riemannZeta (σ + t * I)).re := by
    have := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    rw [LSeries] at this
    rw [this, logDeriv_apply, neg_div, neg_re]
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg, cpow_def_of_ne_zero hn', re_ofReal_mul, exp_re,
      ← natCast_log, mul_assoc]
    generalize Real.log n = L
    simp [mul_comm]

/-- The inequality `3 + 4 cos θ + cos 2θ ≥ 0`, summed over the prime powers. -/
theorem three_four_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * -(logDeriv riemannZeta (σ : ℂ)).re + 4 * -(logDeriv riemannZeta (σ + t * I)).re +
      -(logDeriv riemannZeta (σ + (2 * t : ℝ) * I)).re := by
  have h0 := hasSum_logDeriv hσ 0
  rw [ofReal_zero, zero_mul, add_zero] at h0
  refine (((h0.mul_left 3).add ((hasSum_logDeriv hσ t).mul_left 4)).add (hasSum_logDeriv hσ (2 * t))).nonneg
    fun n => ?_
  have ha : 0 ≤ ArithmeticFunction.vonMangoldt n * Real.exp (-(σ * Real.log n)) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
  rw [zero_mul, Real.cos_zero, mul_assoc 2 t, Real.cos_two_mul]
  nlinarith [mul_nonneg ha (sq_nonneg (1 + Real.cos (t * Real.log n)))]

open ArithmeticFunction in
/-- `1 / |ζ(s)| ≤ ζ(σ)`, from the series of the Möbius function. -/
theorem inv_norm_zeta_le {s : ℂ} (hs : 1 < s.re) : ‖riemannZeta s‖⁻¹ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ) ^ s.re := Real.summable_one_div_nat_rpow.2 hs
  have e : riemannZeta (s.re : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ s.re : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [ofReal_div, ofReal_one, ofReal_cpow n.cast_nonneg, ofReal_natCast]
  have hμ : (riemannZeta s)⁻¹ = LSeries (fun n => (moebius n : ℂ)) s := by
    have h := LSeries_zeta_mul_Lseries_moebius hs
    rw [LSeries_zeta_eq_riemannZeta hs] at h
    exact inv_eq_of_mul_eq_one_right h
  rw [← norm_inv, hμ, e, norm_real, Real.norm_of_nonneg (tsum_nonneg fun n => by positivity)]
  refine tsum_of_norm_bounded hsum.hasSum fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · positivity
  · gcongr
    rw [norm_intCast]
    exact_mod_cast abs_moebius_le_one

/-- In a disc of radius 1/2 round `s`, to the right of `Re s = 1`, zeta is at most a constant times the height, and
at the centre it is not too small. -/
theorem zeta_in_disc : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 3 ≤ |s.im| → 1 < s.re → s.re ≤ 2 →
    (∀ z ∈ closedBall s (1 / 2), z ≠ 1 ∧ ‖riemannZeta z‖ ≤ C * |s.im|) ∧ (s.re - 1) / C ≤ ‖riemannZeta s‖ := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∑' n : ℕ, (n + 1 : ℝ) ^ (-(1 / 2) - 1 : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ tsum_nonneg fun n => by positivity
  refine ⟨1 + 2 * K, by linarith, fun s ht h1 h2 => ⟨fun z hz => ?_, ?_⟩⟩
  · rw [mem_closedBall, dist_eq] at hz
    have hr := abs_le.1 ((abs_re_le_norm _).trans hz)
    have hi := (abs_im_le_norm _).trans hz
    rw [sub_re] at hr
    rw [sub_im] at hi
    have hi1 : |s.im| ≤ |z.im| + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub s.im z.im
      rw [abs_sub_comm] at this
      linarith
    have hi2 : |z.im| ≤ |s.im| + 1 / 2 := by linarith [abs_sub_abs_le_abs_sub z.im s.im]
    have hne : z ≠ 1 := by
      rintro rfl
      simp at hi1
      linarith
    refine ⟨hne, ?_⟩
    have h3 := ZetaZeros.norm_zeta_le (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ z.re) hne
    rw [← hK] at h3
    have h4 : ‖z - 1‖⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      have := abs_im_le_norm (z - 1)
      rw [sub_im, one_im, sub_zero] at this
      linarith
    have h5 : ‖z‖ ≤ 2 * |s.im| := by
      have := norm_le_abs_re_add_abs_im z
      rw [abs_of_pos (by linarith : 0 < z.re)] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h5 hK0]
  · have hx : 0 < s.re - 1 := by linarith
    have hne : (s.re : ℂ) ≠ 1 := by exact_mod_cast h1.ne'
    have h3 := ZetaZeros.norm_zeta_le (by norm_num : (0 : ℝ) < 1 / 2)
      (by rw [ofReal_re]; linarith : 1 / 2 ≤ (s.re : ℂ).re) hne
    rw [← hK, ← ofReal_one, ← ofReal_sub, norm_real, norm_real, Real.norm_of_nonneg hx.le,
      Real.norm_of_nonneg (by linarith)] at h3
    have h4 : (s.re - 1)⁻¹ + s.re * K ≤ (1 + 2 * K) / (s.re - 1) := by
      rw [le_div_iff₀ hx, add_mul, inv_mul_cancel₀ hx.ne']
      have : s.re * K * (s.re - 1) ≤ 2 * K * 1 := by gcongr; linarith
      linarith
    have h5 := (inv_norm_zeta_le h1).trans (by simpa using h3.trans h4)
    have h6 : 0 < ‖riemannZeta s‖ := norm_pos_iff.2 (riemannZeta_ne_zero_of_one_lt_re h1)
    rw [← inv_div]
    exact inv_le_of_inv_le₀ h6 h5

end ClassicalZeroFree
