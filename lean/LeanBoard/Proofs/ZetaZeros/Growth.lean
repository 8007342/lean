import LeanBoard.Proofs.ZetaZeros.Term

open Complex Set Filter Topology

namespace ZetaZeros

theorem summable_rpow {δ : ℝ} (hδ : 0 < δ) : Summable fun n : ℕ => (n + 1 : ℝ) ^ (-δ - 1) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -δ - 1 < -1))
  simpa using h

/-- To the right of `Re s = δ` the terms are bounded by those of one convergent series. -/
theorem norm_term_le_of_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {s : ℂ} (hs : δ ≤ s.re) :
    ‖term n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n + 1 : ℝ) ^ (-δ - 1) := by
  refine (norm_term_le n (hδ.trans_le hs)).trans ?_
  have : (n + 1 : ℝ) ^ (-s.re - 1) ≤ (n + 1 : ℝ) ^ (-δ - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  gcongr

theorem summable_term {s : ℂ} (hs : 0 < s.re) : Summable fun n => term n s :=
  .of_norm_bounded ((summable_rpow hs).mul_left _) fun n => norm_term_le n hs

/-- For `Re s > 1` the series is `(s - 1) ζ(s) - 1`. -/
theorem one_add_tsum_term_of_one_lt {s : ℂ} (hs : 1 < s.re) : 1 + ∑' n, term n s = (s - 1) * riemannZeta s := by
  let u : ℕ → ℂ := fun n => ((n + 1 : ℝ) : ℂ) ^ (1 - s)
  have hz : HasSum (fun n : ℕ => (s - 1) * ((n + 1 : ℝ) : ℂ) ^ (-s)) ((s - 1) * riemannZeta s) := by
    refine HasSum.mul_left _ ?_
    have h1 : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s := by
      have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
      simpa using this
    have h2 := h1.hasSum
    rw [← zeta_eq_tsum_one_div_nat_add_one_cpow hs] at h2
    refine h2.congr_fun fun n => ?_
    push_cast
    rw [cpow_neg, one_div]
  have hu : HasSum (fun n => u (n + 1) - u n) (-1) := by
    have hsum : Summable fun n => u (n + 1) - u n := by
      refine ((summable_term (by linarith : 0 < s.re)).sub hz.summable).congr fun n => ?_
      simp only [term, u]
      push_cast
      ring
    have ht : Tendsto u atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have e : ∀ n : ℕ, ‖u n‖ = (n + 1 : ℝ) ^ (-(s.re - 1)) := by
        intro n
        simp only [u]
        rw [norm_cpow_eq_rpow_re_of_pos (by positivity)]
        simp
      simp_rw [e]
      exact (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 := hsum.hasSum.tendsto_sum_nat
    simp_rw [Finset.sum_range_sub] at h3
    have h4 := tendsto_nhds_unique h3 (ht.sub_const (u 0))
    have h5 : u 0 = 1 := by simp [u]
    rw [h5, zero_sub] at h4
    rw [← h4]
    exact hsum.hasSum
  have h := (hz.add hu).tsum_eq
  have e : (fun n : ℕ => (s - 1) * ((n + 1 : ℝ) : ℂ) ^ (-s) + (u (n + 1) - u n)) = fun n => term n s := by
    funext n
    simp only [term, u]
    push_cast
    ring
  rw [e] at h
  rw [h]
  ring

/-- The same for `Re s > 0`, by analytic continuation. -/
theorem one_add_tsum_term {s : ℂ} (hs : 0 < s.re) : 1 + ∑' n, term n s = riemannZeta₁ s := by
  let δ := s.re / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  let R := ‖s‖ + 3
  let U : Set ℂ := {z | δ < z.re} ∩ Metric.ball 0 R
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt δ).inter (convex_ball 0 R)
  have hterm : ∀ n, Differentiable ℂ (term n) := by
    intro n
    have h1 : ((n + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n + 1 : ℝ) ≠ 0)
    have h2 : ((n + 1 + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n + 1 + 1 : ℝ) ≠ 0)
    intro z
    refine ((differentiableAt_id.sub_const 1).mul (differentiableAt_id.neg.const_cpow (.inl h1))).add
      (((differentiableAt_const 1).sub differentiableAt_id |>.const_cpow (.inl h2)).sub
        ((differentiableAt_const 1).sub differentiableAt_id |>.const_cpow (.inl h1)))
  have hd : DifferentiableOn ℂ (fun z => 1 + ∑' n, term n z) U := by
    refine (differentiableOn_const 1).add (differentiableOn_tsum_of_summable_norm
      ((summable_rpow hδ).mul_left ((R + 1) * R)) (fun n => (hterm n).differentiableOn) hUo fun n z hz => ?_)
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.1 hz.2).le
    refine (norm_term_le_of_le hδ n (le_of_lt hz.1)).trans ?_
    have : ‖z - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simpa using hzR)
    gcongr
  let P : ℂ := ((2 + s.re : ℝ) : ℂ)
  have h2U : P ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [mem_setOf_eq, P, δ, ofReal_re]; linarith
    · rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [re_le_norm s]
  have hev : (fun z => 1 + ∑' n, term n z) =ᶠ[𝓝 P] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by simp only [mem_setOf_eq, P, ofReal_re]; linarith : P ∈ {z : ℂ | (1 : ℝ) < z.re})] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    rw [one_add_tsum_term_of_one_lt hz, riemannZeta_eq_inv_sub_mul hz1, mul_inv_cancel_left₀ (sub_ne_zero.2 hz1)]
  have := (hd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUo) hUc.isPreconnected h2U hev
  exact this ⟨by simp only [mem_setOf_eq, δ]; linarith, by rw [mem_ball_zero_iff]; simp only [R]; linarith⟩

/-- To the right of `Re s = δ > 0`, zeta grows at most like `|s|`, away from 1. -/
theorem norm_zeta_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + ‖s‖ * ∑' n : ℕ, (n + 1 : ℝ) ^ (-δ - 1) := by
  have hp : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have hb : ‖∑' n, term n s‖ ≤ ‖s - 1‖ * ‖s‖ * ∑' n : ℕ, (n + 1 : ℝ) ^ (-δ - 1) := by
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded ((summable_rpow hδ).mul_left _).hasSum fun n => norm_term_le_of_le hδ n hs
  rw [riemannZeta_eq_inv_sub_mul h1, ← one_add_tsum_term (hδ.trans_le hs), norm_mul, norm_inv]
  calc ‖s - 1‖⁻¹ * ‖1 + ∑' n, term n s‖
      ≤ ‖s - 1‖⁻¹ * (1 + ‖s - 1‖ * ‖s‖ * ∑' n : ℕ, (n + 1 : ℝ) ^ (-δ - 1)) := by
        gcongr
        exact (norm_add_le _ _).trans (by simpa using hb)
    _ = _ := by field_simp

end ZetaZeros
