import Mathlib

namespace ZetaZeros

open Complex MeasureTheory Set Filter Asymptotics

/-- An analytic function has at most `log (M / |f c|) / log (R / r)` zeros in a disc. -/
lemma ncard_zeros_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {r R M : ℝ} (hr : 0 < r)
    (hR : r < R) (hM : 1 ≤ M) (hc : f c ≠ 0) (hb : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M)
    {S : Set ℂ} (hS : ∀ z ∈ S, f z = 0 ∧ z ∈ Metric.closedBall c r) :
    S.Finite ∧ (S.ncard : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hfa : ∀ U, AnalyticOnNhd ℂ f U := fun U z _ => hf.analyticAt z
  have hR0 : 0 < R := hr.trans hR
  have h := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := f)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos hR0]) hM (hfa _) hc
    (by rwa [abs_of_pos hR0])
  rw [abs_of_pos hr] at h
  set D := MeromorphicOn.divisor f (Metric.closedBall c r) with hD
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall c r)
  have hpos : ∀ z ∈ S, 1 ≤ D z := by
    intro z hz
    obtain ⟨h0, h1⟩ := hS z hz
    have h2 : analyticOrderAt f z ≠ 0 := (hf.analyticAt z).analyticOrderAt_ne_zero.2 h0
    have h3 : analyticOrderAt f z ≠ ⊤ := by
      intro h
      have h4 := analyticOrderAt_eq_top.1 h
      have := AnalyticOnNhd.eq_of_eventuallyEq (hfa univ)
        (g := fun _ => 0) (fun _ _ => analyticAt_const) (z₀ := z) h4
      exact hc (congrFun this c)
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply (hfa _) h1]
    lift analyticOrderAt f z to ℕ using h3 with n hn
    have : n ≠ 0 := by rintro rfl; simp at h2
    simp
    omega
  have hsub : S ⊆ hfin.toFinset := by
    intro z hz
    have := hpos z hz
    simp only [Finite.coe_toFinset, Function.mem_support]
    omega
  have hSf : S.Finite := hfin.subset (by simpa using hsub)
  refine ⟨hSf, le_trans ?_ h⟩
  rw [finsum_eq_sum _ hfin, ncard_eq_toFinset_card S hSf]
  have h5 : (hSf.toFinset.card : ℤ) ≤ ∑ z ∈ hfin.toFinset, D z := by
    calc (hSf.toFinset.card : ℤ) = ∑ z ∈ hSf.toFinset, 1 := by simp
      _ ≤ ∑ z ∈ hSf.toFinset, D z := Finset.sum_le_sum (fun z hz => hpos z (by simpa using hz))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz => by simpa using hsub (by simpa using hz))
        (fun z _ _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hfa _) z)
  exact_mod_cast h5

/-- The fractional part, cut off below `1`. -/
noncomputable def F : ℝ → ℂ := indicator (Ioi 1) (fun t => ((Int.fract t : ℝ) : ℂ))

lemma F_meas : Measurable F :=
  (Complex.measurable_ofReal.comp measurable_fract).indicator measurableSet_Ioi

lemma F_le (t : ℝ) : ‖F t‖ ≤ 1 := by
  unfold F indicator
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · simp

lemma mellin_F (s : ℂ) :
    mellin F (-s) = ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • F t =
      indicator (Ioi 1) (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    unfold F indicator
    split_ifs
    · rw [smul_eq_mul, mul_comm, show -s - 1 = -(s + 1) by ring]
    · simp
  unfold mellin
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi]
  norm_num

lemma mellin_F_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (fun s => mellin F (-s)) s := by
  have h : DifferentiableAt ℂ (mellin F) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) ?_ ?_ (by simpa) ?_
      (by simp)
    · refine LocallyIntegrable.locallyIntegrableOn ?_ _
      exact (locallyIntegrable_const (1 : ℝ)).mono F_meas.aestronglyMeasurable
        (Eventually.of_forall fun t => by simpa using F_le t)
    · refine IsBigO.of_bound 1 (Eventually.of_forall fun t => by simpa using F_le t)
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have : F t = 0 := by unfold F; exact indicator_of_notMem (by simp [ht.2.le]) _
      rw [this]; simp
  exact h.comp s differentiableAt_id.neg

lemma norm_kernel_le (s : ℂ) {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) :
    ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-(s.re + 1)) := by
  have h0 : (0 : ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_real,
    Real.norm_of_nonneg (Int.fract_nonneg t)]
  simp only [neg_re, add_re, one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg h0.le _) (Int.fract_lt_one t).le

lemma mellin_F_le {s : ℂ} (hs : 0 < s.re) : ‖mellin F (-s)‖ ≤ 1 / s.re := by
  rw [mellin_F]
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => norm_kernel_le s ht)).trans ?_
  rw [integral_Ioi_rpow_of_lt (by linarith) one_pos]
  apply le_of_eq
  rw [Real.one_rpow, show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq]

lemma zeta₁_eq_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * mellin F (-s) := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have h := LSeries_eq_mul_integral' (1 : ℕ → ℂ) (r := 1) zero_le_one hs (by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => by simp))
  rw [LSeries_one_eq_riemannZeta hs] at h
  have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa) one_pos
  have hi2 : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).mono'
      ((Complex.measurable_ofReal.comp measurable_fract).mul
        (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => norm_kernel_le s ht)
  have h2 : ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1))
      = 1 / (s - 1) - mellin F (-s) := by
    have h3 : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
      rw [integral_Ioi_cpow_of_lt (by simpa) one_pos, ofReal_one, one_cpow,
        show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
    rw [mellin_F, ← h3, ← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h0 : (0 : ℝ) < t := lt_trans one_pos ht
    have h0' : (t : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have h4 : (t : ℂ) ^ (-s) = t * (t : ℂ) ^ (-(s + 1)) := by
      rw [show -s = 1 + -(s + 1) by ring, cpow_add _ _ h0', cpow_one]
    have h5 : ((⌊t⌋₊ : ℝ)) = t - Int.fract t := by
      rw [natCast_floor_eq_intCast_floor h0.le, Int.self_sub_fract]
    have h6 : ((⌊t⌋₊ : ℂ)) = t - ((Int.fract t : ℝ) : ℂ) := by exact_mod_cast congrArg ofReal h5
    simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
    rw [h4, h6]; ring
  rw [h2, riemannZeta_eq_inv_sub_mul hs1] at h
  field_simp at h
  linear_combination h

lemma zeta₁_eq {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * mellin F (-s) := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have h1 : AnalyticOnNhd ℂ riemannZeta₁ {s : ℂ | 0 < s.re} :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have h2 : AnalyticOnNhd ℂ (fun s => s - s * (s - 1) * mellin F (-s)) {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    have := mellin_F_diff hz
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) ?_ hs
  filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
  exact zeta₁_eq_of_one_lt hz

lemma zeta_two_ge (T : ℝ) : 1 / 3 ≤ ‖riemannZeta (2 + T * I)‖ := by
  have hre : (2 + T * I : ℂ).re = 2 := by simp
  have hz := zeta_eq_tsum_one_div_nat_cpow (s := 2 + T * I) (by rw [hre]; norm_num)
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (2 + T * I : ℂ)) :=
    Complex.summable_one_div_nat_cpow.2 (by rw [hre]; norm_num)
  have h1 := hsum.hasSum.sub (hasSum_ite_eq 1 (1 : ℂ))
  have h2 := hasSum_zeta_two.sub (hasSum_ite_eq 1 (1 : ℝ))
  have h3 := tsum_of_norm_bounded (f := fun n : ℕ =>
    1 / (n : ℂ) ^ (2 + T * I : ℂ) - if n = 1 then 1 else 0) h2 (by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (2 + T * I : ℂ) ≠ 0 := by intro h; rw [h] at hre; simp at hre
      simp [this]
    by_cases h : n = 1
    · subst h; simp
    · simp only [h, if_false, sub_zero, norm_div, norm_one]
      rw [Complex.norm_natCast_cpow_of_pos hn, hre]
      exact_mod_cast le_rfl)
  rw [h1.tsum_eq, ← hz] at h3
  have h4 : ‖(1 : ℂ)‖ ≤ ‖riemannZeta (2 + T * I)‖ + ‖riemannZeta (2 + T * I) - 1‖ := by
    have := norm_sub_le (riemannZeta (2 + T * I)) (riemannZeta (2 + T * I) - 1)
    simpa using this
  rw [norm_one] at h4
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

/-- One constant `C` works for every height `T ≥ 2`: the zeros `s` of the Riemann zeta function with `1/2 ≤ Re s` and
`|Im s - T| ≤ 1/2` are finite in number, and there are at most `C log T` of them. Each zero is counted once. -/
theorem zeta_zeros_near_height : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    {s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}.Finite ∧
      ({s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}.ncard : ℝ) ≤ C * Real.log T := by
  refine ⟨10 / Real.log ((7 / 4) / (8 / 5)), fun T hT => ?_⟩
  have hL : 0 < Real.log ((7 / 4 : ℝ) / (8 / 5)) := Real.log_pos (by norm_num)
  have hc1 : (2 + T * I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hz1 : riemannZeta₁ (2 + T * I) = (2 + T * I - 1) * riemannZeta (2 + T * I) := by
    rw [riemannZeta_eq_inv_sub_mul hc1, mul_inv_cancel_left₀ (sub_ne_zero.2 hc1)]
  have hlow : 1 / 3 ≤ ‖riemannZeta₁ (2 + T * I)‖ := by
    rw [hz1, norm_mul]
    have h1 : 1 ≤ ‖(2 + T * I - 1 : ℂ)‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      norm_num
    nlinarith [zeta_two_ge T]
  have hne : riemannZeta₁ (2 + T * I) ≠ 0 := by
    intro h; rw [h] at hlow; norm_num at hlow
  have hup : ∀ z ∈ Metric.sphere (2 + T * I : ℂ) (7 / 4), ‖riemannZeta₁ z‖ ≤ T ^ 8 := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have h1 : 1 / 4 ≤ z.re := by
      have := (abs_le.1 ((Complex.abs_re_le_norm (z - (2 + T * I))).trans hz.le)).1
      simp at this
      linarith
    have h2 : ‖z‖ ≤ 3 * T := by
      have a1 : ‖z‖ ≤ ‖z - (2 + T * I)‖ + ‖(2 + T * I : ℂ)‖ := by
        simpa using norm_add_le (z - (2 + T * I)) (2 + T * I)
      have a2 : ‖(2 + T * I : ℂ)‖ ≤ 2 + T := by
        refine (norm_add_le _ _).trans ?_
        simp [abs_of_nonneg (show 0 ≤ T by linarith)]
      linarith
    have h3 : ‖z - 1‖ ≤ 3 * T + 1 := by
      refine (norm_sub_le _ _).trans ?_
      simpa using h2
    have h4 : ‖mellin F (-z)‖ ≤ 4 := by
      refine (mellin_F_le (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [zeta₁_eq (by linarith)]
    calc ‖z - z * (z - 1) * mellin F (-z)‖ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ * ‖mellin F (-z)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 3 * T + 3 * T * (3 * T + 1) * 4 := by gcongr
      _ ≤ 64 * T ^ 2 := by nlinarith
      _ ≤ T ^ 6 * T ^ 2 := by
          gcongr
          calc (64 : ℝ) = 2 ^ 6 := by norm_num
            _ ≤ T ^ 6 := by gcongr
      _ = T ^ 8 := by ring
  have key := ncard_zeros_le differentiable_riemannZeta₁ (c := 2 + T * I) (r := 8 / 5)
    (R := 7 / 4) (M := T ^ 8) (by norm_num) (by norm_num) (one_le_pow₀ (by linarith)) hne hup
    (S := {s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}) (by
      rintro z ⟨h0, h1, h2⟩
      have h3 : z.re < 1 := by
        by_contra h
        exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 h) h0
      have h4 : z ≠ 1 := by rintro rfl; simp at h3
      constructor
      · rw [riemannZeta_eq_inv_sub_mul h4] at h0
        exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (sub_ne_zero.2 h4))
      · rw [mem_closedBall_iff_norm]
        refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h5 := abs_le.1 h2
        simp
        nlinarith)
  refine ⟨key.1, key.2.trans ?_⟩
  rw [div_mul_eq_mul_div]
  gcongr
  have hT0 : 0 < T := by linarith
  calc Real.log (T ^ 8 / ‖riemannZeta₁ (2 + T * I)‖) ≤ Real.log (T ^ 10) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have : 0 < T ^ 8 := by positivity
        have h1 : 3 ≤ T ^ 2 := by nlinarith
        have h2 : 1 ≤ T ^ 2 * ‖riemannZeta₁ (2 + T * I)‖ := by nlinarith
        calc T ^ 8 = T ^ 8 * 1 := by ring
          _ ≤ T ^ 8 * (T ^ 2 * ‖riemannZeta₁ (2 + T * I)‖) := by gcongr
          _ = _ := by ring
    _ = 10 * Real.log T := by rw [Real.log_pow]; norm_num

end ZetaZeros
