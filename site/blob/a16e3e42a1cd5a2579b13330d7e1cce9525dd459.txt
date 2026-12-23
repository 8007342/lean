import Mathlib

namespace ZetaZeros

open Complex Metric Set Filter Topology

lemma cpow_diff {s : ℂ} (hs : 1 / 20 ≤ s.re) {N : ℝ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc N (N + 1)) :
    ‖(x : ℂ) ^ (-s) - (N : ℂ) ^ (-s)‖ ≤ ‖s‖ * N ^ (-(21 / 20) : ℝ) := by
  have h0 : (0 : ℝ) ≤ ‖s‖ * N ^ (-(21 / 20) : ℝ) := by positivity
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun x : ℝ => (x : ℂ) ^ (-s))
    (f' := fun x : ℝ => -s * (x : ℂ) ^ (-s - 1)) (a := N) (b := N + 1)
    (C := ‖s‖ * N ^ (-(21 / 20) : ℝ)) ?_ ?_ x hx
  · refine key.trans ?_
    nlinarith [hx.1, hx.2]
  · intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have := ((hasDerivAt_id (y : ℂ)).cpow_const (c := -s) (Or.inl (by simpa using hy0))).comp_ofReal
    simpa using this.hasDerivWithinAt
  · intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0]
    gcongr
    calc y ^ (-s - 1).re ≤ y ^ (-(21 / 20) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1])
          simp; linarith
      _ ≤ N ^ (-(21 / 20) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by norm_num)

/-- `(s-1)` times the `n`-th term of the series for `ζ(s) - 1/(s-1)`. -/
noncomputable def g (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) +
    ((((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (1 - s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s))

lemma g_bound (n : ℕ) {s : ℂ} (hs : 1 / 20 ≤ s.re) :
    ‖g n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-(21 / 20) : ℝ) := by
  set N : ℝ := (n : ℝ) + 1 with hNdef
  have hN : 1 ≤ N := by simp [hNdef]
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x : ℝ => (s - 1) * (N : ℂ) ^ (-s) * (x : ℂ) + (x : ℂ) ^ (1 - s))
    (f' := fun x : ℝ => (s - 1) * (N : ℂ) ^ (-s) + (1 - s) * (x : ℂ) ^ (-s)) (a := N) (b := N + 1)
    (C := ‖s - 1‖ * (‖s‖ * N ^ (-(21 / 20) : ℝ))) ?_ ?_ (N + 1) (by simp)
  · have e : g n s = ((s - 1) * (N : ℂ) ^ (-s) * ((N + 1 : ℝ) : ℂ) + ((N + 1 : ℝ) : ℂ) ^ (1 - s)) -
        ((s - 1) * (N : ℂ) ^ (-s) * (N : ℂ) + (N : ℂ) ^ (1 - s)) := by
      rw [g, ← hNdef, ofReal_add N 1]; push_cast; ring
    rw [e]
    refine key.trans (le_of_eq ?_)
    ring
  · intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h1 := ((hasDerivAt_id (y : ℂ)).cpow_const (c := 1 - s) (Or.inl (by simpa using hy0)))
    have h2 := (((hasDerivAt_id (y : ℂ)).const_mul ((s - 1) * (N : ℂ) ^ (-s))).add h1).comp_ofReal
    have e : (1 - s - 1) = -s := by ring
    simpa [e] using h2.hasDerivWithinAt
  · intro y hy
    have e : (s - 1) * (N : ℂ) ^ (-s) + (1 - s) * (y : ℂ) ^ (-s) =
      (1 - s) * ((y : ℂ) ^ (-s) - (N : ℂ) ^ (-s)) := by ring
    rw [e, norm_mul, norm_sub_rev 1 s]
    gcongr
    exact cpow_diff hs hN ⟨hy.1, hy.2.le⟩

lemma summable_p : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(21 / 20) : ℝ)) := by
  have := (summable_nat_add_iff 1).2
    (Real.summable_nat_rpow (p := (-(21 / 20) : ℝ)) |>.2 (by norm_num))
  simpa using this

lemma g_diff (n : ℕ) : Differentiable ℂ (g n) := by
  have h1 : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : ((n : ℝ) + 1) ≠ 0)
  have h2 : (((n : ℝ) + 1 + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : ((n : ℝ) + 1 + 1) ≠ 0)
  intro s
  unfold g
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_id.neg.const_cpow (Or.inl h1))).add
    (((differentiableAt_id.const_sub 1).const_cpow (Or.inl h2)).sub
      ((differentiableAt_id.const_sub 1).const_cpow (Or.inl h1)))

lemma g_summable {s : ℂ} (hs : 1 / 20 ≤ s.re) : Summable (fun n => g n s) :=
  Summable.of_norm_bounded (summable_p.mul_left (‖s - 1‖ * ‖s‖)) (fun n => g_bound n hs)

lemma g_sum {s : ℂ} (hs : 1 < s.re) : ∑' n, g n s = riemannZeta₁ s - 1 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hsum : Summable (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) := by
    have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
    simpa [cpow_neg] using this
  have hz : ∑' n : ℕ, (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp [cpow_neg]
  have h1 := (g_summable (s := s) (by linarith)).hasSum.tendsto_sum_nat
  have h2 := (hsum.hasSum.tendsto_sum_nat).const_mul (s - 1)
  have h3 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(s.re - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine this.congr fun n => ?_
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have h4 := h2.add (h3.sub_const 1)
  have := tendsto_nhds_unique h1 (h4.congr fun n => ?_)
  · rw [this, hz, riemannZeta_eq_inv_sub_mul hs1]
    field_simp [sub_ne_zero.2 hs1]
    ring
  · have t := Finset.sum_range_sub (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) n
    simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simpa using t.symm

lemma zeta1_eq {s : ℂ} (hs : 1 / 20 < s.re) : riemannZeta₁ s - 1 = ∑' n, g n s := by
  set B : ℝ := ‖s‖ + 3
  set U : Set ℂ := {z | 1 / 20 < z.re} ∩ ball 0 B with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt _).inter (convex_ball _ _)
  have d2 : DifferentiableOn ℂ (fun s => ∑' n, g n s) U := by
    refine differentiableOn_tsum_of_summable_norm (summable_p.mul_left ((B + 1) * B))
      (fun n => (g_diff n).differentiableOn) hUo fun n w hw => (g_bound n hw.1.le).trans ?_
    have hw2 : ‖w‖ ≤ B := by simpa using (mem_ball_zero_iff.1 hw.2).le
    gcongr
    exact (norm_sub_le _ _).trans (by simpa using hw2)
  have d1 : DifferentiableOn ℂ (fun s => riemannZeta₁ s - 1) U :=
    (differentiable_riemannZeta₁.sub_const 1).differentiableOn
  have h2 : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, mem_ball_zero_iff.2 ?_⟩
    simp only [B, Complex.norm_ofNat]; linarith [norm_nonneg s]
  refine (d1.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (d2.analyticOnNhd hUo)
    hUc.isPreconnected h2 ?_ ⟨hs, mem_ball_zero_iff.2 (by simp only [B]; linarith)⟩
  filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  exact (g_sum hz).symm

lemma zeta1_bound : ∃ S : ℝ, 0 ≤ S ∧ ∀ s : ℂ, 1 / 20 < s.re →
    ‖riemannZeta₁ s‖ ≤ 1 + ‖s - 1‖ * ‖s‖ * S := by
  refine ⟨∑' n : ℕ, ((n : ℝ) + 1) ^ (-(21 / 20) : ℝ), tsum_nonneg fun n => by positivity,
    fun s hs => ?_⟩
  have h := tsum_of_norm_bounded (summable_p.hasSum.mul_left (‖s - 1‖ * ‖s‖))
    (fun n => g_bound n hs.le)
  rw [← zeta1_eq hs] at h
  calc ‖riemannZeta₁ s‖ = ‖1 + (riemannZeta₁ s - 1)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_one]; gcongr)

lemma zeta_lower {c : ℂ} (hc : c.re = 2) : 1 / 4 ≤ ‖riemannZeta c‖ := by
  have hs : 1 < c.re := by rw [hc]; norm_num
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ c) := by
    simpa using (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
  have hb := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
  have h := tsum_of_norm_bounded (f := fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c) hb fun n => by
    have : (((n + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_cpow_eq_rpow_re_of_pos (by positivity), hc]
    simp
  have e := hsum.tsum_eq_zero_add
  rw [← zeta_eq_tsum_one_div_nat_add_one_cpow hs] at e
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one] at e
  have e2 : (1 : ℂ) = riemannZeta c - ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c := by rw [e]; ring
  have h3 := norm_sub_le (riemannZeta c) (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c)
  rw [← e2, norm_one] at h3
  simp [Finset.sum_range_succ] at h
  have := Real.pi_lt_d2
  have := Real.pi_pos
  simp at h3
  nlinarith

/-- Zeros in a closed ball, counted once, are at most the total of the divisor. -/
lemma count {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (h0 : f c ≠ 0) (r : ℝ) {Z : Set ℂ}
    (hZ : ∀ z ∈ Z, z ∈ closedBall c r ∧ f z = 0) :
    Z.Finite ∧ (Z.ncard : ℤ) ≤ ∑ᶠ u, MeromorphicOn.divisor f (closedBall c r) u := by
  have ha : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hab : AnalyticOnNhd ℂ f (closedBall c r) := ha.mono (subset_univ _)
  set D := MeromorphicOn.divisor f (closedBall c r) with hD
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hab u
  have h1 : ∀ z ∈ Z, 1 ≤ D z := by
    intro z hz
    obtain ⟨hzb, hz0⟩ := hZ z hz
    have hne : analyticOrderAt f z ≠ 0 := (hab z hzb).analyticOrderAt_ne_zero.2 hz0
    have htop : analyticOrderAt f z ≠ ⊤ := by
      intro h
      rw [analyticOrderAt_eq_top] at h
      exact h0 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ z) h (mem_univ c))
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hab hzb]
    lift analyticOrderAt f z to ℕ using htop with k hk
    have : k ≠ 0 := by simpa using hne
    simp
    omega
  have hsub : Z ⊆ Function.support D := fun z hz => by
    have := h1 z hz
    simp only [Function.mem_support]; omega
  have hZf := hfin.subset hsub
  refine ⟨hZf, ?_⟩
  rw [finsum_eq_sum_of_support_subset D (s := hfin.toFinset) (by simp),
    Set.ncard_eq_toFinset_card Z hZf]
  calc ((hZf.toFinset.card : ℕ) : ℤ) = ∑ z ∈ hZf.toFinset, 1 := by simp
    _ ≤ ∑ z ∈ hZf.toFinset, D z := Finset.sum_le_sum fun z hz => h1 z (by simpa using hz)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hsub) fun u _ _ => hnn u

/-- One constant `C` works for every height `T ≥ 2`: the zeros `s` of the Riemann zeta function with `1/2 ≤ Re s` and
`|Im s - T| ≤ 1/2` are finite in number, and there are at most `C log T` of them. Each zero is counted once. -/
theorem zeta_zeros_near_height : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    {s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}.Finite ∧
      ({s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}.ncard : ℝ) ≤ C * Real.log T := by
  obtain ⟨S, hS, hb⟩ := zeta1_bound
  set A : ℝ := 4 * (1 + 16 * S) with hA
  have hA1 : 1 ≤ A := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < Real.log ((19 / 10) / (8 / 5) : ℝ) := Real.log_pos (by norm_num)
  refine ⟨(Real.log A / Real.log 2 + 2) / Real.log ((19 / 10) / (8 / 5)), fun T hT => ?_⟩
  set c : ℂ := ⟨2, T⟩ with hc
  have hc1 : c ≠ 1 := fun h => by simpa [hc] using congrArg Complex.re h
  have hlow : 1 / 4 ≤ ‖riemannZeta₁ c‖ := by
    have h := zeta_lower (c := c) rfl
    rw [riemannZeta_eq_inv_sub_mul hc1, norm_mul, norm_inv] at h
    have h1 : 1 ≤ ‖c - 1‖ := by
      have := Complex.re_le_norm (c - 1)
      norm_num [hc] at this ⊢
      linarith
    refine h.trans (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1))
  have hne : riemannZeta₁ c ≠ 0 := fun h => by norm_num [h] at hlow
  obtain ⟨hfin, hcard⟩ := count differentiable_riemannZeta₁ hne (8 / 5)
    (Z := {s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}) (by
      rintro z ⟨hz, hre, him⟩
      have hz1 : z ≠ 1 := by
        rintro rfl
        rw [abs_le] at him
        norm_num at him
        linarith
      have hlt : z.re < 1 := by
        by_contra! h
        exact riemannZeta_ne_zero_of_one_le_re h hz
      constructor
      · rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
          Complex.sq_norm, Complex.normSq_apply]
        rw [abs_le] at him
        simp only [hc, sub_re, sub_im]
        nlinarith
      · rw [riemannZeta_eq_inv_sub_mul hz1] at hz
        exact (mul_eq_zero.1 hz).resolve_left (inv_ne_zero (sub_ne_zero.2 hz1)))
  refine ⟨hfin, ?_⟩
  have hcn : ‖c‖ ≤ 2 + T := by
    refine (Complex.norm_le_abs_re_add_abs_im c).trans ?_
    simp [hc, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)]
  have hM : ∀ z ∈ sphere c |19 / 10|, ‖riemannZeta₁ z‖ ≤ (1 + 16 * S) * T ^ 2 := by
    intro z hz
    rw [abs_of_pos (by norm_num), mem_sphere, dist_eq_norm] at hz
    have hre : 1 / 20 < z.re := by
      have := (abs_le.1 (Complex.abs_re_le_norm (z - c))).1
      rw [hz] at this
      simp [hc] at this
      linarith
    have hzn : ‖z‖ ≤ 4 * T - 1 := by
      have := norm_add_le (z - c) c
      rw [sub_add_cancel, hz] at this
      linarith
    have hz1 : ‖z - 1‖ ≤ 4 * T := by
      have := norm_sub_le z 1
      rw [norm_one] at this
      linarith
    have : ‖z - 1‖ * ‖z‖ ≤ (4 * T) * (4 * T) := by gcongr; linarith
    nlinarith [hb z hre, mul_le_mul_of_nonneg_right this hS]
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 8 / 5) (R := 19 / 10)
    (M := (1 + 16 * S) * T ^ 2) (f := riemannZeta₁) (by norm_num)
    (by rw [abs_of_pos, abs_of_pos] <;> norm_num) (by nlinarith)
    ((differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _))
    hne hM
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)] at hJ
  have hcard' := (Int.cast_le (R := ℝ)).2 hcard
  rw [Int.cast_natCast] at hcard'
  refine (hcard'.trans hJ).trans ?_
  rw [div_mul_eq_mul_div]
  gcongr
  have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  calc Real.log ((1 + 16 * S) * T ^ 2 / ‖riemannZeta₁ c‖) ≤ Real.log (A * T ^ 2) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ A * T ^ 2 := by positivity
        nlinarith
    _ = Real.log A + 2 * Real.log T := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    _ ≤ (Real.log A / Real.log 2 + 2) * Real.log T := by
        have : Real.log A ≤ Real.log A / Real.log 2 * Real.log T := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
          exact mul_le_mul_of_nonneg_left hlT (Real.log_nonneg hA1)
        linarith

end ZetaZeros
