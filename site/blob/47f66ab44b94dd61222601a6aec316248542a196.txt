import Mathlib

/-!
# Zeros push the logarithmic derivative (Landau's lemma, with the zeros kept)

Divide `f` by one Blaschke factor for each zero in the disc. What is left has no zeros, so it has a logarithm, and the
theorem of Borel and Carathéodory bounds the derivative of that logarithm at the centre. Each Blaschke factor adds
`1 / (c - ρ) - conj (c - ρ) / R ^ 2`, whose real part is not negative when `ρ` is to the left of the centre.
-/

open Complex Metric

namespace ClassicalZeroFree

/-- Borel–Carathéodory for the logarithm of a function without zeros. -/
theorem norm_logDeriv_le_of_ne_zero {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (h0 : ∀ z ∈ ball c r, f z ≠ 0) (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M) :
    ‖logDeriv f c‖ ≤ 2 * Real.log (M / ‖f c‖) / r := by
  have hcb : c ∈ ball c r := mem_ball_self hr
  have hfc : 0 < ‖f c‖ := norm_pos_iff.2 (h0 c hcb)
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c r) := (hf.deriv isOpen_ball).div hf h0
  obtain ⟨h, hhc, hh⟩ := hd.isExactOn_ball.with_val_at c 0
  have hconst : ∀ z ∈ ball c r, f z * exp (-h z) = f c := by
    intro z hz
    have hder : ∀ x ∈ ball c r, HasDerivAt (fun z => f z * exp (-h z)) 0 x := by
      intro x hx
      have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
      refine (h1.mul (hh x hx).neg.cexp).congr_deriv ?_
      have := h0 x hx
      rw [logDeriv_apply]
      field_simp
      ring
    have := (convex_ball c r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun x hx => (hder x hx).hasDerivWithinAt) (by simp) hcb hz
    simpa [hhc, sub_eq_zero] using this
  have hre : ∀ z ∈ ball c r, (h z).re ≤ Real.log (M / ‖f c‖) := by
    intro z hz
    have hfz : f z = f c * exp (h z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add]; simp
    have h2 := hM z hz
    rw [hfz, norm_mul, Complex.norm_exp] at h2
    have h3 : Real.exp (h z).re ≤ M / ‖f c‖ := by
      rw [le_div_iff₀ hfc]; linarith
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h3)).2 h3
  have hL0 : 0 ≤ Real.log (M / ‖f c‖) := by simpa [hhc] using hre c hcb
  have key : ∀ L : ℝ, Real.log (M / ‖f c‖) < L → ‖logDeriv f c‖ ≤ 2 * L / r := by
    intro L hL
    have hLpos : 0 < L := hL0.trans_lt hL
    have hne : ∀ z ∈ ball c r, 2 * (L : ℂ) - h z ≠ 0 := by
      intro z hz he
      have := congrArg Complex.re he
      simp at this
      linarith [hre z hz]
    have hhd : DifferentiableOn ℂ h (ball c r) :=
      fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
    have hw := norm_deriv_le_div_of_mapsTo_ball (f := fun z => h z / (2 * (L : ℂ) - h z)) (c := c) (R₂ := 1)
      (hhd.div (hhd.const_sub _) hne) (by
        intro z hz
        simp only [hhc, zero_div, mem_closedBall, dist_zero_right, norm_div]
        refine div_le_one_of_le₀ ?_ (norm_nonneg _)
        rw [← sq_le_sq₀ (by positivity) (by positivity), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
        have := hre z hz
        simp
        nlinarith) hr
    have hdw : HasDerivAt (fun z => h z / (2 * (L : ℂ) - h z)) (logDeriv f c / (2 * L)) c := by
      refine ((hh c hcb).div ((hh c hcb).const_sub _) (hne c hcb)).congr_deriv ?_
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
      simp only [hhc]
      field_simp
      ring
    rw [hdw.deriv, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLpos.le, Complex.norm_ofNat,
      div_le_iff₀ (by positivity)] at hw
    calc _ ≤ _ := hw
      _ = _ := by ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (key (Real.log (M / ‖f c‖) + ε * r / 2) (by linarith [mul_pos hε hr])).trans (le_of_eq ?_)
  field_simp

/-- Divide `f` by the Blaschke factor of one zero. -/
theorem exists_div_blaschke {f : ℂ → ℂ} {c ρ : ℂ} {R M : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (hρ : ρ ∈ ball c R) (hfρ : f ρ = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ closedBall c R, ‖g z‖ ≤ M) ∧
      (∀ z ∈ closedBall c R, g z = 0 → f z = 0) ∧ (∀ z, z ≠ ρ → f z = 0 → g z = 0) ∧
      ‖g c‖ * ‖c - ρ‖ = ‖f c‖ * R ∧
      (logDeriv f c).re = (logDeriv g c).re + (((c - ρ)⁻¹).re - (c.re - ρ.re) / R ^ 2) := by
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hcρ : c - ρ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; exact hc (h ▸ hfρ)
  have hcb : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hfe : ∀ z, f z = (z - ρ) * dslope f ρ z := fun z => by
    simpa using (sub_smul_dslope_of_zero hfρ z).symm
  set u : ℂ → ℂ := fun z => (R ^ 2 - (starRingEnd ℂ) (ρ - c) * (z - c)) / R with hu
  have hud : ∀ z, HasDerivAt u (-(starRingEnd ℂ) (ρ - c) / R) z := by
    intro z
    refine (((((hasDerivAt_id z).sub_const c).const_mul ((starRingEnd ℂ) (ρ - c))).const_sub
      ((R : ℂ) ^ 2)).div_const (R : ℂ)).congr_deriv (by ring)
  have hu0 : ∀ z ∈ closedBall c R, u z ≠ 0 := by
    intro z hz h
    rw [hu] at h
    simp only [div_eq_zero_iff, hRC, or_false, sub_eq_zero] at h
    have h1 := congrArg norm h
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg hR.le] at h1
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm] at hρ
    nlinarith [norm_nonneg (ρ - c), norm_nonneg (z - c)]
  have huc : u c = R := by simp only [hu, sub_self, mul_zero, sub_zero]; field_simp
  have hds : AnalyticOnNhd ℂ (dslope f ρ) (closedBall c R) := hf.dslope ρ
  have hua : AnalyticOnNhd ℂ u (closedBall c R) := by
    intro z _
    have : Differentiable ℂ u := fun z => (hud z).differentiableAt
    exact this.analyticAt z
  have hga := hds.mul hua
  have hdc : dslope f ρ c ≠ 0 := fun h => hc (by rw [hfe, h, mul_zero])
  refine ⟨fun z => dslope f ρ z * u z, hga, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [← closure_ball c hR.ne'] at hz
    refine norm_le_of_forall_mem_frontier_norm_le (f := fun z => dslope f ρ z * u z) isBounded_ball
      (DifferentiableOn.diffContOnCl ?_) ?_ hz
    · rw [closure_ball c hR.ne']; exact hga.differentiableOn
    · intro w hw
      rw [frontier_ball c hR.ne'] at hw
      refine le_trans (le_of_eq ?_) (hM w (sphere_subset_closedBall hw))
      rw [hfe w, norm_mul, norm_mul, mul_comm]
      congr 1
      rw [mem_sphere, dist_eq_norm] at hw
      have h1 : (R : ℂ) ^ 2 = (starRingEnd ℂ) (w - c) * (w - c) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; push_cast; ring
      have h2 : u w = (starRingEnd ℂ) (w - ρ) * (w - c) / R := by
        simp only [hu]; rw [h1]; simp only [map_sub]; ring
      rw [h2, norm_div, norm_mul, Complex.norm_conj, hw, Complex.norm_real, Real.norm_of_nonneg hR.le]
      field_simp
  · intro z hz h
    rw [hfe, (mul_eq_zero.1 h).resolve_right (hu0 z hz), mul_zero]
  · intro z hz h
    rw [hfe] at h
    simp [(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hz)]
  · simp only
    rw [huc, hfe c, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; ring
  · have e1 : logDeriv f c = (c - ρ)⁻¹ + logDeriv (dslope f ρ) c := by
      have : f = fun z => (z - ρ) * dslope f ρ z := funext hfe
      conv_lhs => rw [this]
      change logDeriv ((fun z => z - ρ) * dslope f ρ) c = _
      rw [logDeriv_mul (f := fun z => z - ρ) c hcρ hdc (by fun_prop) (hds c hcb).differentiableAt]
      simp [logDeriv_apply]
    change _ = (logDeriv (dslope f ρ * u) c).re + _
    rw [e1, logDeriv_mul c hdc (hu0 c hcb) (hds c hcb).differentiableAt (hud c).differentiableAt,
      logDeriv_apply u, (hud c).deriv, huc]
    have e2 : (-(starRingEnd ℂ) (ρ - c) / (R : ℂ) / R) = (((R ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (c - ρ) := by
      push_cast; simp only [map_sub]; field_simp; ring
    rw [e2, add_re, add_re, re_ofReal_mul, conj_re, sub_re]
    ring

theorem blaschke_term_nonneg {c ρ : ℂ} {R : ℝ} (hρ : ρ ∈ ball c R) (h : ρ.re ≤ c.re) :
    0 ≤ ((c - ρ)⁻¹).re - (c.re - ρ.re) / R ^ 2 := by
  rw [mem_ball', dist_eq_norm] at hρ
  rcases eq_or_ne (c - ρ) 0 with h0 | h0
  · have := congrArg Complex.re h0
    rw [sub_re, zero_re] at this
    simp [h0, this]
  · have hp := norm_pos_iff.2 h0
    rw [inv_re, sub_re, sub_nonneg, Complex.normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)

theorem log_div_anti {M a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbM : b ≤ M) : Real.log (M / b) ≤ Real.log (M / a) := by
  have hb := ha.trans_le hab
  have hM := hb.trans_le hbM
  exact Real.log_le_log (by positivity) (by gcongr)

/-- The bound with the radius `r < R`. Each division multiplies the size at the centre by at least `R / r`, so there
are at most `n` of them. -/
theorem neg_re_logDeriv_le_aux {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (n : ℕ) :
    ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall c R) → f c ≠ 0 → (∀ z ∈ closedBall c R, ‖f z‖ ≤ M) →
      (∀ z ∈ closedBall c R, f z = 0 → z.re ≤ c.re) → M < ‖f c‖ * (R / r) ^ n →
      -(logDeriv f c).re ≤ 2 * Real.log (M / ‖f c‖) / r := by
  have hR := hr.trans hrR
  have hcb : c ∈ closedBall c R := mem_closedBall_self hR.le
  induction n with
  | zero => intro f _ _ hM _ h; linarith [hM c hcb, pow_zero (R / r), mul_one ‖f c‖]
  | succ n ih =>
    intro f hf hc hM hleft hn
    have hsub : ball c r ⊆ closedBall c R := (ball_subset_ball hrR.le).trans ball_subset_closedBall
    by_cases hz : ∃ ρ ∈ ball c r, f ρ = 0
    · obtain ⟨ρ, hρ, hfρ⟩ := hz
      have hρR := ball_subset_ball hrR.le hρ
      obtain ⟨g, hg, hgM, hgf, -, hgc, hlog⟩ := exists_div_blaschke hR hf hc hM hρR hfρ
      have hgc0 : g c ≠ 0 := fun h => hc (hgf c hcb h)
      have hfp := norm_pos_iff.2 hc
      have hle : ‖f c‖ * (R / r) ≤ ‖g c‖ := by
        rw [mem_ball', dist_eq_norm] at hρ
        rw [← mul_div_assoc, ← hgc, div_le_iff₀ hr]
        gcongr
      have hle' : ‖f c‖ ≤ ‖g c‖ :=
        (le_mul_of_one_le_right hfp.le ((one_le_div hr).2 hrR.le)).trans hle
      have h1 := ih g hg hgc0 hgM (fun z hz h => hleft z hz (hgf z hz h)) (hn.trans_le (by
        rw [pow_succ', ← mul_assoc]; gcongr))
      have h2 := blaschke_term_nonneg hρR (hleft ρ (hsub hρ) hfρ)
      have h3 : 2 * Real.log (M / ‖g c‖) / r ≤ 2 * Real.log (M / ‖f c‖) / r := by
        have := log_div_anti hfp hle' (hgM c hcb)
        gcongr
      linarith
    · push Not at hz
      have h1 := norm_logDeriv_le_of_ne_zero hr (hf.differentiableOn.mono hsub) hz (fun z hz => hM z (hsub hz))
      linarith [neg_le_abs (logDeriv f c).re, abs_re_le_norm (logDeriv f c)]

theorem neg_re_logDeriv_le_empty {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M)
    (hleft : ∀ z ∈ closedBall c R, f z = 0 → z.re ≤ c.re) :
    -(logDeriv f c).re ≤ 2 * Real.log (M / ‖f c‖) / R := by
  have ht : Filter.Tendsto (fun r : ℝ => 2 * Real.log (M / ‖f c‖) / r) (nhdsWithin R (Set.Iio R))
      (nhds (2 * Real.log (M / ‖f c‖) / R)) :=
    (tendsto_const_nhds.div Filter.tendsto_id hR.ne').mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  have hfp := norm_pos_iff.2 hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / ‖f c‖) ((one_lt_div hr.1).2 hr.2)
  refine neg_re_logDeriv_le_aux hr.1 hr.2 n f hf hc hM hleft ?_
  rwa [div_lt_iff₀' hfp] at hn

/-- Let `f` be analytic and at most `M` in size on a disc round `c`, with no zero to the right of `c`. Then every
finite set of zeros in the open disc lowers the bound of `-Re (f' / f) c`. -/
theorem neg_re_logDeriv_le {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (hleft : ∀ z ∈ closedBall c R, f z = 0 → z.re ≤ c.re)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ ball c R ∧ f ρ = 0) :
    -(logDeriv f c).re ≤ 2 * Real.log (M / ‖f c‖) / R - ∑ ρ ∈ Z, (((c - ρ)⁻¹).re - (c.re - ρ.re) / R ^ 2) := by
  classical
  have hcb : c ∈ closedBall c R := mem_closedBall_self hR.le
  induction Z using Finset.induction_on generalizing f with
  | empty => simpa using neg_re_logDeriv_le_empty hR hf hc hM hleft
  | insert ρ Z hρZ ih =>
    obtain ⟨hρ, hfρ⟩ := hZ ρ (Finset.mem_insert_self _ _)
    obtain ⟨g, hg, hgM, hgf, hfg, hgc, hlog⟩ := exists_div_blaschke hR hf hc hM hρ hfρ
    have hgc0 : g c ≠ 0 := fun h => hc (hgf c hcb h)
    have hfp := norm_pos_iff.2 hc
    have hle : ‖f c‖ ≤ ‖g c‖ := by
      rw [mem_ball', dist_eq_norm] at hρ
      refine le_of_mul_le_mul_right ?_ hR
      rw [← hgc]
      gcongr
    have h1 := ih hg hgc0 hgM (fun z hz h => hleft z hz (hgf z hz h)) (fun z hz =>
      ⟨(hZ z (Finset.mem_insert_of_mem hz)).1,
        hfg z (fun h => hρZ (h ▸ hz)) (hZ z (Finset.mem_insert_of_mem hz)).2⟩)
    have h3 : 2 * Real.log (M / ‖g c‖) / R ≤ 2 * Real.log (M / ‖f c‖) / R := by
      have := log_div_anti hfp hle (hgM c hcb)
      gcongr
    rw [Finset.sum_insert hρZ]
    linarith

end ClassicalZeroFree
