import LeanBoard.Proofs.ClassicalZeroFree.Local
import LeanBoard.Proofs.ClassicalZeroFree.Zeta

/-!
# The zero-free region of de la Vallée-Poussin

Suppose `β + it` is a zero. At `σ = 1 + a / log t` the pole at 1 gives `3 / (σ - 1)`, the zero takes away `4 / (σ - β)`, and
everything
else is at most a constant times `log t`. The sum is not negative, so `β` cannot be too close to 1.
-/

open Complex Metric

namespace ClassicalZeroFree

/-- A small constant beats a constant and a logarithm. -/
lemma exists_small (K : ℝ) (hK : 0 ≤ K) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 8 ∧ a * (K + 40) + 20 * (a * Real.log (1 / a)) ≤ 1 / 2 := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / (2 * (K + 80)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbK : b * (K + 80) = 1 / 2 := by rw [hb]; field_simp
  have hb1 : b ≤ 1 / 160 := by nlinarith [mul_nonneg hb0.le hK]
  have hlog : Real.log (1 / b ^ 2) ≤ 2 * (1 / b) := by
    have h := Real.log_le_self (x := 1 / b) (by positivity)
    have h2 : Real.log (1 / b ^ 2) = 2 * Real.log (1 / b) := by
      rw [← one_div_pow, Real.log_pow]; norm_num
    linarith
  have h3 : b ^ 2 * Real.log (1 / b ^ 2) ≤ 2 * b := by
    calc b ^ 2 * Real.log (1 / b ^ 2) ≤ b ^ 2 * (2 * (1 / b)) := by gcongr
      _ = 2 * b := by field_simp
  refine ⟨b ^ 2, by positivity, by nlinarith, ?_⟩
  have h4 : b ^ 2 * (K + 40) ≤ b * (K + 40) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  linarith

/-- The part of the argument that is about real numbers only. -/
lemma real_contradiction {K a L d : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hL : 1 ≤ L) (hd : 0 < d)
    (hsmall : a * (K + 40) + 20 * (a * Real.log (1 / a)) ≤ 1 / 2) (ha8 : a ≤ 1 / 8)
    (hdle : d ≤ 9 / 8 * (a / L)) (h : 4 / d ≤ 3 * (L / a) + K + 40 * L + 20 * Real.log (1 / a)) : False := by
  have hL0 : 0 < L := by linarith
  have hq : 0 < L / a := by positivity
  have h1 : 32 / 9 * (L / a) ≤ 4 / d := by
    calc 32 / 9 * (L / a) = 4 / (9 / 8 * (a / L)) := by field_simp; norm_num
      _ ≤ 4 / d := by gcongr
  have hlog : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have h2 : K + 40 * L + 20 * Real.log (1 / a) ≤ 1 / 2 * (L / a) := by
    calc K + 40 * L + 20 * Real.log (1 / a) ≤ (K + 40 + 20 * Real.log (1 / a)) * L := by
          nlinarith [mul_nonneg hK (sub_nonneg.2 hL), mul_nonneg hlog (sub_nonneg.2 hL)]
      _ = (a * (K + 40) + 20 * (a * Real.log (1 / a))) * (L / a) := by field_simp
      _ ≤ 1 / 2 * (L / a) := by gcongr
  linarith

/-- The local lemma for zeta in a disc of radius 1/2. -/
lemma neg_re_logDeriv_zeta_le {C : ℝ} (hC : 1 ≤ C) {s : ℂ} (h3 : 3 ≤ |s.im|) (h1 : 1 < s.re)
    (hdisc : (∀ z ∈ closedBall s (1 / 2), z ≠ 1 ∧ ‖riemannZeta z‖ ≤ C * |s.im|) ∧
      (s.re - 1) / C ≤ ‖riemannZeta s‖)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ ball s (1 / 2) ∧ riemannZeta ρ = 0) :
    -(logDeriv riemannZeta s).re ≤ 4 * Real.log (C * |s.im| / ((s.re - 1) / C)) -
      ∑ ρ ∈ Z, (((s - ρ)⁻¹).re - (s.re - ρ.re) / (1 / 2) ^ 2) := by
  have hC0 : 0 < C := by linarith
  have hx : 0 < s.re - 1 := by linarith
  have ht : 0 < |s.im| := by linarith
  have han : AnalyticOnNhd ℂ riemannZeta (closedBall s (1 / 2)) := by
    have : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz ↦
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact (this.analyticOnNhd isOpen_compl_singleton).mono fun z hz ↦ (hdisc.1 z hz).1
  have hmain := neg_re_logDeriv_le (by norm_num : (0 : ℝ) < 1 / 2) han
    (riemannZeta_ne_zero_of_one_le_re h1.le) (fun z hz ↦ (hdisc.1 z hz).2)
    (fun z _ h0 ↦ by
      by_contra hlt
      exact riemannZeta_ne_zero_of_one_le_re (by linarith) h0) Z hZ
  have hpos : 0 < (s.re - 1) / C := by positivity
  have hn : 0 < ‖riemannZeta s‖ := hpos.trans_le hdisc.2
  have hlog : Real.log (C * |s.im| / ‖riemannZeta s‖) ≤ Real.log (C * |s.im| / ((s.re - 1) / C)) := by
    apply Real.log_le_log (by positivity)
    gcongr
    exact hdisc.2
  linarith

/-- The logarithm that comes out of the local lemma. -/
lemma log_bound {C a L T : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hL : 1 ≤ L) (hT : 0 < T) :
    Real.log (C * T / (a / L / C)) ≤ 2 * Real.log C + Real.log T + L + Real.log (1 / a) := by
  have hC0 : 0 < C := by linarith
  have hL0 : 0 < L := by linarith
  have h : C * T / (a / L / C) = C * C * T * L * (1 / a) := by field_simp
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_self hL0.le]

lemma re_add_im_mul_I_aux (x y : ℝ) : ((x : ℂ) + y * I).re = x := by simp

lemma im_add_im_mul_I_aux (x y : ℝ) : ((x : ℂ) + y * I).im = y := by simp

/-- There is `c > 0` such that the Riemann zeta function has no zero `s` with `|Im s| ≥ 3` and
`Re s ≥ 1 - c / log |Im s|`. -/
theorem classical_zero_free_region : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 3 ≤ |s.im| → 1 - c / Real.log |s.im| ≤ s.re →
    riemannZeta s ≠ 0 := by
  obtain ⟨C₀, hC₀, hpole⟩ := neg_re_logDeriv_zeta_le_pole
  obtain ⟨C, hC, hdisc⟩ := zeta_in_disc
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hK : 0 ≤ 3 * C₀ + 40 * Real.log C + 12 := by positivity
  obtain ⟨a, ha, ha8, hsmall⟩ := exists_small _ hK
  refine ⟨a / 8, by positivity, fun s ht hβ h0 ↦ ?_⟩
  have hβ1 : s.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 h) h0
  have ht0 : 0 < |s.im| := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log |s.im| := ⟨_, rfl⟩
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le ht0]
    linarith [Real.exp_one_lt_d9]
  rw [← hLdef] at hβ
  have hL0 : 0 < L := by linarith
  have hx : 0 < a / L := by positivity
  have hx8 : a / L ≤ 1 / 8 := (div_le_self ha.le hL).trans ha8
  have hc : a / 8 / L = a / L / 8 := by ring
  rw [hc] at hβ
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + a / L - s.re := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  have hσ : 1 < 1 + a / L := by linarith
  have h341 := three_four_one hσ s.im
  have hp := hpole (1 + a / L) hσ (by linarith)
  -- the two centres
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = ((1 + a / L : ℝ) : ℂ) + s.im * I := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = ((1 + a / L : ℝ) : ℂ) + (2 * s.im : ℝ) * I := ⟨_, rfl⟩
  rw [← hu, ← hv] at h341
  have hure : u.re = 1 + a / L := by rw [hu, re_add_im_mul_I_aux]
  have huim : u.im = s.im := by rw [hu, im_add_im_mul_I_aux]
  have hvre : v.re = 1 + a / L := by rw [hv, re_add_im_mul_I_aux]
  have hvim : |v.im| = 2 * |s.im| := by rw [hv, im_add_im_mul_I_aux, abs_mul, abs_two]
  have hus : u - s = (d : ℂ) := by
    apply Complex.ext
    · rw [sub_re, hure, ofReal_re, hd]
    · rw [sub_im, huim, ofReal_im, sub_self]
  have h1 := neg_re_logDeriv_zeta_le hC (s := u) (by rwa [huim]) (by rwa [hure])
    (hdisc u (by rwa [huim]) (by rwa [hure]) (by rw [hure]; linarith)) {s} (by
      intro ρ hρ
      rw [Finset.mem_singleton] at hρ
      subst hρ
      refine ⟨?_, h0⟩
      rw [mem_ball', dist_eq_norm, hus, norm_real, Real.norm_of_nonneg hd0.le]
      linarith)
  have h2 := neg_re_logDeriv_zeta_le hC (s := v) (by rw [hvim]; linarith) (by rwa [hvre])
    (hdisc v (by rw [hvim]; linarith) (by rwa [hvre]) (by rw [hvre]; linarith)) ∅ (by simp)
  rw [Finset.sum_singleton, hus, ← ofReal_inv, ofReal_re, hure, huim, ← hd, add_sub_cancel_left] at h1
  rw [Finset.sum_empty, hvre, hvim, add_sub_cancel_left] at h2
  rw [add_sub_cancel_left, one_div_div] at hp
  have l1 := log_bound hC ha hL ht0
  have l2 := log_bound hC ha hL (T := 2 * |s.im|) (by linarith)
  rw [Real.log_mul two_ne_zero ht0.ne'] at l2
  rw [← hLdef] at l1 l2
  have hlog2 := Real.log_two_lt_d9
  refine real_contradiction hK ha hL hd0 hsmall ha8 (by linarith) ?_
  rw [div_eq_mul_inv]
  have hd1 : d ≤ 9 / 64 := by linarith
  have e1 : 0 ≤ 3 * (L / a + C₀) + 4 * -(logDeriv riemannZeta u).re + -(logDeriv riemannZeta v).re := by linarith
  have e2 : d / (1 / 2) ^ 2 = 4 * d := by ring
  rw [e2] at h1
  linarith

end ClassicalZeroFree
