import LeanBoard.Proofs.ZeroFreeRegion.LogBound

namespace ZeroFreeRegion

/-- The logarithm of a number that is at least 3 is more than 1. -/
theorem one_lt_log {t : ℝ} (ht : 3 ≤ t) : 1 < Real.log t := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- Close to the line `Re s = 1`, the derivative of zeta is at most a constant times `(log |Im s|) ^ 2`. -/
theorem norm_deriv_zeta_le_log_sq : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 3 ≤ |s.im| → 1 - 1 / (16 * Real.log |s.im|) ≤ s.re →
    s.re ≤ 2 → ‖deriv riemannZeta s‖ ≤ C * Real.log |s.im| ^ 2 := by
  obtain ⟨C, hC, h⟩ := norm_zeta_le_log
  refine ⟨64 * C, by positivity, fun s ht hσ hσ2 => ?_⟩
  have hL := one_lt_log ht
  set L := Real.log |s.im| with hLdef
  have hL0 : 0 < L := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / (32 * L) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    linarith
  have e16 : 1 / (16 * L) = 2 * r := by rw [hr]; field_simp; norm_num
  have e8 : 1 / (4 * (2 * L)) = 4 * r := by rw [hr]; field_simp; norm_num
  have him : ∀ z ∈ Metric.closedBall s r, |s.im| - r ≤ |z.im| ∧ |z.im| ≤ |s.im| + r ∧ |z.re - s.re| ≤ r := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    have h1 := (Complex.abs_im_le_norm (z - s)).trans hz
    have h2 := (Complex.abs_re_le_norm (z - s)).trans hz
    rw [Complex.sub_im] at h1
    have h3 := abs_sub_abs_le_abs_sub z.im s.im
    have h4 := abs_sub_abs_le_abs_sub s.im z.im
    rw [abs_sub_comm s.im] at h4
    exact ⟨by linarith, by linarith, h2⟩
  have hd : DiffContOnCl ℂ riemannZeta (Metric.ball s r) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball _ hr0.ne'] at hz
    refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
    rintro rfl
    have := (him 1 hz).1
    simp at this
    linarith
  have hb : ∀ z ∈ Metric.sphere s r, ‖riemannZeta z‖ ≤ C * (2 * L) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := him z (Metric.sphere_subset_closedBall hz)
    have hz2 : 2 ≤ |z.im| := by linarith
    have hlog : Real.log |z.im| ≤ 2 * L := by
      have := Real.log_le_log (by linarith) (by nlinarith : |z.im| ≤ |s.im| ^ 2)
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hpos : 0 < Real.log |z.im| := Real.log_pos (by linarith)
    have h4 : 1 / (4 * (2 * L)) ≤ 1 / (4 * Real.log |z.im|) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    obtain ⟨h5, h6⟩ := abs_le.1 h3
    exact (h z hz2 (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left hlog hC.le)
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hd hb).trans_eq ?_
  rw [hr]
  field_simp
  norm_num

end ZeroFreeRegion
