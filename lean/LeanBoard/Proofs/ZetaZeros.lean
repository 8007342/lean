import LeanBoard.Proofs.ZetaZeros.Growth
import LeanBoard.Proofs.ZetaZeros.AtTwo
import LeanBoard.Proofs.ZetaZeros.Count

/-!
# The zeta function has at most `C log T` zeros near height `T`

Jensen's bound in a disc round `2 + iT`: zeta is at least 1/3 in size at the centre, and at most a constant times `T`
on the edge, which stays to the right of `Re s = 1/8`.
-/

open Complex Set Metric

namespace ZetaZeros

/-- One constant `C` works for every height `T ≥ 2`: the zeros `s` of the Riemann zeta function with `1/2 ≤ Re s` and
`|Im s - T| ≤ 1/2` are finite in number, and there are at most `C log T` of them. Each zero is counted once. -/
theorem zeta_zeros_near_height : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    {s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}.Finite ∧
      ({s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}.ncard : ℝ) ≤ C * Real.log T := by
  let S : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-(1 / 8 : ℝ) - 1)
  have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
  let A : ℝ := 3 * (4 + 3 * S)
  have hA : 1 ≤ A := by simp only [A]; linarith
  let L : ℝ := Real.log ((15 / 8) / (7 / 4))
  have hL : 0 < L := Real.log_pos (by norm_num)
  refine ⟨(Real.log A / Real.log 2 + 1) / L, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  let c : ℂ := ⟨2, T⟩
  have hcz : 1 / 3 ≤ ‖riemannZeta c‖ := one_third_le_norm_zeta rfl
  have ball : ∀ z ∈ closedBall c (15 / 8), 1 / 8 ≤ z.re ∧ 1 / 8 ≤ z.im ∧ ‖z‖ ≤ 3 * T := by
    intro z hz
    have hz' : ‖z - c‖ ≤ 15 / 8 := by simpa [dist_eq_norm] using hz
    have h1 := (abs_le.1 ((abs_re_le_norm (z - c)).trans hz')).1
    have h2 := (abs_le.1 ((abs_im_le_norm (z - c)).trans hz')).1
    simp only [sub_re, sub_im, c] at h1 h2
    refine ⟨by linarith, by linarith, ?_⟩
    have h3 : ‖c‖ ≤ 2 + T := by
      have := norm_le_abs_re_add_abs_im c
      simpa [c, abs_of_pos hT0] using this
    have h4 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
    linarith
  have hne : ∀ z ∈ closedBall c (15 / 8), z ≠ 1 := by
    rintro z hz rfl
    have := (ball 1 hz).2.1
    norm_num at this
  have hf : AnalyticOnNhd ℂ riemannZeta (closedBall c (15 / 8)) := by
    have h : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
      differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton
    exact h.mono fun z hz => hne z hz
  have hb : ∀ z ∈ sphere c (15 / 8), ‖riemannZeta z‖ ≤ (4 + 3 * S) * T := by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    obtain ⟨h1, h2, h3⟩ := ball z hz'
    have h4 : 1 / 8 ≤ ‖z - 1‖ := by
      have := abs_im_le_norm (z - 1)
      simp only [sub_im, one_im, sub_zero] at this
      exact h2.trans ((le_abs_self _).trans this)
    have h5 : ‖z - 1‖⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h6 := norm_zeta_le (by norm_num : (0 : ℝ) < 1 / 8) h1 (hne z hz')
    have h7 : ‖z‖ * S ≤ 3 * T * S := mul_le_mul_of_nonneg_right h3 hS
    change _ ≤ _ + ‖z‖ * S at h6
    nlinarith
  have hsub : {s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2} ⊆ closedBall c (7 / 4) := by
    rintro s ⟨hs0, hs1, hs2⟩
    have hs3 : s.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 h) hs0
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, normSq_apply]
    simp only [sub_re, sub_im, c]
    obtain ⟨h1, h2⟩ := abs_le.1 hs2
    nlinarith
  have hM : 1 ≤ (4 + 3 * S) * T := by nlinarith
  obtain ⟨hfin, hcount⟩ := ncard_zeros_le (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num) hM hf
    (fun h => by rw [h, norm_zero] at hcz; norm_num at hcz) hb hsub fun s hs => hs.1
  refine ⟨hfin, hcount.trans ?_⟩
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hq : Real.log ((4 + 3 * S) * T / ‖riemannZeta c‖) ≤ Real.log A + Real.log T := by
    rw [← Real.log_mul (by linarith) hT0.ne']
    have hp : 0 < ‖riemannZeta c‖ := by linarith
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hp]
    have : 0 ≤ (4 + 3 * S) * T := by positivity
    simp only [A]
    nlinarith
  have hA' : Real.log A ≤ Real.log A / Real.log 2 * Real.log T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]
    exact mul_le_mul_of_nonneg_left lT (Real.log_nonneg hA)
  calc _ ≤ (Real.log A + Real.log T) / L := by gcongr
    _ ≤ (Real.log A / Real.log 2 * Real.log T + Real.log T) / L := by gcongr
    _ = _ := by ring

end ZetaZeros
