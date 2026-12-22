import LeanBoard.Proofs.ZeroFreeRegion.LogBound

open Complex

namespace ZeroFreeRegion

/-- The inequality of Mertens, for zeta. -/
theorem one_le_zeta_product {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + x)‖ ^ 3 * ‖riemannZeta (1 + x + I * y)‖ ^ 4 * ‖riemannZeta (1 + x + 2 * I * y)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (N := 1) 1 hx y
  simpa only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq, norm_mul,
    norm_pow] using h

/-- To the right of `Re s = 1`, zeta is not too small: the inequality `3 + 4 cos θ + cos 2θ ≥ 0` at work. -/
theorem lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| → 1 < s.re → s.re ≤ 2 →
    c * (s.re - 1) ^ 3 ≤ ‖riemannZeta s‖ ^ 4 * Real.log |s.im| := by
  obtain ⟨C, hC, h⟩ := norm_zeta_le_log
  obtain ⟨K, hK⟩ : ∃ K, K = ∑' n : ℕ, (n + 1 : ℝ) ^ (-1 - 1 : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ tsum_nonneg fun n => by positivity
  have hA : 0 < 1 + 2 * K := by positivity
  refine ⟨1 / ((1 + 2 * K) ^ 3 * (2 * C)), by positivity, fun s ht h1 h2 => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s.re - 1 := ⟨_, rfl⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have hp := one_le_zeta_product hx0 s.im
  have es : (1 + x + I * s.im : ℂ) = s := by apply Complex.ext <;> simp [hx]
  rw [es] at hp
  have b1 : ‖riemannZeta (1 + x)‖ ≤ (1 + 2 * K) / x := by
    have hne : (1 + x : ℂ) ≠ 1 := by simpa using hx0.ne'
    have h3 := ZetaZeros.norm_zeta_le one_pos (s := 1 + x) (by simpa using hx0.le) hne
    rw [← hK, add_sub_cancel_left, norm_real, Real.norm_of_nonneg hx0.le] at h3
    have h4 : ‖(1 + x : ℂ)‖ ≤ 2 := by
      rw [show (1 + x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    refine h3.trans ?_
    rw [le_div_iff₀ hx0, add_mul, inv_mul_cancel₀ hx0.ne']
    have h5 : ‖(1 + x : ℂ)‖ * K * x ≤ 2 * K * 1 := by
      gcongr
      linarith
    linarith
  have b2 : ‖riemannZeta (1 + x + 2 * I * s.im)‖ ≤ 2 * C * Real.log |s.im| := by
    have eim : (1 + x + 2 * I * s.im : ℂ).im = 2 * s.im := by simp
    have ere : (1 + x + 2 * I * s.im : ℂ).re = s.re := by simp [hx]
    have h3 := h (1 + x + 2 * I * s.im)
    rw [eim, ere, abs_mul, abs_two] at h3
    have h4 : 0 < Real.log (2 * |s.im|) := Real.log_pos (by linarith)
    have h5 : 0 < 1 / (4 * Real.log (2 * |s.im|)) := by positivity
    refine (h3 (by linarith) (by linarith) (by linarith)).trans ?_
    have h6 := Real.log_le_log (by linarith) (by nlinarith : 2 * |s.im| ≤ |s.im| ^ 2)
    rw [Real.log_pow, Nat.cast_ofNat] at h6
    nlinarith
  have hq : 1 ≤ ((1 + 2 * K) / x) ^ 3 * ‖riemannZeta s‖ ^ 4 * (2 * C * Real.log |s.im|) := by
    refine hp.trans ?_
    gcongr
  rw [← hx, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have e : ((1 + 2 * K) / x) ^ 3 * ‖riemannZeta s‖ ^ 4 * (2 * C * Real.log |s.im|) =
      ‖riemannZeta s‖ ^ 4 * Real.log |s.im| * ((1 + 2 * K) ^ 3 * (2 * C)) / x ^ 3 := by
    field_simp
  rwa [e, le_div_iff₀ (by positivity), one_mul] at hq

end ZeroFreeRegion
