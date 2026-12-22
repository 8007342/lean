import Mathlib

open Filter Topology ContDiff

namespace SmoothExtension

/-- For every `n` there is a smooth function with compact support that equals `x ^ n` near 0. -/
theorem exists_cut_monomial (n : ℕ) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ =ᶠ[𝓝 0] fun x => x ^ n := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => x ^ n * χ x, (contDiff_id.pow n).mul χ.contDiff, χ.hasCompactSupport.mul_left, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [hx]

/-- Each derivative of a smooth function with compact support is bounded. -/
theorem exists_bound_iteratedDeriv {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ x, |iteratedDeriv k φ x| ≤ B := by
  obtain ⟨B, hB⟩ := (h.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hc.iteratedFDeriv k)
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun x => ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hB x

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One term of the series: its `n`-th derivative at 0 is `c`, all others there are 0, and its derivatives of order
less than `n` are at most `2⁻ⁿ` everywhere. -/
theorem exists_term (n : ℕ) (c : F) : ∃ t : ℝ → F, ContDiff ℝ ∞ t ∧
    (∀ k < n, ∀ x, ‖iteratedDeriv k t x‖ ≤ (1 / 2) ^ n) ∧ (∀ k, ∃ B, ∀ x, ‖iteratedDeriv k t x‖ ≤ B) ∧
    ∀ k, iteratedDeriv k t 0 = if k = n then c else 0 := by
  obtain ⟨φ, hφ, hc, h0⟩ := exists_cut_monomial n
  choose B hB0 hB using exists_bound_iteratedDeriv hφ hc
  let S := ∑ k ∈ Finset.range n, B k
  have hS : ∀ k < n, B k ≤ S := fun k hk =>
    Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_range.2 hk)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hB0 i
  let M : ℝ := 1 + 2 ^ n * (S * ‖c‖)
  have hM1 : 1 ≤ M := by simp only [M]; linarith [show 0 ≤ 2 ^ n * (S * ‖c‖) by positivity]
  have hM0 : 0 < M := by linarith
  let a : ℝ := (M ^ n * n.factorial)⁻¹
  have ha : 0 < a := by positivity
  have hφM : ContDiff ℝ ∞ fun x => φ (M * x) := hφ.comp (contDiff_const.mul contDiff_id)
  have hs : ContDiff ℝ ∞ fun x => a * φ (M * x) := contDiff_const.mul hφM
  have hd : ∀ k x, iteratedDeriv k (fun x => (a * φ (M * x)) • c) x = (a * (M ^ k * iteratedDeriv k φ (M * x))) • c := by
    intro k x
    rw [iteratedDeriv_smul_const (hs.contDiffAt.of_le (by exact_mod_cast le_top)), iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul (hφ.of_le (by exact_mod_cast le_top))]
  have hn : ∀ k x, ‖iteratedDeriv k (fun x => (a * φ (M * x)) • c) x‖ ≤ a * (M ^ k * B k) * ‖c‖ := by
    intro k x
    rw [hd, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha, abs_mul, abs_of_pos (pow_pos hM0 k)]
    gcongr
    exact hB k _
  refine ⟨fun x => (a * φ (M * x)) • c, hs.smul contDiff_const, fun k hk x => (hn k x).trans ?_, fun k => ⟨_, hn k⟩,
    fun k => ?_⟩
  · have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
    have hpow : M ^ k * M ≤ M ^ n := by rw [← pow_succ]; exact pow_le_pow_right₀ hM1 hk
    have h1 : a * M ^ k ≤ M⁻¹ := by
      simp only [a]
      rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hM0]
      calc M ^ k * M ≤ M ^ n * 1 := by linarith
        _ ≤ M ^ n * n.factorial := by gcongr
    calc a * (M ^ k * B k) * ‖c‖ = a * M ^ k * (B k * ‖c‖) := by ring
      _ ≤ M⁻¹ * (S * ‖c‖) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right (hS k hk) (norm_nonneg c))
            (mul_nonneg (hB0 k) (norm_nonneg c)) (by positivity)
      _ ≤ (1 / 2) ^ n := by
          rw [inv_mul_le_iff₀ hM0, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          simp only [M]; linarith
  · have hloc : (fun x => (a * φ (M * x)) • c) =ᶠ[𝓝 0] fun x => ((n.factorial : ℝ)⁻¹ * x ^ n) • c := by
      have ht : Tendsto (fun x : ℝ => M * x) (𝓝 0) (𝓝 0) := by
        have := (continuous_const_mul M).tendsto (0 : ℝ)
        rwa [mul_zero] at this
      filter_upwards [ht.eventually h0] with x hx
      rw [hx, mul_pow]
      congr 1
      simp only [a]
      field_simp
    rw [hloc.iteratedDeriv_eq, iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]
    split_ifs with h
    · rw [inv_mul_cancel₀ (by positivity), one_smul]
    · simp

end SmoothExtension
