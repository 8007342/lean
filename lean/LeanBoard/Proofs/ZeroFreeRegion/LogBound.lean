import LeanBoard.Proofs.ZetaZeros.Growth

open Complex ZetaZeros

namespace ZeroFreeRegion

/-- One step of the comparison of `∑ n ^ (-σ - 1)` with a telescoping sum. -/
theorem rpow_step {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m) :
    σ * (m + 1) ^ (-σ - 1) ≤ m ^ (-σ) - (m + 1) ^ (-σ) := by
  have hm1 : 0 < m + 1 := by linarith
  have hu : 0 < m / (m + 1) := by positivity
  have h1 : 1 + σ / (m + 1) ≤ (m / (m + 1)) ^ (-σ) := by
    rw [Real.rpow_def_of_pos hu]
    have h2 := Real.add_one_le_exp (Real.log (m / (m + 1)) * -σ)
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hσ.le
    have h4 : σ * (m / (m + 1) - 1) = -(σ / (m + 1)) := by field_simp; ring
    linarith
  rw [Real.div_rpow hm.le hm1.le, le_div_iff₀ (by positivity)] at h1
  rw [Real.rpow_sub_one hm1.ne']
  have : (1 + σ / (m + 1)) * (m + 1) ^ (-σ) = (m + 1) ^ (-σ) + σ * ((m + 1) ^ (-σ) / (m + 1)) := by ring
  linarith

/-- The tail of `∑ n ^ (-σ - 1)` after `N`. -/
theorem tsum_tail_le {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 0 < N) :
    ∑' n : ℕ, (((n + N : ℕ) : ℝ) + 1) ^ (-σ - 1) ≤ (N : ℝ) ^ (-σ) / σ := by
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun k => ?_
  rw [le_div_iff₀ hσ, Finset.sum_mul]
  have h : ∀ n ∈ Finset.range k, (((n + N : ℕ) : ℝ) + 1) ^ (-σ - 1) * σ ≤
      ((n + N : ℕ) : ℝ) ^ (-σ) - ((n + 1 + N : ℕ) : ℝ) ^ (-σ) := by
    intro n _
    have h1 : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + N)
    have h2 := rpow_step hσ h1
    rw [show ((n + 1 + N : ℕ) : ℝ) = ((n + N : ℕ) : ℝ) + 1 by push_cast; ring]
    linarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_range_sub' (fun n : ℕ => ((n + N : ℕ) : ℝ) ^ (-σ))]
  have : 0 ≤ ((k + N : ℕ) : ℝ) ^ (-σ) := by positivity
  simpa using this

/-- The first `N` terms telescope. -/
theorem sum_term (N : ℕ) (s : ℂ) : ∑ n ∈ Finset.range N, term n s =
    (s - 1) * ∑ n ∈ Finset.range N, ((n + 1 : ℝ) : ℂ) ^ (-s) + (((N + 1 : ℝ) : ℂ) ^ (1 - s) - 1) := by
  have h := Finset.sum_range_sub (fun n : ℕ => ((n + 1 : ℝ) : ℂ) ^ (1 - s)) N
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simpa using h

/-- Zeta is a partial sum with two error terms. -/
theorem norm_zeta_le_sum {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) {N : ℕ} (hN : 0 < N) :
    ‖riemannZeta s‖ ≤ ∑ n ∈ Finset.range N, (n + 1 : ℝ) ^ (-s.re) + (N + 1 : ℝ) ^ (1 - s.re) / ‖s - 1‖ +
      ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
  have hne : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hp : 0 < ‖s - 1‖ := norm_pos_iff.2 hne
  have ht : ‖∑' n, term (n + N) s‖ ≤ ‖s - 1‖ * ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
    have hsum := (summable_nat_add_iff N).2 (summable_rpow hs)
    refine (tsum_of_norm_bounded (hsum.mul_left (‖s - 1‖ * ‖s‖)).hasSum
      fun n => norm_term_le (n + N) hs).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_tail_le hs hN) (by positivity)
  have e : riemannZeta s = ∑ n ∈ Finset.range N, ((n + 1 : ℝ) : ℂ) ^ (-s) +
      ((N + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + (∑' n, term (n + N) s) / (s - 1) := by
    rw [riemannZeta_eq_inv_sub_mul h1, ← one_add_tsum_term hs, ← (summable_term hs).sum_add_tsum_nat_add N,
      sum_term]
    field_simp
    ring
  rw [e]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  · rw [norm_div, norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, one_re]
  · rw [norm_div, div_le_iff₀ hp]
    linarith

/-- Close to the line `Re s = 1`, zeta is at most a constant times `log |Im s|`. -/
theorem norm_zeta_le_log : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ |s.im| → 1 - 1 / (4 * Real.log |s.im|) ≤ s.re → s.re ≤ 3 →
    ‖riemannZeta s‖ ≤ C * Real.log |s.im| := by
  refine ⟨50, by norm_num, fun s ht hσ hσ3 => ?_⟩
  set t := |s.im| with htdef
  set L := Real.log t with hLdef
  have hL : 0.69 ≤ L := by
    have := Real.log_le_log (by norm_num) ht
    have := Real.log_two_gt_d9
    linarith
  have hL0 : 0 < L := by linarith
  have hσ2 : 1 / 2 ≤ s.re := by
    have : 1 / (4 * L) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h1 : s ≠ 1 := by
    rintro rfl
    simp [htdef] at ht
    linarith
  have him : t ≤ ‖s - 1‖ := by simpa using abs_im_le_norm (s - 1)
  set N := ⌊t⌋₊ with hNdef
  have hNt : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
  have htN : t < N + 1 := Nat.lt_floor_add_one t
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast ht)
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hpow : ∀ x : ℝ, 1 ≤ x → x ≤ N + 1 → x ^ (1 - s.re) ≤ 3 := by
    intro x hx hxN
    have hx0 : 0 < x := by linarith
    have hlog : Real.log x ≤ 2 * L := by
      have := Real.log_le_log hx0 (by nlinarith : x ≤ t ^ 2)
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [Real.rpow_def_of_pos hx0]
    have h2 : Real.log x * (1 - s.re) ≤ 1 := by
      calc Real.log x * (1 - s.re) ≤ Real.log x * (1 / (4 * L)) :=
            mul_le_mul_of_nonneg_left (by linarith) hlog0
        _ ≤ 2 * L * (1 / (4 * L)) := mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = 1 / 2 := by field_simp; norm_num
        _ ≤ 1 := by norm_num
    have := Real.exp_le_exp.2 h2
    linarith [Real.exp_one_lt_d9]
  have hA : ∑ n ∈ Finset.range N, (n + 1 : ℝ) ^ (-s.re) ≤ 3 * (1 + L) := by
    have h2 : ∀ n ∈ Finset.range N, (n + 1 : ℝ) ^ (-s.re) ≤ 3 * ((n + 1 : ℝ))⁻¹ := by
      intro n hn
      have hn' : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hn).le
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      have h3 := hpow (n + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
      rw [show -s.re = (1 - s.re) - 1 by ring, Real.rpow_sub_one hn0.ne', div_eq_mul_inv]
      gcongr
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    have h4 := harmonic_le_one_add_log N
    rw [harmonic] at h4
    push_cast at h4
    have h5 : Real.log N ≤ L := Real.log_le_log (by linarith) hNt
    linarith
  have hB : (N + 1 : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [hpow (N + 1) (by linarith) le_rfl]
  have hD : ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) ≤ 24 := by
    have h2 : ‖s‖ ≤ 4 * N := by
      have := norm_le_abs_re_add_abs_im s
      rw [abs_of_pos (by linarith : 0 < s.re)] at this
      linarith
    have h3 : (N : ℝ) ^ (-s.re) / s.re ≤ 2 * (N : ℝ) ^ (-s.re) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ (N : ℝ) ^ (-s.re) := by positivity
      nlinarith
    have h4 : (N : ℝ) * (N : ℝ) ^ (-s.re) ≤ 3 := by
      have := hpow N (by linarith) (by linarith)
      rwa [show 1 - s.re = -s.re + 1 by ring, Real.rpow_add_one (by linarith), mul_comm] at this
    calc ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) ≤ 4 * N * (2 * (N : ℝ) ^ (-s.re)) := by gcongr
      _ = 8 * (N * (N : ℝ) ^ (-s.re)) := by ring
      _ ≤ 24 := by linarith
  have := norm_zeta_le_sum (by linarith : 0 < s.re) h1 (by omega : 0 < N)
  linarith

end ZeroFreeRegion
