import LeanBoard.Proofs.MertensSecond


open Filter Topology

namespace Mertens

/-- The correction term `log (1 - 1 / p) + 1 / p` at a prime, and zero elsewhere. -/
noncomputable def logCorr (k : ℕ) : ℝ := if k.Prime then Real.log (1 - 1 / (k : ℝ)) + 1 / (k : ℝ) else 0

lemma abs_logCorr_le (k : ℕ) : |logCorr k| ≤ 2 * (1 / (k : ℝ) ^ 2) := by
  unfold logCorr
  split_ifs with hk
  · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.two_le
    have hx0 : 0 < 1 / (k : ℝ) := by positivity
    have hx : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    have h := Real.abs_log_sub_add_sum_range_le (x := 1 / (k : ℝ)) (by rw [abs_of_pos hx0]; linarith) 1
    rw [abs_of_pos hx0] at h
    have e : 1 / (k : ℝ) ^ 2 = (1 / (k : ℝ)) ^ 2 := by rw [one_div_pow]
    rw [e]
    generalize 1 / (k : ℝ) = y at *
    have h' : |Real.log (1 - y) + y| ≤ y ^ 2 / (1 - y) := by simpa [add_comm] using h
    refine h'.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg y]
  · rw [abs_zero]
    positivity

lemma summable_logCorr : Summable logCorr :=
  Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left 2) abs_logCorr_le

lemma tendsto_sum_logCorr :
    Tendsto (fun x : ℝ => ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
      atTop (𝓝 (∑' k, logCorr k)) := by
  have h := (summable_logCorr.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).comp
    (tendsto_nat_floor_atTop (α := ℝ))
  refine h.congr fun x => ?_
  rw [Finset.sum_filter]
  change ∑ k ∈ Finset.range (⌊x⌋₊ + 1), logCorr k = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, logCorr k
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
  · simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · have : k = 0 := by
      simp only [Finset.mem_Ioc, Finset.mem_range] at *
      omega
    simp [this, logCorr, Nat.not_prime_zero]

/-- The product of `1 - 1 / p` over the primes `p ≤ x`, times `log x`, tends to a positive number as `x` grows. -/
theorem mertens_third : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun x : ℝ => Real.log x * ∏ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))) atTop (𝓝 c) := by
  obtain ⟨M, C, hM⟩ := mertens_second
  have h1 : Tendsto (fun x : ℝ => ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, 1 / (p : ℝ) - Real.log (Real.log x) - M)
      atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop 2).mono hM) (Real.tendsto_log_atTop.const_div_atTop C)
  refine ⟨Real.exp (∑' k, logCorr k - 0 - M), Real.exp_pos _, ?_⟩
  refine ((Real.continuous_exp.tendsto _).comp ((tendsto_sum_logCorr.sub h1).sub_const M)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hpos : ∀ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have h2 : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hp).2.one_lt
    rw [sub_pos, div_lt_one (by linarith)]
    exact h2
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [← Real.exp_log (mul_pos hl (Finset.prod_pos hpos)),
    Real.log_mul hl.ne' (Finset.prod_pos hpos).ne', Real.log_prod fun p hp => (hpos p hp).ne']
  simp only [Function.comp_apply, Finset.sum_add_distrib]
  congr 1
  ring

end Mertens
