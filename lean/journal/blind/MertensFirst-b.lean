import Mathlib

namespace Mertens

lemma log_fact (N : ℕ) : Real.log (N.factorial : ℝ) =
    ∑ p ∈ Finset.Ioc 0 N with p.Prime, (multiplicity p N.factorial : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  rw [Finsupp.sum_of_support_subset (s := (Finset.Ioc 0 N).filter Nat.Prime)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    first | rfl | rw [Nat.factorization_def _ (Finset.mem_filter.1 hp).2]
  · intro p hp
    have hp' : p ∈ N.factorial.primeFactors := hp
    have h1 := Nat.prime_of_mem_primeFactors hp'
    have h2 := Nat.dvd_of_mem_primeFactors hp'
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨h1.pos, (h1.dvd_factorial).1 h2⟩, h1⟩
  · intros; simp

lemma val_lower (N p : ℕ) (hp : p.Prime) :
    (N : ℝ) / p ≤ multiplicity p N.factorial + 1 := by
  have h1 : N / p ≤ multiplicity p N.factorial := by
    have h : p ^ (N / p) ∣ (p * (N / p)).factorial := by
      apply pow_dvd_of_le_emultiplicity
      rw [Nat.Prime.emultiplicity_factorial_mul hp]
      exact le_add_self
    exact (Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, Nat.factorial_pos _⟩).le_multiplicity_of_pow_dvd
      (h.trans (Nat.factorial_dvd_factorial (Nat.mul_div_le N p)))
  have h3 : (N : ℝ) / p < (N / p : ℕ) + 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.lt_floor_add_one _
  have h4 : ((N / p : ℕ) : ℝ) ≤ multiplicity p N.factorial := by exact_mod_cast h1
  linarith

lemma val_upper (N p : ℕ) (hp : p.Prime) :
    (multiplicity p N.factorial : ℝ) ≤ N * (1 / p + 2 / (p : ℝ) ^ 2) := by
  have h := Nat.Prime.sub_one_mul_multiplicity_factorial (n := N) hp
  have h1 : (p - 1) * multiplicity p N.factorial ≤ N := by omega
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : ((p : ℝ) - 1) * multiplicity p N.factorial ≤ N := by
    have : (((p - 1 : ℕ) : ℝ)) * multiplicity p N.factorial ≤ N := by exact_mod_cast h1
    rwa [Nat.cast_sub hp.one_le, Nat.cast_one] at this
  have h4 : 1 ≤ ((p : ℝ) - 1) * (1 / p + 2 / (p : ℝ) ^ 2) := by
    have : ((p : ℝ) - 1) * (1 / p + 2 / (p : ℝ) ^ 2) = 1 + (p - 2) / (p : ℝ) ^ 2 := by
      field_simp; ring
    rw [this]
    have : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
    linarith
  have h5 : (0 : ℝ) < p - 1 := by linarith
  refine le_of_mul_le_mul_left ?_ h5
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_left h4 hN]

lemma summ : Summable fun n : ℕ => 2 * Real.log n / (n : ℝ) ^ 2 := by
  have h : Summable fun n : ℕ => 4 * (n : ℝ) ^ (-(3 / 2) : ℝ) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h
  · have := Real.log_natCast_nonneg n
    positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := Real.log_le_rpow_div hn'.le (ε := 1 / 2) (by norm_num)
    have h2 : (n : ℝ) ^ (-(3 / 2) : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn']; norm_num
    rw [div_le_iff₀ (by positivity), mul_assoc, h2]
    linarith

/-- The sum of `log p / p` over the primes `p ≤ x` differs from `log x` by at most a constant, for all `x ≥ 1`. -/
theorem mertens_first : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p - Real.log x| ≤ C := by
  set K := ∑' n : ℕ, 2 * Real.log n / (n : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun n => by
    have := Real.log_natCast_nonneg n
    positivity
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨K + 1 + Real.log 2 + Real.log 4, fun x hx => ?_⟩
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hth := Chebyshev.theta_le_log4_mul_x (x := (⌊x⌋₊ : ℝ)) (Nat.cast_nonneg _)
  rw [Chebyshev.theta, Nat.floor_natCast] at hth
  generalize ⌊x⌋₊ = N at *
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog1 : Real.log N ≤ Real.log x := Real.log_le_log hN0 hNx
  have hlog2 : Real.log x ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) hN0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hf := log_fact N
  have hfu : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have hfl := Stirling.le_log_factorial_stirling (n := N) (by omega)
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  set P := ∑ p ∈ Finset.Ioc 0 N with p.Prime, Real.log p / p with hP
  have up : N * P ≤ Real.log (N.factorial : ℝ) + Real.log 4 * N := by
    refine le_trans ?_ (add_le_add_right hth _)
    rw [hf, hP, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have := mul_le_mul_of_nonneg_right (val_lower N p (Finset.mem_filter.1 hp).2)
      (Real.log_natCast_nonneg p)
    calc _ = (N : ℝ) / p * Real.log p := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have lo : Real.log (N.factorial : ℝ) ≤ N * (P + K) := by
    have hs : ∑ p ∈ Finset.Ioc 0 N with p.Prime, 2 * Real.log p / (p : ℝ) ^ 2 ≤ K :=
      summ.sum_le_tsum _ fun n _ => by
        have := Real.log_natCast_nonneg n
        positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right hs P) hN0.le)
    rw [hf, hP, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have := mul_le_mul_of_nonneg_right (val_upper N p (Finset.mem_filter.1 hp).2)
      (Real.log_natCast_nonneg p)
    refine this.trans (le_of_eq ?_)
    ring
  have up' : P ≤ Real.log N + Real.log 4 := le_of_mul_le_mul_left (by linarith) hN0
  have lo' : Real.log N - 1 ≤ P + K := le_of_mul_le_mul_left (by linarith) hN0
  rw [abs_le]
  constructor <;> linarith

end Mertens
