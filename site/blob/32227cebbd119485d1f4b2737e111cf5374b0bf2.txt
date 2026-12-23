import Mathlib

namespace Mertens

open Finset in
lemma log_fact (n : ℕ) : Real.log (n.factorial : ℝ) =
    ∑ p ∈ Finset.Ioc 0 n with p.Prime, ((n.factorial).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hp.1.pos, (hp.1.dvd_factorial).1 hp.2.1⟩, hp.1⟩
  · intro p _ hp
    rw [Finsupp.notMem_support_iff.1 hp]
    simp

lemma fac_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial).factorization p : ℝ) := by
  have h : n / p ≤ (n.factorial).factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have := Finset.single_le_sum (f := fun i => n / p ^ i) (s := Finset.Ico 1 (Nat.log p n + 2))
      (fun i _ => Nat.zero_le _) (Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩)
    simpa using this
  have h2 : (n : ℝ) / p < (n / p : ℕ) + 1 := by
    have := Nat.lt_floor_add_one ((n : ℝ) / p)
    rwa [Nat.floor_div_eq_div] at this
  have h3 : ((n / p : ℕ) : ℝ) ≤ ((n.factorial).factorization p : ℝ) := by exact_mod_cast h
  linarith

lemma fac_upper (n p : ℕ) (hp : p.Prime) :
    ((n.factorial).factorization p : ℝ) ≤ (n : ℝ) / (p - 1) := by
  have h := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have h1 : (p - 1) * (n.factorial).factorization p ≤ n := by omega
  have h2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [le_div_iff₀ (by linarith)]
  have h3 : (((p - 1 : ℕ) : ℝ)) * ((n.factorial).factorization p : ℝ) ≤ n := by exact_mod_cast h1
  rw [Nat.cast_sub hp.one_lt.le] at h3
  push_cast at h3
  linarith

lemma term_upper (p : ℕ) (hp : p.Prime) :
    Real.log p / (p - 1) ≤ Real.log p / p + 4 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0 : ℝ) < p := by linarith
  have hl := Real.log_le_rpow_div h0.le (ε := 1 / 2) (by norm_num)
  have hl0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have e : (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = p ^ 2 := by
    rw [← Real.rpow_add h0, ← Real.rpow_natCast]; norm_num
  have hs : 0 < (p : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have ht : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have e1 : 1 / (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) / p ^ 2 := by
    rw [← e]; field_simp
  have e2 : Real.log p / (p - 1) - Real.log p / p = Real.log p / (p * (p - 1)) := by
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have e3 : Real.log p / (p * (p - 1)) ≤ Real.log p / (p ^ 2 / 2) :=
    div_le_div_of_nonneg_left hl0 (by positivity) (by nlinarith)
  have e4 : Real.log p / (p ^ 2 / 2) ≤ 4 * ((p : ℝ) ^ (1 / 2 : ℝ) / p ^ 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : Real.log p ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (p : ℝ))]
  rw [e1]; linarith

/-- The sum of `log p / p` over the primes `p ≤ x` differs from `log x` by at most a constant, for all `x ≥ 1`. -/
theorem mertens_first : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p - Real.log x| ≤ C := by
  have hsum : Summable (fun p : ℕ => 1 / (p : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.2 (by norm_num)
  set T := ∑' p : ℕ, 1 / (p : ℝ) ^ (3 / 2 : ℝ) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun p => by positivity
  refine ⟨4 * T + 1 + Real.log 4, fun x hx => ?_⟩
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  generalize ⌊x⌋₊ = n at *
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have l1 : Real.log n ≤ Real.log x := Real.log_le_log hn0 hnx
  have l2 : Real.log x ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hn0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have l3 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have f1 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log hf0 (by exact_mod_cast Nat.factorial_le_pow n)
  have f2 : n * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (n : ℝ) hn0.le n)
    rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h
    linarith
  have hth : ∑ p ∈ Finset.Ioc 0 n with p.Prime, Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x hn0.le
    simpa [Chebyshev.theta] using this
  rw [log_fact] at f1 f2
  have g1 : n * (∑ p ∈ Finset.Ioc 0 n with p.Prime, Real.log p / p) - Real.log 4 * n
      ≤ n * Real.log n := by
    refine le_trans ?_ f1
    refine le_trans (sub_le_sub_left hth _) ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp := (Finset.mem_filter.1 hp).2
    have := mul_le_mul_of_nonneg_right (fac_lower n p hp) (Real.log_natCast_nonneg p)
    refine le_trans (le_of_eq ?_) this
    ring
  have g2 : n * Real.log n - n ≤
      n * (∑ p ∈ Finset.Ioc 0 n with p.Prime, Real.log p / p + 4 * T) := by
    refine f2.trans ?_
    have : ∑ p ∈ Finset.Ioc 0 n with p.Prime, 1 / (p : ℝ) ^ (3 / 2 : ℝ) ≤ T :=
      hsum.sum_le_tsum _ fun p _ => by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 4)) _) hn0.le)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp := (Finset.mem_filter.1 hp).2
    refine (mul_le_mul_of_nonneg_right (fac_upper n p hp) (Real.log_natCast_nonneg p)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (term_upper p hp) hn0.le)
    ring
  have k1 : ∑ p ∈ Finset.Ioc 0 n with p.Prime, Real.log p / p ≤ Real.log n + Real.log 4 :=
    le_of_mul_le_mul_left (by linarith) hn0
  have k2 : Real.log n - 1 ≤ ∑ p ∈ Finset.Ioc 0 n with p.Prime, Real.log p / p + 4 * T :=
    le_of_mul_le_mul_left (by linarith) hn0
  rw [abs_le]
  constructor <;> linarith

end Mertens
