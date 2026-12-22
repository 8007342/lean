import Mathlib

open Finset ArithmeticFunction

namespace Mertens

/-- The series of `log n / n²` converges. -/
theorem summable_log_div_sq : Summable fun n : ℕ => Real.log n / (n : ℝ) ^ 2 := by
  have h : Summable fun n : ℕ => 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left 2
  refine h.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_rpow_div hn'.le (ε := 1 / 2) (by norm_num)
  have e : (n : ℝ) ^ 2 = (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hn', ← Real.rpow_natCast]; norm_num
  have p1 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have p2 : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  rw [e, div_le_iff₀ (by positivity)]
  calc Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hl
    _ = 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) * ((n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by field_simp

/-- The part of the exponent `k + 2` is at most `2⁻ᵏ` times a constant. -/
theorem sum_prime_pow_le (s : Finset ℕ) (k : ℕ) :
    ∑ p ∈ s with p.Prime, vonMangoldt (p ^ (k + 2)) / ((p ^ (k + 2) : ℕ) : ℝ) ≤
      (1 / 2) ^ k * ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 := by
  calc _ ≤ ∑ p ∈ s with p.Prime, (1 / 2) ^ k * (Real.log p / (p : ℝ) ^ 2) := by
        refine sum_le_sum fun p hp => ?_
        have hp := (mem_filter.1 hp).2
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]
        have h3 : (1 / (p : ℝ)) ^ k ≤ (1 / 2) ^ k := by gcongr
        have e : Real.log p / ((p ^ (k + 2) : ℕ) : ℝ) = (1 / (p : ℝ)) ^ k * (Real.log p / (p : ℝ) ^ 2) := by
          push_cast; rw [pow_add, one_div, inv_pow]; field_simp
        rw [e]
        gcongr
    _ = (1 / 2) ^ k * ∑ p ∈ s with p.Prime, Real.log p / (p : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ _ := by
        gcongr
        exact summable_log_div_sq.sum_le_tsum _ fun n _ => by positivity

/-- Prime powers that are not primes add only a bounded amount. -/
theorem sum_vonMangoldt_div_sub_sum_prime (N : ℕ) :
    0 ≤ ∑ d ∈ Ioc 0 N, vonMangoldt d / d - ∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p ∧
    ∑ d ∈ Ioc 0 N, vonMangoldt d / d - ∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p ≤
      2 * ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun d => vonMangoldt d / d
  let M := ⌊Real.log N / Real.log 2⌋₊
  have hB : 0 ≤ ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 := tsum_nonneg fun n => by positivity
  have hpp : ∑ d ∈ Ioc 0 N, f d = ∑ d ∈ Ioc 0 N with IsPrimePow d, f d := by
    rw [sum_filter]
    refine sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rfl
    · simp [f, vonMangoldt_eq_zero_iff.2 h]
  have hsplit := Chebyshev.sum_PrimePow_eq_sum_sum' f (Nat.cast_nonneg N) (N := M + 1) (Nat.le_succ _)
  rw [Nat.floor_natCast, ← hpp] at hsplit
  have hprime : ∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p = ∑ p ∈ Ioc 0 N with p.Prime, f p :=
    sum_congr rfl fun p hp => by simp [f, vonMangoldt_apply_prime (mem_filter.1 hp).2]
  have hI : Icc 1 (M + 1) = Ico 1 (M + 2) := by ext; simp; omega
  have hdiff : ∑ d ∈ Ioc 0 N, f d - ∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p =
      ∑ k ∈ range M, ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (k + 2 : ℕ))⌋₊ with p.Prime, f (p ^ (k + 2)) := by
    rw [hsplit, hprime, hI, sum_Ico_eq_sum_range, show M + 2 - 1 = M + 1 from rfl, sum_range_succ']
    simp only [show ∀ k, 1 + (k + 1) = k + 2 from fun k => by omega]
    simp
  change 0 ≤ ∑ d ∈ Ioc 0 N, f d - _ ∧ ∑ d ∈ Ioc 0 N, f d - _ ≤ _
  rw [hdiff]
  refine ⟨sum_nonneg fun k _ => sum_nonneg fun p _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _), ?_⟩
  calc _ ≤ ∑ k ∈ range M, (1 / 2 : ℝ) ^ k * ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 :=
        sum_le_sum fun k _ => sum_prime_pow_le _ k
    _ = (∑ k ∈ range M, (1 / 2 : ℝ) ^ k) * ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 := by rw [sum_mul]
    _ ≤ 2 * ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 := by
        gcongr
        have := summable_geometric_two.sum_le_tsum (range M) fun k _ => by positivity
        rwa [tsum_geometric_two] at this

end Mertens
