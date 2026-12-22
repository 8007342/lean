import LeanBoard.Proofs.MertensFirst.LogSum

open Finset ArithmeticFunction

namespace Mertens

/-- The sum of `Λ d / d` up to `N` is `log N` up to a constant. -/
theorem abs_sum_vonMangoldt_div_sub_log_le {N : ℕ} (hN : 0 < N) :
    |∑ d ∈ Ioc 0 N, vonMangoldt d / d - Real.log N| ≤ Real.log 4 + 4 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hψ : ∑ d ∈ Ioc 0 N, vonMangoldt d ≤ (Real.log 4 + 4) * N := by
    have := Chebyshev.psi_le_const_mul_self hN'.le
    rwa [Chebyshev.psi, Nat.floor_natCast] at this
  have up : ∑ n ∈ Ioc 0 N, Real.log n ≤ N * Real.log N := by
    simpa using Real.sum_log_le' hN1
  have low := Real.le_sum_log_nat N
  have e : N * ∑ d ∈ Ioc 0 N, vonMangoldt d / d = ∑ d ∈ Ioc 0 N, vonMangoldt d * ((N : ℝ) / d) := by
    rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
  have h1 : ∑ n ∈ Ioc 0 N, Real.log n ≤ N * ∑ d ∈ Ioc 0 N, vonMangoldt d / d := by
    rw [e, sum_log_eq]
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
  have h2 : N * ∑ d ∈ Ioc 0 N, vonMangoldt d / d ≤ ∑ n ∈ Ioc 0 N, Real.log n + ∑ d ∈ Ioc 0 N, vonMangoldt d := by
    rw [e, sum_log_eq, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    have := (Nat.lt_floor_add_one ((N : ℝ) / d)).le
    rw [Nat.floor_div_eq_div] at this
    nlinarith [vonMangoldt_nonneg (n := d)]
  have l4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hN'
    nlinarith
  · refine le_of_mul_le_mul_left ?_ hN'
    nlinarith

end Mertens
