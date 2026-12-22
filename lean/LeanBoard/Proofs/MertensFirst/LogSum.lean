import Mathlib

open Finset ArithmeticFunction

namespace Mertens

/-- `log 1 + … + log N` counts each `Λ d` once for every multiple of `d` up to `N`. -/
theorem sum_log_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n = ∑ d ∈ Ioc 0 N, vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  have h : ∀ n ∈ Ioc 0 N, Real.log n = ∑ d ∈ Ioc 0 N, if d ∣ n then vonMangoldt d else 0 := by
    intro n hn
    rw [← vonMangoldt_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc] at hn ⊢
    exact ⟨fun ⟨h1, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h1 hn.1, (Nat.le_of_dvd hn.1 h1).trans hn.2⟩, h1⟩,
      fun ⟨_, h1⟩ => ⟨h1, hn.1.ne'⟩⟩
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

end Mertens
