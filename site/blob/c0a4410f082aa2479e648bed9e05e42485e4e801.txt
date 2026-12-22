import LeanBoard.Proofs.MertensFirst.MangoldtSum
import LeanBoard.Proofs.MertensFirst.HigherPowers
import LeanBoard.Proofs.MertensFirst.Floor

/-!
# Mertens' first theorem

`log N!` counts every `Λ d` about `N / d` times, so `∑ Λ d / d` is `log N` up to a constant. The prime powers that
are not primes add only a bounded amount, and so does rounding `x` down to `N`.
-/

namespace Mertens

/-- The sum of `log p / p` over the primes `p ≤ x` differs from `log x` by at most a constant, for all `x ≥ 1`. -/
theorem mertens_first : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p - Real.log x| ≤ C := by
  refine ⟨(Real.log 4 + 4) + 2 * (∑' n : ℕ, Real.log n / (n : ℝ) ^ 2) + Real.log 2, fun x hx => ?_⟩
  have h1 := abs_sum_vonMangoldt_div_sub_log_le (N := ⌊x⌋₊) (by simpa [Nat.floor_pos] using hx)
  obtain ⟨h2, h3⟩ := sum_vonMangoldt_div_sub_sum_prime ⌊x⌋₊
  have h4 := abs_log_floor_sub_log_le hx
  rw [abs_le] at h1 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]

end Mertens
