import LeanBoard.Proofs.MertensFirst
import LeanBoard.Proofs.MertensSecond.Limit
import LeanBoard.Proofs.MertensSecond.Tail

/-!
# Mertens' second theorem

Divide the terms `log p / p` of the first theorem by `log p`, with summation by parts. After `a`, the difference
`∑ 1/p - log (log x)` changes by at most a constant over `log a`. So it has a limit, with that error.
-/

open Finset Filter Topology

namespace Mertens

/-- There is a number `M` such that the sum of `1 / p` over the primes `p ≤ x` is `log (log x) + M`, up to an error
of at most `C / log x`, for all `x ≥ 2`. -/
theorem mertens_second : ∃ M C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, 1 / (p : ℝ) - Real.log (Real.log x) - M| ≤ C / Real.log x := by
  obtain ⟨K, hK⟩ := mertens_first
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k / k else 0
  have hc : ∀ t : ℝ, 1 ≤ t → |∑ k ∈ Icc 0 ⌊t⌋₊, c k - Real.log t| ≤ K := by
    intro t ht
    have e : ∑ k ∈ Icc 0 ⌊t⌋₊, c k = ∑ p ∈ Ioc 0 ⌊t⌋₊ with p.Prime, Real.log p / p := by
      rw [sum_filter, ← sum_Ioc_add_eq_sum_Icc (Nat.zero_le _)]
      simp [c, Nat.not_prime_zero]
    rw [e]
    exact hK t ht
  have htail : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |(∑ p ∈ Ioc 0 ⌊b⌋₊ with p.Prime, 1 / (p : ℝ) - Real.log (Real.log b)) -
        (∑ p ∈ Ioc 0 ⌊a⌋₊ with p.Prime, 1 / (p : ℝ) - Real.log (Real.log a))| ≤ 2 * K / Real.log a := by
    intro a b ha hab
    have h := abs_sum_div_log_sub_le hc ha hab
    have e : ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log k)⁻¹ * c k =
        ∑ p ∈ Ioc 0 ⌊b⌋₊ with p.Prime, 1 / (p : ℝ) - ∑ p ∈ Ioc 0 ⌊a⌋₊ with p.Prime, 1 / (p : ℝ) := by
      rw [sum_filter, sum_filter, ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor hab), add_sub_cancel_left]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k.Prime
      · have : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
        simp only [c, hk, if_true]
        field_simp
      · simp [c, hk]
    rw [e] at h
    convert h using 2
    ring
  obtain ⟨M, hM⟩ := exists_limit_of_tail_le htail
    (Real.tendsto_log_atTop.const_div_atTop (2 * K))
  exact ⟨M, 2 * K, hM⟩

end Mertens
