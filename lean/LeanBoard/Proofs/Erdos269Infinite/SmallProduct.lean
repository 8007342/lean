import LeanBoard.Defs.Erdos269

/-!
If `∑_{p ∈ P} 1/p < ∞`, finitely many primes outside `P` make `∏ (1 - 1/q)` as small as we like.

Paper proof. The sum of `1/q` over all primes diverges, so it diverges over the primes outside `P`
(the difference is dominated by the convergent sum over `P`). Pick a finite set `F` of those with
`∑ q ∈ F, 1/q > log (1/δ)`. As `0 ≤ 1 - 1/q ≤ exp (-1/q)`, the product is at most
`exp (-∑ 1/q) < δ`.

Mathlib: `not_summable_one_div_on_primes`, `summable_of_sum_le`, `Summable.add`,
`Summable.of_nonneg_of_le`, `Real.one_sub_le_exp_neg`, `Finset.prod_le_prod`, `Real.exp_sum`,
`Real.exp_log`.
-/

namespace Erdos269

theorem exists_small_product (P : Set ℕ)
    (hsum : Summable (P.indicator fun n : ℕ => (1 : ℝ) / n)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ q ∉ P) ∧ ∏ q ∈ F, (1 - 1 / (q : ℝ)) < δ := by
  sorry

end Erdos269
