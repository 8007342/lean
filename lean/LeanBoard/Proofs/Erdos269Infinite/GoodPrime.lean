import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.LacunarySummable
import LeanBoard.Proofs.Erdos269Infinite.SmoothCount
import LeanBoard.Proofs.Erdos269Infinite.SmallProduct

/-!
There are arbitrarily late `p < p'` in `P` with few smooth numbers in `[p, min p' (C p))`.
This is the step that handles dense and sparse `P` at once.

Paper proof. Suppose not: for some `ε, C, X`, every pair `p < p'` in `P` with `p ≥ X` has more than
`ε * p` smooth numbers in `[p, min p' (C p))`. That interval has at most `p' - p` members, so
`p' > (1 + ε) * p`. By `summable_of_lacunary`, `∑_{p ∈ P} 1/p < ∞`. If `C = 0` the interval is empty
and the count `0` is not above `ε * p`: done. Otherwise `exists_small_product` with `δ = ε / (2 C)`
and `smooth_count_le` with `x = C * p` give at most `ε * p / 2 + ∏ q` smooth numbers below `C * p`.
Take `p ∈ P` with `p ≥ X` and `p ≥ 2 * ∏ q / ε`, and any larger `p' ∈ P`: contradiction.

Mathlib: `Set.Infinite.exists_gt`, `Nat.card_Ico`, `Finset.card_filter_le`, `Finset.card_le_card`,
`exists_nat_gt`.
-/

namespace Erdos269

open scoped Classical in
theorem exists_good_prime (P : Set ℕ) (h_inf : P.Infinite) (ε : ℝ) (hε : 0 < ε) (C X : ℕ) :
    ∃ p ∈ P, ∃ p' ∈ P, X ≤ p ∧ p < p' ∧
      (((Finset.Ico p (min p' (C * p))).filter (HasPrimeFactorsIn P)).card : ℝ) ≤ ε * p := by
  sorry

end Erdos269
