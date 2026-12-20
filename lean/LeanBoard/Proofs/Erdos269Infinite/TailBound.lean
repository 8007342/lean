import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.SumInvSq

/-!
Summing the three tail estimates. Pure counting: `b` lists the smooth numbers from `p` on, `t j` is
`L_N / L_{N+1+j}`.

Paper proof. By `Real.tsum_le_of_sum_range_le` it is enough to bound `∑ j ∈ range n, t j`. Split the
indices into three classes.
* `b j < min p' (C * p)`: these `b j` are distinct members of the filtered interval, so there are at
  most `ε * p` of them, each with `t j ≤ 1 / p`. Total at most `ε`.
* `p' ≤ b j < C * p`: at most `C * p` indices, each with `t j ≤ 1 / (p * p')`. Total at most
  `C / p' ≤ C / p`.
* `C * p ≤ b j`: `t j ≤ K * p / (b j) ^ 2`, and `sum_inv_sq_le` with `M = C * p`, applied to the image
  under the injective `b`, gives at most `K * p * 2 / (C * p) = 2 * K / C`.

Mathlib: `Real.tsum_le_of_sum_range_le`, `Finset.sum_filter_add_sum_filter_not`,
`Finset.sum_le_card_nsmul`, `Finset.card_le_card_of_injOn`, `Finset.sum_image`, `StrictMono.injective`.
-/

namespace Erdos269

theorem tail_bound (T : ℕ → Prop) [DecidablePred T] (b : ℕ → ℕ) (t : ℕ → ℝ) (p p' C : ℕ) (K ε : ℝ)
    (hb : StrictMono b) (hT : ∀ j, T (b j)) (hp : 0 < p) (hb0 : p ≤ b 0) (hpp : p ≤ p')
    (hC : 0 < C) (hK : 0 ≤ K) (ht0 : ∀ j, 0 ≤ t j) (h1 : ∀ j, t j ≤ 1 / p)
    (h2 : ∀ j, p' ≤ b j → t j ≤ 1 / (p * p')) (h3 : ∀ j, t j ≤ K * p / (b j : ℝ) ^ 2)
    (hcard : (((Finset.Ico p (min p' (C * p))).filter T).card : ℝ) ≤ ε * p) :
    ∑' j, t j ≤ ε + C / p + 2 * K / C := by
  sorry

end Erdos269
