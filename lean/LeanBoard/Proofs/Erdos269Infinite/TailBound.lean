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
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpp' : (p : ℝ) ≤ p' := by exact_mod_cast hpp
  have hp'0 : (0 : ℝ) < p' := hp'.trans_le hpp'
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hbp : ∀ j, p ≤ b j := fun j => hb0.trans (hb.monotone (Nat.zero_le j))
  refine Real.tsum_le_of_sum_range_le ht0 fun n => ?_
  -- each term is bounded according to its class
  have hpt : ∀ j ∈ Finset.range n, t j ≤
      (if b j < min p' (C * p) then (1 : ℝ) / p else 0) +
      (if b j < C * p then (1 : ℝ) / (p * p') else 0) +
      (if C * p ≤ b j then K * p * (1 / (b j : ℝ) ^ 2) else 0) := by
    intro j _
    have e2 : (0 : ℝ) ≤ 1 / (p * p') := by positivity
    by_cases hc : C * p ≤ b j
    · have h := h3 j
      rw [ite_eq_right (by simp [hc]), ite_eq_right (by omega), ite_eq_left hc, mul_one_div]
      linarith
    · rw [ite_eq_left (show b j < C * p by omega), ite_eq_right hc]
      by_cases hq : p' ≤ b j
      · rw [ite_eq_right (by simp [hq])]
        linarith [h2 j hq]
      · rw [ite_eq_left (lt_min (by omega) (by omega))]
        linarith [h1 j]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← Finset.mul_sum]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hc : ((Finset.range n).filter fun j => b j < min p' (C * p)).card ≤
        ((Finset.Ico p (min p' (C * p))).filter T).card := by
      refine Finset.card_le_card_of_injOn b (fun j hj => ?_) hb.injective.injOn
      have hj' := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      exact Finset.mem_coe.2
        (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hbp j, hj'⟩, hT j⟩)
    have hc' := (Nat.cast_le (α := ℝ).2 hc).trans hcard
    rw [mul_one_div, div_le_iff₀ hp']
    exact hc'
  · have hc : ((Finset.range n).filter fun j => b j < C * p).card ≤ (Finset.range (C * p)).card := by
      refine Finset.card_le_card_of_injOn b (fun j hj => ?_) hb.injective.injOn
      exact Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2)
    rw [Finset.card_range] at hc
    have hc' : (((Finset.range n).filter fun j => b j < C * p).card : ℝ) ≤ C * p := by
      exact_mod_cast hc
    calc _ ≤ (C * p : ℝ) * (1 / (p * p')) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = C / p' := by field_simp
      _ ≤ C / p := div_le_div_of_nonneg_left hC'.le hp' hpp'
  · have hs := sum_inv_sq_le (C * p) (Nat.mul_pos hC hp)
      (((Finset.range n).filter fun j => C * p ≤ b j).image b) (by
        intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
        exact (Finset.mem_filter.1 hj).2)
    rw [Finset.sum_image hb.injective.injOn] at hs
    calc _ ≤ K * p * (2 / ((C * p : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * K / C := by push_cast; field_simp

end Erdos269
