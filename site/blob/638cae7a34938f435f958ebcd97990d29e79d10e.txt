import LeanBoard.Defs.Erdos269

/-!
A finite set of integers that are all at least `M ≥ 1` has `∑ 1/m² ≤ 2/M`.

Paper proof. The set is contained in `Ioo (M - 1) (n + 1)` for `n` its maximum, and the library bounds
`∑ i ∈ Ioo k n, (i ^ 2)⁻¹ ≤ 2 / (k + 1)`; take `k = M - 1`.

Mathlib: `sum_Ioo_inv_sq_le`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.le_sup`.
-/

namespace Erdos269


theorem sum_inv_sq_le (M : ℕ) (hM : 0 < M) (S : Finset ℕ) (hS : ∀ m ∈ S, M ≤ m) :
    ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / M := by
  have hsub : S ⊆ Finset.Ioo (M - 1) (S.sup id + 1) := by
    intro m hm
    have h1 := hS m hm
    have h2 : m ≤ S.sup id := Finset.le_sup (f := id) hm
    simp only [Finset.mem_Ioo]
    omega
  have hle : ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Ioo (M - 1) (S.sup id + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intros
    positivity
  have hbd : ∑ m ∈ Finset.Ioo (M - 1) (S.sup id + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / M := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) (M - 1) (S.sup id + 1)
    have hc : ((M - 1 : ℕ) : ℝ) + 1 = M := by
      have : M - 1 + 1 = M := by omega
      exact_mod_cast this
    rw [hc] at h
    simpa [one_div] using h
  exact hle.trans hbd

end Erdos269
