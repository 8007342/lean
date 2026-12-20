import LeanBoard.Proofs.Erdos835Known.Basic

/-!
Paper proof. Fix `S` with `#S = i` (possible as `i < k ≤ n`). Count pairs `(T, B)` with
`S ⊆ T ⊆ B`, `#T = k - 1`, `#B = k`, `D B`. Each of the `(n-i).choose (k-1-i)` sets `T` lies in
exactly one such `B` (`IsDesign`); each `B ⊇ S` contains `k - i` such `T`, namely `B.erase x` for
`x ∈ B \ S`. So `(n-i).choose (k-1-i) = (k-i) * #{B | S ⊆ B, #B = k, D B}`.
Mathlib: `Finset.card_powersetCard`, `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow`,
`Finset.card_eq_sum_card_fiberwise`, `Finset.exists_subset_card_eq`.
-/

open Finset

namespace Erdos835

theorem IsDesign.dvd_choose {n k : ℕ} {D : Finset (Fin n) → Prop} (hD : IsDesign n k D)
    (hkn : k ≤ n) (i : ℕ) (hi : i < k) : (k - i) ∣ (n - i).choose (k - 1 - i) := by
  sorry

end Erdos835
