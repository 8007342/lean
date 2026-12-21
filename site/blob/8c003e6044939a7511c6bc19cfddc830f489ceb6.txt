import LeanBoard.Proofs.Erdos835Known.Basic

/-!
Paper proof. Let `H = leftHalf k`, not in `D`. For `i`, the set `H.erase i` has `k - 1` points, so
there is exactly one `x` outside it with `D (insert x (H.erase i))`. `x = i` would give `D H`, so
`x` is in the right half: `x = natAdd k (φ i)`, and `φ i` is the only `j` with `D (exch k i j)`.
`φ` is injective: if `φ i = φ i' = j` with `i ≠ i'`, then `T = insert j (H \ {i, i'})` has `k - 1`
points and extends to `D`-sets by both `i'` and `i`. Injective on `Fin k` implies bijective.
Mathlib: `Equiv.ofBijective`, `Finite.injective_iff_bijective`, `Fin.addCases`, `Finset.insert_erase`.
-/

open Finset

namespace Erdos835

theorem IsDesign.exists_perm {k : ℕ} {D : Finset (Fin (k + k)) → Prop} (hD : IsDesign (k + k) k D)
    (h : ¬ D (leftHalf k)) : ∃ φ : Equiv.Perm (Fin k), ∀ i j, D (exch k i j) ↔ j = φ i := by
  sorry

end Erdos835
