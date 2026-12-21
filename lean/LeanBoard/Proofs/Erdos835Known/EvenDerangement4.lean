import Mathlib

/-!
Paper proof. A fixed-point-free permutation of 4 points has cycle type 4 (odd) or 2+2 (even), and
all permutations of type 2+2 are conjugate. `decide` over the 24 permutations also works.
-/

namespace Erdos835


theorem evenDerangement4 (ρ : Equiv.Perm (Fin 4)) (h : ∀ i, ρ i ≠ i)
    (hs : Equiv.Perm.sign ρ = 1) :
    ∃ τ : Equiv.Perm (Fin 4), ∀ i, ρ (τ i) = τ ((![1, 0, 3, 2] : Fin 4 → Fin 4) i) := by
  revert ρ
  decide +kernel

end Erdos835
