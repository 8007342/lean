import Mathlib

/-!
Paper proof. The cycle type of a fixed-point-free permutation of 6 points is 6, 4+2, 3+3 or 2+2+2,
with signs -1, 1, 1, -1. So an even one has type 3+3 or 4+2, and permutations of equal cycle type
are conjugate.
Mathlib: `Equiv.Perm.isConj_iff_cycleType_eq`, `Equiv.Perm.sign_of_cycleType`,
`Equiv.Perm.sum_cycleType`, `Equiv.Perm.two_le_of_mem_cycleType`, `isConj_iff`.
Deciding the statement directly is 720 * 720 cases: avoid it.
-/

namespace Erdos835

theorem evenDerangement6 (ρ : Equiv.Perm (Fin 6)) (h : ∀ i, ρ i ≠ i)
    (hs : Equiv.Perm.sign ρ = 1) :
    (∃ τ : Equiv.Perm (Fin 6), ∀ i, ρ (τ i) = τ ((![1, 2, 0, 4, 5, 3] : Fin 6 → Fin 6) i)) ∨
    (∃ τ : Equiv.Perm (Fin 6), ∀ i, ρ (τ i) = τ ((![1, 2, 3, 0, 5, 4] : Fin 6 → Fin 6) i)) := by
  sorry

end Erdos835
