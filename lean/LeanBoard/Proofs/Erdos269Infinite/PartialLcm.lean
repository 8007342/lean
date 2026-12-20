import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum

/-!
The partial lcms are positive and each divides the next.

Paper proof. Every `a P n` is positive (`a_enum`), and an lcm of finitely many nonzero numbers is
nonzero; the empty lcm is `1`. Enlarging the range enlarges the lcm in the divisibility order.

Mathlib: `Finset.lcm_eq_zero_iff`, `Finset.lcm_mono`, `Finset.range_mono`, `Nat.pos_of_ne_zero`.
-/

namespace Erdos269

theorem partialLcm_pos_and_dvd (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite) :
    (∀ n, 0 < partialLcm P n) ∧ ∀ m n, m ≤ n → partialLcm P m ∣ partialLcm P n := by
  sorry

end Erdos269
