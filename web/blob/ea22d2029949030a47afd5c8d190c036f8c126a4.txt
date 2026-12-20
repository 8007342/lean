import LeanBoard.Defs.Erdos1084

/-!
To bound `f d n` it suffices to bound `unitDistNum s` for every admissible `s`.

Paper proof. A supremum is at most any upper bound. In `ℕ` the empty supremum is `0`, so
`ciSup_le'` applies at all three levels (the set and the two side conditions) and needs neither
nonemptiness nor a separate boundedness proof. Separation converts by `edist_dist` and
`ENNReal.one_le_ofReal`.

Mathlib: `ciSup_le'`, `edist_dist`, `ENNReal.one_le_ofReal`; unfold `f`, `Metric.IsSeparated'`,
`Set.Pairwise`.
-/

namespace Erdos1084

open scoped EuclideanGeometry

theorem f_le_of_forall {d n B : ℕ}
    (h : ∀ s : Finset (ℝ^ d), s.card = n → (∀ p ∈ s, ∀ q ∈ s, p ≠ q → 1 ≤ dist p q) →
      unitDistNum s ≤ B) :
    f d n ≤ B := by
  sorry

end Erdos1084
