import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- On a bounded time interval the gradient of a smooth periodic flow is bounded. -/
theorem exists_fderiv_bound {v : Space n → ℝ → Space n}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0)) (hvp : ∀ t ≥ 0, IsOnePeriodic (v · t)) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v · t) x‖ ≤ M := by
  sorry

end ClayNavierStokes
