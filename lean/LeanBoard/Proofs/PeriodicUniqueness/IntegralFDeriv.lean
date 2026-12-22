import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- The integral of a derivative of a periodic function over one period is 0. -/
theorem integral_box_fderiv {g : Space n → ℝ} (hg : ContDiff ℝ 1 g) (hp : IsOnePeriodic g)
    (i : Fin n) : ∫ x in box n, fderiv ℝ g x (EuclideanSpace.single i 1) = 0 := by
  sorry

end ClayNavierStokes
