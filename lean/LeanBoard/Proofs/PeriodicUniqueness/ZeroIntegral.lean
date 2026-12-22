import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- A continuous periodic field with zero energy in the box is zero everywhere. -/
theorem eq_zero_of_integral_box {g : Space n → Space n} (hg : Continuous g) (hp : IsOnePeriodic g)
    (h : ∫ x in box n, ‖g x‖ ^ 2 = 0) : ∀ x, g x = 0 := by
  sorry

end ClayNavierStokes
