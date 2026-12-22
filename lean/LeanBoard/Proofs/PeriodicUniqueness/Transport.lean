import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- A divergence-free periodic flow does no work on what it carries. -/
theorem integral_box_transport {u v : Space n → Space n} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hup : IsOnePeriodic u) (hvp : IsOnePeriodic v) (hdiv : ∀ x, divergence u x = 0) :
    ∫ x in box n, inner ℝ (fderiv ℝ v x (u x)) (v x) = 0 := by
  sorry

end ClayNavierStokes
