import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- Viscosity never adds energy. -/
theorem integral_box_viscous {v : Space n → Space n} (hv : ContDiff ℝ 2 v) (hvp : IsOnePeriodic v) :
    ∫ x in box n, inner ℝ (Δ v x) (v x) ≤ 0 := by
  sorry

end ClayNavierStokes
