import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- The pressure does no work on a divergence-free periodic flow. -/
theorem integral_box_pressure {p : Space n → ℝ} {v : Space n → Space n} (hp : ContDiff ℝ 1 p)
    (hv : ContDiff ℝ 1 v) (hpp : IsOnePeriodic p) (hvp : IsOnePeriodic v)
    (hdiv : ∀ x, divergence v x = 0) :
    ∫ x in box n, inner ℝ (gradient p x) (v x) = 0 := by
  sorry

end ClayNavierStokes
