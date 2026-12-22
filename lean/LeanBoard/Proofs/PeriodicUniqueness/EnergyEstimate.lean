import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.Transport
import LeanBoard.Proofs.PeriodicUniqueness.Pressure
import LeanBoard.Proofs.PeriodicUniqueness.Viscous

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- The energy of the difference of two solutions grows at most in proportion to itself. -/
theorem energy_deriv_le {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space n → Space n} {f v w : Space n → ℝ → Space n}
    {p q : Space n → ℝ → ℝ} (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p)
    (hw : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f w q) {t M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ M) :
    (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - w x s) (Ici 0) t) (v x t - w x t)) ≤
      2 * M * ∫ x in box n, ‖v x t - w x t‖ ^ 2 := by
  sorry

end ClayNavierStokes
