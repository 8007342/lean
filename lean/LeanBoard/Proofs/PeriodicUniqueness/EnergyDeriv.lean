import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- The energy may be differentiated under the integral. -/
theorem hasDerivWithinAt_energy {d : Space n → ℝ → Space n}
    (hd : ContDiffOn ℝ ∞ (↿d) (univ ×ˢ Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x in box n, ‖d x s‖ ^ 2)
      (∫ x in box n, 2 * inner ℝ (derivWithin (d x ·) (Ici 0) t) (d x t)) (Ici 0) t := by
  sorry

end ClayNavierStokes
