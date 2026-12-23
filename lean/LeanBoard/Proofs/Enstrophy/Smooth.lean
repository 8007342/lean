import LeanBoard.Defs.Vorticity
import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set

namespace ClayNavierStokes

/-- The vorticity of a smooth flow is smooth in space and time together. -/
theorem contDiffOn_vorticity {v : Space 2 → ℝ → Space 2} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ ∞ (↿fun (x : Space 2) (t : ℝ) => vorticity (v · t) x) (univ ×ˢ Ici 0) := by
  sorry

/-- The vorticity of a periodic flow is periodic. -/
theorem IsOnePeriodic.vorticity {v : Space 2 → Space 2} (hv : IsOnePeriodic v) :
    IsOnePeriodic (vorticity v) := by
  sorry

end ClayNavierStokes
