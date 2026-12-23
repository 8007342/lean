import LeanBoard.Proofs.Enstrophy.Smooth
import LeanBoard.Proofs.Enstrophy.Curl

open ContDiff Set InnerProductSpace
open scoped Laplacian

namespace ClayNavierStokes

/-- Space and time derivatives may be exchanged: the vorticity of `∂ₜv` is `∂ₜ` of the vorticity. -/
theorem vorticity_derivWithin {v : Space 2 → ℝ → Space 2} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (x : Space 2) :
    vorticity (fun y => derivWithin (v y ·) (Ici 0) t) x =
      derivWithin (fun s => vorticity (v · s) x) (Ici 0) t := by
  sorry

/-- The vorticity equation in the plane: `∂ₜω + v·∇ω = νΔω`. -/
theorem vorticity_equation {nu : ℝ} {u₀ : Space 2 → Space 2} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) {t : ℝ} (ht : 0 ≤ t) (x : Space 2) :
    derivWithin (fun s => vorticity (v · s) x) (Ici 0) t + fderiv ℝ (vorticity (v · t)) x (v x t) =
      nu * Δ (vorticity (v · t)) x := by
  sorry

end ClayNavierStokes
