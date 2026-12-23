import LeanBoard.Defs.Vorticity
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

open ContDiff Set InnerProductSpace
open scoped Laplacian

namespace ClayNavierStokes

/-- A gradient does not spin. -/
theorem vorticity_gradient {p : Space 2 → ℝ} (hp : ContDiff ℝ 2 p) (x : Space 2) :
    vorticity (gradient p) x = 0 := by
  sorry

/-- The vorticity of the Laplacian is the Laplacian of the vorticity. -/
theorem vorticity_laplacian {v : Space 2 → Space 2} (hv : ContDiff ℝ 3 v) (x : Space 2) :
    vorticity (Δ v) x = Δ (vorticity v) x := by
  sorry

/-- In the plane a divergence-free flow only carries its vorticity along; nothing stretches it. This fails in space. -/
theorem vorticity_transport {v : Space 2 → Space 2} (hv : ContDiff ℝ 2 v) (hdiv : ∀ x, divergence v x = 0)
    (x : Space 2) : vorticity (fun y => fderiv ℝ v y (v y)) x = fderiv ℝ (vorticity v) x (v x) := by
  sorry

end ClayNavierStokes
