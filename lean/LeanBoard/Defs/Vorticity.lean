import LeanBoard.Defs.ClayNavierStokes

/-!
# Definition: the vorticity of a flow in the plane

Trusted: this file's hash is in `lean/statements.lock`. Written for this project.
Lean's derivative is 0 where a function has none, so this means what it should only for differentiable flows.
-/

namespace ClayNavierStokes

/-- The vorticity `∂₁v₂ - ∂₂v₁` of a flow in the plane: how fast the fluid spins at a point. -/
noncomputable def vorticity (v : Space 2 → Space 2) (x : Space 2) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single 0 1) 1 - fderiv ℝ v x (EuclideanSpace.single 1 1) 0

end ClayNavierStokes
