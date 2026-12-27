import LeanBoard.Defs.ClayNavierStokes

/-!
# Definition: the vorticity of a flow in space

Written for this project. The usual curl, in the coordinates 0, 1, 2. Lean's derivative is 0 where a function has none,
so this means what it should only for differentiable flows. Small tests: `LeanBoard/BKM/CurlTest.lean`.
-/

namespace ClayNavierStokes

/-- The vorticity (curl) of a flow in space: `(∂₁v₂ - ∂₂v₁, ∂₂v₀ - ∂₀v₂, ∂₀v₁ - ∂₁v₀)`. Its direction is the axis of the
spin at a point; its length is twice the speed of rotation. -/
noncomputable def curl (v : Space 3 → Space 3) (x : Space 3) : Space 3 :=
  !₂[fderiv ℝ v x (EuclideanSpace.single 1 1) 2 - fderiv ℝ v x (EuclideanSpace.single 2 1) 1,
    fderiv ℝ v x (EuclideanSpace.single 2 1) 0 - fderiv ℝ v x (EuclideanSpace.single 0 1) 2,
    fderiv ℝ v x (EuclideanSpace.single 0 1) 1 - fderiv ℝ v x (EuclideanSpace.single 1 1) 0]

end ClayNavierStokes
