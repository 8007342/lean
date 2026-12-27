import LeanBoard.Defs.ClayNavierStokes

/-!
# Definition: the vorticity of a flow in space

Trusted: this file's hash is in `lean/statements.lock`. Written for this project. It is the usual curl, in the coordinates
0, 1, 2 of Lean, which are the usual first, second and third. Lean's derivative is 0 where a function has none, so this
means what it should only for differentiable flows. Tests in `LeanBoard/BKM/CurlTest.lean`: the rigid rotation
`x ↦ a × x` has the curl `2a`, for every axis `a`, and the flow along a gradient has the curl 0.
-/

namespace ClayNavierStokes

/-- The vorticity (curl) of a flow in space: `(∂₁v₂ - ∂₂v₁, ∂₂v₀ - ∂₀v₂, ∂₀v₁ - ∂₁v₀)`. Its direction is the axis of the
spin at a point; its length is twice the speed of rotation. -/
noncomputable def curl (v : Space 3 → Space 3) (x : Space 3) : Space 3 :=
  !₂[fderiv ℝ v x (EuclideanSpace.single 1 1) 2 - fderiv ℝ v x (EuclideanSpace.single 2 1) 1,
    fderiv ℝ v x (EuclideanSpace.single 2 1) 0 - fderiv ℝ v x (EuclideanSpace.single 0 1) 2,
    fderiv ℝ v x (EuclideanSpace.single 0 1) 1 - fderiv ℝ v x (EuclideanSpace.single 1 1) 0]

end ClayNavierStokes
