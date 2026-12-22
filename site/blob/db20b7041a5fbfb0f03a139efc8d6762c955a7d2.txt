import Mathlib

/-!
# Definitions: the Navier–Stokes equations without outside force

Trusted: this file's hash is in `lean/statements.lock`. Written for this project, for smooth flows in
`n`-dimensional space and all times `t ≥ 0`. This is not one of Clay's four statements: it asks for no
bound on the energy and no decay.

Lean's derivative is 0 where a function has none, so the equations mean what they should only together
with the smoothness fields.
-/

open Set
open scoped Laplacian ContDiff

namespace NavierStokes

/-- `n`-dimensional Euclidean space. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The divergence of a vector field: the sum of the `∂vᵢ/∂xᵢ`. -/
noncomputable def divergence {n : ℕ} (v : Space n → Space n) (x : Space n) : ℝ :=
  ∑ i, fderiv ℝ v x (EuclideanSpace.single i 1) i

/-- The velocity `u` and pressure `p`, smooth up to time 0, solve
`∂ₜu + (u·∇)u = νΔu - ∇p`, `div u = 0`. At time 0 the first equation follows by continuity. -/
structure IsSolution {n : ℕ} (ν : ℝ) (u : ℝ → Space n → Space n) (p : ℝ → Space n → ℝ) : Prop where
  smooth_u : ContDiffOn ℝ ∞ (fun z : ℝ × Space n => u z.1 z.2) (Ici 0 ×ˢ univ)
  smooth_p : ContDiffOn ℝ ∞ (fun z : ℝ × Space n => p z.1 z.2) (Ici 0 ×ˢ univ)
  momentum : ∀ t > 0, ∀ x, deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x) =
    ν • Δ (u t) x - gradient (p t) x
  incompressible : ∀ t ≥ 0, ∀ x, divergence (u t) x = 0

end NavierStokes
