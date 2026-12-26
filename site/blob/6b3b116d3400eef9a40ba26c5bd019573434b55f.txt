import LeanBoard.Defs.ClayNavierStokes

/-!
# Statement: smooth periodic flows in the plane exist for all time

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics (Leray, Ladyzhenskaya). Stated for this project, with the definitions of the Clay statements in dimension 2.
This is not the prize problem, which is about dimension 3.
-/

namespace ClayNavierStokes

/-- Take a smooth flow in the plane without divergence that repeats with period 1 in both directions. For every
viscosity `nu > 0` and without outside force, it is the start of a solution of the Navier–Stokes equations for all times
`t ≥ 0`: a velocity `v` and a pressure `p`, both smooth and periodic. -/
theorem plane_global_regularity {nu : ℝ} (hnu : 0 < nu)
    {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  sorry

end ClayNavierStokes
