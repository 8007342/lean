import LeanBoard.Defs.ClayNavierStokes

/-!
# Statement: smooth periodic flows in the plane without friction exist for all time

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics (Wolibner, 1933, for flows of this kind). Stated for this project, with the definitions of the Clay
statements in dimension 2 and with viscosity 0. These are the Euler equations.
This is not the prize problem, which is about dimension 3 and about viscosity above 0.
-/

namespace ClayNavierStokes

/-- **The plane without friction.** Take a smooth flow in the plane without divergence that repeats with period 1 in both
directions. With viscosity 0 and without outside force, it is the start of a solution for all times `t ≥ 0`: a velocity `v`
and a pressure `p`, both smooth and periodic. The first `0` is the viscosity, the second the force. -/
theorem euler_plane_global {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p := by
  sorry

end ClayNavierStokes
