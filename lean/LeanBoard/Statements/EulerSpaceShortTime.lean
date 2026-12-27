import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Statement: a smooth periodic flow in space without friction stays smooth for a short time

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics. Stated for this project, with the definitions of the Clay statements in dimension 3, a set of times and
viscosity 0. These are the Euler equations.
This is not the prize problem, which is about all times and about viscosity above 0.
-/

open Set

namespace ClayNavierStokes

/-- **Space without friction, for a short time.** Every smooth periodic flow in space without divergence is the start of a
smooth periodic solution with viscosity 0 and without outside force, on some interval `[0, T]` with `T > 0`. It does not
say how long `T` is, or that the solution goes on for all times. -/
theorem euler_space_short_time {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ v p, PeriodicSolutionOn (Icc 0 T) 0 u₀ v p := by
  sorry

end ClayNavierStokes
