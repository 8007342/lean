import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.Euler2D.SpaceShort

/-!
# A smooth periodic flow in space without friction stays smooth for a short time

The proof is in `LeanBoard/Euler2D/`: `Local.lean` has the bounds for flows with finitely many waves and the limit, and
`SpaceShort.lean` begins with a flow instead of its waves.
-/

open Set

namespace ClayNavierStokes

/-- **Space without friction, for a short time.** Every smooth periodic flow in space without divergence is the start of a
smooth periodic solution with viscosity 0 and without outside force, on some interval `[0, T]` with `T > 0`. It does not
say how long `T` is, or that the solution goes on for all times. -/
theorem euler_space_short_time {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ v p, PeriodicSolutionOn (Icc 0 T) 0 u₀ v p :=
  LeanBoard.Euler2D.space_euler_short_time hu₀

end ClayNavierStokes
