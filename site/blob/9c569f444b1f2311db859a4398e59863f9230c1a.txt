import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Euler2D.Global

/-!
# Smooth periodic flows in the plane without friction exist for all time

The proof is in `LeanBoard/Euler2D/`; `Global.lean` joins its parts: a solution for a short time (`Local.lean`, `Plane.lean`),
a bound on every stretch of time (`Carried.lean`, `LogBound.lean`, `Apriori.lean`), and the joining of the pieces.
-/

namespace ClayNavierStokes

/-- **The plane without friction.** Take a smooth flow in the plane without divergence that repeats with period 1 in both
directions. With viscosity 0 and without outside force, it is the start of a solution for all times `t ≥ 0`: a velocity `v`
and a pressure `p`, both smooth and periodic. The first `0` is the viscosity, the second the force. -/
theorem euler_plane_global {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p :=
  LeanBoard.Euler2D.plane_euler_global hu₀

end ClayNavierStokes
