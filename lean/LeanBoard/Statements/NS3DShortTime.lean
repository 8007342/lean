import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Statement: a smooth periodic flow in space stays smooth for a short time

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics. Stated for this project, with the definitions of the Clay statements in dimension 3 and a set of times.
This is not the prize problem, which is about all times.
-/

open Set

namespace ClayNavierStokes

/-- **Smooth for a short time.** Every smooth periodic flow in space without divergence is the start of a smooth
periodic solution on some interval `[0, T]` with `T > 0`. It does not say how long `T` is, or that the solution
goes on for all times. -/
theorem ns3d_short_time {nu : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ T > 0, ∃ v p, PeriodicSolutionOn (Icc 0 T) nu u₀ v p := by
  sorry

end ClayNavierStokes
