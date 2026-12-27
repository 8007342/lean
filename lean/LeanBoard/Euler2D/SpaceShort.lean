import LeanBoard.Euler2D.Local
import LeanBoard.NS3D.FourierBridge
import LeanBoard.NS3D.ClayTimes

/-!
# Space without friction: every smooth periodic start has a smooth flow for a short time

`E3` of `plan/euler-2d.md` for a start given as a flow, not as modes. Known mathematics. How long the smooth flow lasts
in space is not settled by it.
-/

open Set ClayNavierStokes LeanBoard.NS3D

namespace LeanBoard.Euler2D

/-- **Space without friction, for a short time.** Every smooth flow in space without divergence that repeats with period
1 in all three directions is the start of a smooth periodic solution of Euler's equations on some `[0, T]`, `T > 0`. -/
theorem space_euler_short_time {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ v p, PeriodicSolutionOn (Icc 0 T) 0 u₀ v p := by
  obtain ⟨m₀, -, h1, h2, h3, h4⟩ := initial_data_to_modes3_coeff hu₀
  obtain ⟨T, hT, h⟩ := euler3_local (sobolevNormSq3 3 m₀)
  obtain ⟨v, p, hv⟩ := h u₀ m₀ h1 h2 h3 h4 le_rfl
  exact ⟨T, hT, v, p, periodicSolutionOn_Icc.2 hv⟩

end LeanBoard.Euler2D
