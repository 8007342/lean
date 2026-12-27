import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.Decay.Early

/-!
# In a flow with friction, trouble can only come early

The proof is in `LeanBoard/Decay/Early.lean`. Friction uses up the energy, so there is a slow moment before the time
`E / (2 ν³)` is over. From there the theorem on slow flows gives a solution for ever, and the two are joined.
`EarlyTest.lean` has a flow that meets the conditions and is too steep at the start for the theorem on slow flows.
-/

open Set MeasureTheory LeanBoard

namespace ClayNavierStokes

/-- **Trouble can only come early.** Take a flow in space with viscosity (friction) `ν > 0` and without outside force,
which repeats with period 1 in every direction. Let `E` be the integral of its squared speed over one box at the start.
If the flow is smooth at all times `0 ≤ t < T`, for some `T` later than `E / (2 ν³)`, then it goes on smoothly for ever:
there is a smooth periodic solution for all times `t ≥ 0` with the same start and the same velocity before `T`.

So if a flow ever breaks down, it does so no later than at the time `E / (2 ν³)`. That it lasts until then is assumed,
not proved. Nothing is assumed about the time `T` itself. The mathematics is Leray's (1934). -/
theorem trouble_only_early {nu T : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p)
    (hT : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) / (2 * nu ^ 3) < T) :
    ∃ v' p', NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v' p' ∧
      ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t :=
  Decay.trouble_only_early hnu ⟨hsol.navier_stokes, hsol.div_free, hsol.initial_condition, hsol.velocity_smooth,
    hsol.pressure_smooth, hsol.isOnePeriodic_velocity, hsol.isOnePeriodic_pressure⟩ hT

end ClayNavierStokes
