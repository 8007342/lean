import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Statement: in a flow with friction, trouble can only come early

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics (Leray 1934). Stated for this project, with the definitions of the Clay statements in dimension 3 and
a set of times. This is not the prize problem: that the flow stays smooth up to the time below is assumed here. Whether
every flow does so is not settled.
-/

open Set MeasureTheory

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
      ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  sorry

end ClayNavierStokes
