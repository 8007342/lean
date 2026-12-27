import LeanBoard.Defs.ClayNavierStokes

/-!
# Statement: periodic flows in space with little steepness at the start stay smooth for ever

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics (small data). Stated for this project, with the definitions of the Clay statements in dimension 3.
This is not the prize problem, which is about all starts. Nothing is said here about a start above the bound.
-/

open Set MeasureTheory

namespace ClayNavierStokes

/-- **Flows in space with little steepness at the start stay smooth for ever.** Take a smooth flow in space without
divergence that repeats with period 1 in every direction. If the integral of its squared gradient over one box is at
most `nu ^ 2`, then it is the start of a smooth periodic solution without outside force for all times `t ≥ 0`. The
condition is on the gradient, not on the speed. Nothing is said about flows above that bound. -/
theorem ns3d_slow_global {nu : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀)
    (hslow : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) ≤ nu ^ 2) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  sorry

end ClayNavierStokes
