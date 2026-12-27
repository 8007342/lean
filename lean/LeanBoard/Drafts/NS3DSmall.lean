import LeanBoard.Defs.ClayNavierStokes

/-!
# DRAFT: slow periodic flows in space stay smooth for ever

**Status: DRAFT, not trusted.** One statement, with `sorry`. The proof is in `LeanBoard/NS3D/SlowFlow.lean`.
Known mathematics (small data). It says nothing about fast flows, so nothing about the prize problem.

Points to attack:
* The conclusion is Clay's own definition of a periodic solution for all times, with force 0, as in `NS2D.lean`.
* The bound has the same box and the same operator norm as in `ns3d_continuation`. The constant is 1: no hidden `c`.
* The period is 1 and lengths have no unit here, so `ν` alone sets the scale. The bound says that a Reynolds number,
  built from the period and the mean size of the gradient, is at most 1.
* The mean velocity is free: `u₀` and `u₀ + constant` meet the same condition.
-/

open Set MeasureTheory ClayNavierStokes

namespace ClayNavierStokes

/-- **Slow flows in space stay smooth for ever.** Take a smooth flow in space without divergence that repeats with
period 1 in every direction. If the integral of its squared gradient over one box is at most `nu ^ 2`, then it is the
start of a smooth periodic solution without outside force for all times `t ≥ 0`. It says nothing about flows above that
bound. -/
theorem ns3d_slow_global {nu : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀)
    (hslow : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) ≤ nu ^ 2) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  sorry

end ClayNavierStokes
