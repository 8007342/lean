import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.NS3D.SlowFlow

/-!
# Periodic flows in space with little steepness at the start stay smooth for ever

The proof is in `LeanBoard/NS3D/`: `SlowModes.lean` shows that the squared gradient of the flows with finitely many
waves never grows, and `SlowFlow.lean` joins the solutions on every `[0, T]`.
-/

open Set MeasureTheory LeanBoard

namespace ClayNavierStokes

/-- **Flows in space with little steepness at the start stay smooth for ever.** Take a smooth flow in space without
divergence that repeats with period 1 in every direction. If the integral of its squared gradient over one box is at
most `nu ^ 2`, then it is the start of a smooth periodic solution without outside force for all times `t ≥ 0`. The
condition is on the gradient, not on the speed. Nothing is said about flows above that bound. -/
theorem ns3d_slow_global {nu : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀)
    (hslow : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) ≤ nu ^ 2) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p :=
  NS3D.ns3d_slow_global hnu hu₀ hslow

end ClayNavierStokes
