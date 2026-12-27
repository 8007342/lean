import LeanBoard.Defs.ClayNavierStokes

/-!
# Statement: periodic flows in space that are the same at every height stay smooth for ever

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics (flows that do not depend on one coordinate). Stated for this project, with the definitions of the Clay
statements in dimension 3. This is not the prize problem, which is about all starts. Nothing is said here about a start
that changes with the height.
-/

namespace ClayNavierStokes

/-- **Flows that are the same at every height stay smooth for ever.** Take a smooth flow in space without divergence
that repeats with period 1 in every direction. Let it be the same at every height: going up or down by any number `h`
does not change the velocity. The water may still rise and fall. Then for every viscosity `nu ≥ 0` this flow is the
start of a smooth periodic solution without outside force for all times `t ≥ 0`, and that solution is the same at every
height at every time. With `nu = 0` this is about Euler's equations. The number 2 names the third direction, the
height, because Lean counts 0, 1, 2. -/
theorem ns3d_same_height_global {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space 3 → Space 3}
    (hu₀ : InitialVelocityConditionPeriodic u₀)
    (hheight : ∀ (x : Space 3) (h : ℝ), u₀ (x + h • EuclideanSpace.single 2 1) = u₀ x) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p ∧
      ∀ t ≥ 0, ∀ (x : Space 3) (h : ℝ), v (x + h • EuclideanSpace.single 2 1) t = v x t := by
  sorry

end ClayNavierStokes
