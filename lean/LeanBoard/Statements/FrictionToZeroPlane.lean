import LeanBoard.Defs.ClayNavierStokes

/-!
# Statement: as friction goes to zero, periodic flows in the plane tend to the flow without friction

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics (the inviscid limit for smooth flows without walls). Stated for this project, with the definitions of
the Clay statements in dimension 2. This is not the prize problem, which is about dimension 3. That the solutions exist
for all times is not said here: it is `ns2d_global_regularity` for `nu > 0` and `euler_plane_global` for `nu = 0`.
-/

open Set MeasureTheory

namespace ClayNavierStokes

/-- **Friction to zero, in the plane.** Take a smooth flow in the plane without divergence that repeats with period 1
in both directions, and a time `T > 0`. Then there is one number `C` for all viscosities `nu ≥ 0`: if `v` is a smooth
periodic solution with viscosity `nu` and `v₀` one with viscosity 0, both from this start and without outside force,
then up to the time `T` the integral over one box of the squared distance between `v` and `v₀` is at most `C * nu ^ 2`.
So the distance in the square mean goes to 0 at least as fast as `nu`. `C` may depend on the start and on `T`, but not
on `nu`. -/
theorem friction_to_zero_plane {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) {T : ℝ}
    (hT : 0 < T) : ∃ C : ℝ, ∀ nu ≥ 0, ∀ v p v₀ p₀, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p →
      NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v₀ p₀ → ∀ t ∈ Icc 0 T,
        (∫ x in {x : Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖v x t - v₀ x t‖ ^ 2) ≤ C * nu ^ 2 := by
  sorry

end ClayNavierStokes
