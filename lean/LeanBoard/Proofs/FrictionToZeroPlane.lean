import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Inviscid.Global2D

/-!
# As friction goes to zero, periodic flows in the plane tend to the flow without friction

The proof is in `LeanBoard/Inviscid/`: `L2Rate.lean` compares two flows, `Global2D.lean` puts the plane together. The test
`Test.lean` shows with sliding layers that the power 2 of `nu` cannot be replaced by a larger one.
-/

open Set MeasureTheory

namespace ClayNavierStokes

/-- **Friction to zero, in the plane.** Take a smooth flow in the plane without divergence that repeats with period 1 in
both directions, and a time `T > 0`. Then there is one number `C` for all viscosities `nu ≥ 0`: if `v` is a smooth periodic
solution with viscosity `nu` and `v₀` one with viscosity 0, both from this start and without outside force, then up to the
time `T` the integral over one box of the squared distance between `v` and `v₀` is at most `C * nu ^ 2`. So the distance in
the square mean goes to 0 at least as fast as `nu`. `C` may depend on the start and on `T`, but not on `nu`. -/
theorem friction_to_zero_plane {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) {T : ℝ}
    (hT : 0 < T) : ∃ C : ℝ, ∀ nu ≥ 0, ∀ v p v₀ p₀, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p →
      NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v₀ p₀ → ∀ t ∈ Icc 0 T,
        (∫ x in {x : Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖v x t - v₀ x t‖ ^ 2) ≤ C * nu ^ 2 := by
  obtain ⟨-, -, h⟩ := LeanBoard.Inviscid.inviscid_limit_2d_global hu₀
  obtain ⟨C, -, hC⟩ := h T hT
  exact ⟨C, fun nu hnu v p v₀ p₀ hv hv₀ => hC hnu hv hv₀⟩

/-- The solutions that the theorem speaks about exist, for every viscosity `nu ≥ 0` and for all times. -/
theorem friction_to_zero_plane_exists {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∀ nu ≥ 0, ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := fun nu hnu => by
  obtain ⟨h₀, h, -⟩ := LeanBoard.Inviscid.inviscid_limit_2d_global hu₀
  rcases hnu.eq_or_lt with rfl | hpos
  exacts [h₀, h nu hpos]

end ClayNavierStokes
