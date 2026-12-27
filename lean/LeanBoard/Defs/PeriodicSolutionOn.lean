import LeanBoard.Defs.ClayNavierStokes

/-!
# A smooth periodic solution on a set of times

Clay's statements speak of all times `t ≥ 0`. Two theorems here speak of `0 ≤ t ≤ T` and of `0 ≤ t < T`. So this file repeats
Clay's definition of a periodic solution without force, with a set of times `J` in the place of `[0, ∞)`. The theorem
`periodicSolutionOn_Ici` proves that `J = [0, ∞)` gives back Clay's own definition.

Two limits. `derivWithin` is the usual derivative, or the one-sided derivative at an end, only where `J` is an interval with more than
one point. And the condition on the start speaks of the time 0, so `J` should contain 0. Both theorems use such a `J`.
-/

open ContDiff Set InnerProductSpace
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- `(v, p)` is a smooth 1-periodic solution of the Navier–Stokes equations without force, with viscosity `ν` and the
starting flow `u₀`, for the times in `J`. This is Clay's definition with `J` in the place of `[0, ∞)`. -/
structure PeriodicSolutionOn (J : Set ℝ) (nu : ℝ) (u₀ : Space n → Space n)
    (v : Space n → ℝ → Space n) (p : Space n → ℝ → ℝ) : Prop where
  /-- The equation `∂v/∂t + (v · ∇)v = νΔv - ∇p`. -/
  navier_stokes : ∀ x, ∀ t ∈ J,
    derivWithin (v x ·) J t + fderiv ℝ (v · t) x (v x t) = nu • Δ (v · t) x - gradient (p · t) x
  /-- The flow neither spreads out nor piles up anywhere. -/
  div_free : ∀ x, ∀ t ∈ J, divergence (v · t) x = 0
  /-- At time 0 the flow is `u₀`. -/
  initial_condition : ∀ x, v x 0 = u₀ x
  /-- The velocity is smooth in space and time together, up to the ends of `J` that belong to `J`. -/
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ J)
  /-- So is the pressure. -/
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ J)
  /-- The velocity repeats with period 1 in every direction. -/
  isOnePeriodic_velocity : ∀ t ∈ J, IsOnePeriodic (v · t)
  /-- So does the pressure. -/
  isOnePeriodic_pressure : ∀ t ∈ J, IsOnePeriodic (p · t)

/-- For all times from 0 on, this is Clay's periodic solution without force. -/
theorem periodicSolutionOn_Ici {nu : ℝ} {u₀ : Space n → Space n} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} :
    PeriodicSolutionOn (Ici 0) nu u₀ v p ↔ NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  constructor
  · intro h
    exact ⟨⟨fun x t ht => by simpa using h.navier_stokes x t ht, h.div_free, h.initial_condition, h.velocity_smooth,
      h.pressure_smooth⟩, h.isOnePeriodic_velocity, h.isOnePeriodic_pressure⟩
  · intro h
    exact ⟨fun x t ht => by simpa using h.navier_stokes x t ht, h.div_free, h.initial_condition, h.velocity_smooth,
      h.pressure_smooth, h.isOnePeriodic_velocity, h.isOnePeriodic_pressure⟩

end ClayNavierStokes
