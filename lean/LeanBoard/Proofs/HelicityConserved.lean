import LeanBoard.Defs.Curl
import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.Helicity.Conserved

/-!
# The helicity of a periodic flow in space without friction does not change

The proof is in `LeanBoard/Helicity/`; `Conserved.lean` has the law with friction too, and there the helicity can
change. Tests: `Test.lean` and `ChangingTest.lean`, with flows whose helicity is `2π`.
-/

open Set MeasureTheory

namespace ClayNavierStokes

/-- **The helicity does not change.** Let a smooth periodic solution in space be given for the times `0 ≤ t ≤ T`, with
viscosity 0 and without outside force. At each time, multiply the velocity and the spin at every point (the inner
product) and take the integral over one box. This number, the helicity, is the same at every time `t` as at the time 0.
It can be positive, negative or 0. The `0` after `Icc 0 T` is the viscosity. -/
theorem helicity_conserved {T : ℝ} (hT : 0 < T) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Icc 0 T) 0 u₀ v p) : ∀ t ∈ Icc 0 T,
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x t) (curl (v · t) x) =
      ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x 0) (curl (v · 0) x) :=
  LeanBoard.Helicity.helicity_conserved hT hsol

/-- The same for all times, if the smooth solution lasts for ever. -/
theorem helicity_conserved_global {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (hsol : NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p) : ∀ t ≥ 0,
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x t) (curl (v · t) x) =
      ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x 0) (curl (v · 0) x) :=
  LeanBoard.Helicity.helicity_conserved_forever hsol

end ClayNavierStokes
