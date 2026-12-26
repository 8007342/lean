import Mathlib
import LeanBoard.NS2D.Defs

/-! L4: Ladyzhenskaya's inequality on the unit square, for periodic functions. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- **L4:** Periodic Ladyzhenskaya inequality on the unit 2-torus `[0, 1)²`. -/
theorem periodic_ladyzhenskaya_2d :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ClayNavierStokes.Space 2 → ℝ,
      ContDiff ℝ 1 f → ClayNavierStokes.IsOnePeriodic f →
      (∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 4) ≤
        C * (∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 2) *
          ((∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 2) +
           ∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ f x‖ ^ 2) := by
  sorry

end LeanBoard.NS2D
