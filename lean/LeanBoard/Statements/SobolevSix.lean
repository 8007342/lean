import LeanBoard.Defs.NavierStokes

/-!
# Statement: Sobolev's inequality in space, from the gradient in `L²` to the flow in `L⁶`

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
A classical fact, stated for this project (problem 5 in `openspec/changes/millennium-program/plan.md`).
-/

open MeasureTheory

namespace NavierStokes

/-- One constant `C` works for every `C¹` field `u` with compact support in space:
`∫ |u|⁶ ≤ C (∫ |Du|²)³`. The size of `Du x` is its operator norm. -/
theorem sobolev_six : ∃ C : ℝ, ∀ u : Space 3 → Space 3, ContDiff ℝ 1 u → HasCompactSupport u →
    ∫ x, ‖u x‖ ^ 6 ≤ C * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ 3 := by
  sorry

end NavierStokes
