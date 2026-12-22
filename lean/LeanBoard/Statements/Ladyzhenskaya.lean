import LeanBoard.Defs.NavierStokes

/-!
# Statement: Ladyzhenskaya's inequality in the plane

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
A classical fact, stated for this project (rung 5 of the ladder in
`research/lean/millennium-formalisation-status.md`).
-/

open MeasureTheory

namespace NavierStokes

/-- One constant `C` works for every `C¹` field `u` with compact support in the plane:
`∫ |u|⁴ ≤ C (∫ |u|²) (∫ |Du|²)`. The size of `Du x` is its operator norm. -/
theorem ladyzhenskaya : ∃ C : ℝ, ∀ u : Space 2 → Space 2, ContDiff ℝ 1 u → HasCompactSupport u →
    ∫ x, ‖u x‖ ^ 4 ≤ C * (∫ x, ‖u x‖ ^ 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  sorry

end NavierStokes
