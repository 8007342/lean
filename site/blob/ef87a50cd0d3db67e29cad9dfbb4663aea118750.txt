import LeanBoard.Defs.ClayNavierStokes

/-!
# Statement: uniqueness of smooth periodic Navier–Stokes solutions

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
A classical fact, stated for this project (problem 10 in `openspec/changes/millennium-program/plan.md`).
-/

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- Two smooth periodic solutions with the same viscosity `ν ≥ 0`, the same starting flow and the same force have
the same velocity at all times. This holds in every dimension. It does not say that a solution exists. -/
theorem periodic_uniqueness {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space n → Space n}
    {f v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p)
    (hw : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f w q) :
    ∀ t ≥ 0, ∀ x, v x t = w x t := by
  sorry

end ClayNavierStokes
