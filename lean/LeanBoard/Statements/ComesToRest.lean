import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Statement: a flow with friction comes to rest

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics. Stated for this project, with the definitions of the Clay statements in every dimension and a set of
times. This is not the prize problem: the solution is assumed here, and whether it always exists in space is not settled.
-/

open Set MeasureTheory

namespace ClayNavierStokes

variable {n : ℕ}

/-- **A flow with friction comes to rest.** Stir the tea and wait. Let a smooth flow without outside force be given for
the times `0 ≤ t ≤ T`, which repeats with period 1 in every direction and has viscosity (friction) `ν ≥ 0`. Take away
the mean velocity of the start, the average over one box. What is left is the stirring. Its square, integrated over
one box, is at the time `t` at most `exp (-8 π² ν t)` times what it was at the start.

This holds in every dimension, so in the plane and in space. The flow is assumed: it is not shown that one exists up to
the time `T`. Without friction, for `ν = 0`, the factor is 1, and the theorem says only that the stirring does not
grow. -/
theorem comes_to_rest {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space n → Space n}
    {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} (hsol : PeriodicSolutionOn (Icc 0 T) nu u₀ v p) :
    ∀ t ∈ Icc 0 T,
      (∫ x in {x : Space n | ∀ i, x i ∈ Ico (0 : ℝ) 1},
          ‖v x t - ∫ y in {y : Space n | ∀ i, y i ∈ Ico (0 : ℝ) 1}, u₀ y‖ ^ 2) ≤
        Real.exp (-(8 * Real.pi ^ 2 * nu * t)) *
          ∫ x in {x : Space n | ∀ i, x i ∈ Ico (0 : ℝ) 1},
            ‖u₀ x - ∫ y in {y : Space n | ∀ i, y i ∈ Ico (0 : ℝ) 1}, u₀ y‖ ^ 2 := by
  sorry

end ClayNavierStokes
