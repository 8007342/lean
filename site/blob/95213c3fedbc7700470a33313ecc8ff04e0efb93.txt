import LeanBoard.Defs.ClayNavierStokes

/-!
# Statement: the definitions of Clay's four statements behave sensibly

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Written for this project (rung 1 of the ladder in `research/lean/millennium-formalisation-status.md`).
-/

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

/-- Five tests of the definitions behind `ClayA` to `ClayD`. They say nothing about whether any of the four
is true. -/
theorem clay_definitions_sane :
    -- rest is a solution on all of space, from allowed data
    (∀ (n : ℕ) (nu : ℝ), InitialVelocityConditionDecay (0 : Space n → Space n) ∧
      ForceConditionDecay (0 : Space n → ℝ → Space n) ∧
      NavierStokesExistenceAndSmoothnessRn (n := n) nu 0 0 0 0) ∧
    -- a constant flow is a periodic solution
    (∀ (n : ℕ) (nu : ℝ) (c : Space n), InitialVelocityConditionPeriodic (fun _ : Space n => c) ∧
      NavierStokesExistenceAndSmoothnessPeriodic nu (fun _ => c) 0 (fun _ _ => c) (fun _ _ => 0)) ∧
    -- the flow `x ↦ x`, which spreads out everywhere, starts no solution, whatever the force
    (∀ (nu : ℝ) (f : Space 3 → ℝ → Space 3),
      ¬ ∃ v p, NavierStokesExistenceAndSmoothness nu (fun x => x) f v p) ∧
    -- with a pressure that is not periodic, a fluid at rest can speed up without any force
    (∀ (n : ℕ) (nu : ℝ) (c : Space n), NavierStokesExistenceAndSmoothness nu 0 0
      (fun _ t => t • c) (fun x _ => -inner ℝ c x)) ∧
    -- a periodic pressure rules that out
    (∀ (n : ℕ) (nu : ℝ) (c : Space n), c ≠ 0 →
      ¬ ∃ p, NavierStokesExistenceAndSmoothnessPeriodic nu 0 0 (fun _ t => t • c) p) := by
  sorry

end ClayNavierStokes
