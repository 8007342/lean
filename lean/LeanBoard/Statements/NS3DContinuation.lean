import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Statement: a periodic flow in space goes on smoothly while its squared gradient stays bounded in the mean

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics. Stated for this project, with the definitions of the Clay statements in dimension 3 and a set of times.
This is not the prize problem. Whether the bound that is assumed here always holds is not settled.
-/

open Set MeasureTheory

namespace ClayNavierStokes

/-- **Smooth as long as the gradient stays bounded in the mean.** Let a smooth periodic solution in space be given for
the times `0 ≤ t < T`, and let the integral of the squared gradient of its velocity over one period stay below some `E`.
Then there is a smooth periodic solution up to some later time `T' > T` with the same velocity before `T`. It does
not say that such an `E` always exists. -/
theorem ns3d_continuation {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p)
    (hbound : ∃ E : ℝ, ∀ t ∈ Ico 0 T,
      (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2) ≤ E) :
    ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  sorry

end ClayNavierStokes
