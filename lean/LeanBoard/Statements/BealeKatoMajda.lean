import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.Curl
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Statement: a periodic flow in space goes on smoothly while the integral of its largest spin is finite

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics: the criterion of Beale, Kato and Majda. Stated for this project, with the definitions of the Clay
statements in dimension 3, a set of times and viscosity `nu ≥ 0`. This is not the prize problem. It does not say that a
flow breaks down, and not that the bound that is assumed here always exists.
-/

open Set MeasureTheory

namespace ClayNavierStokes

/-- **The criterion of Beale, Kato and Majda.** Let a smooth periodic solution in space be given for the times
`0 ≤ t < T`, with viscosity `nu ≥ 0` and without outside force. Let its spin be at most `b(t)` everywhere at the time
`t`, where `b` has a finite integral over `[0, T)`. Then there is a smooth periodic solution up to some later time `T' > T` with the same
velocity before `T`. With `nu = 0` this is about Euler's equations. It does not say that such a `b` always exists. -/
theorem beale_kato_majda {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ico 0 T)) (hω : ∀ t ∈ Ico 0 T, ∀ x, ‖curl (v · t) x‖ ≤ b t) :
    ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  sorry

end ClayNavierStokes
