import LeanBoard.BKM.Criterion
import LeanBoard.Defs.Curl
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# A periodic flow in space goes on smoothly while the integral of its largest spin is finite

The proof is in `LeanBoard/BKM/`; `Criterion.lean` joins its four steps, and has the form of the textbook too.
The last two theorems of this file turn the statement around.
-/

open Set MeasureTheory

namespace ClayNavierStokes

/-- **The criterion of Beale, Kato and Majda.** Let a smooth periodic solution in space be given for the times
`0 ≤ t < T`, with viscosity `nu ≥ 0`, and let its spin be at most `b(t)` everywhere at the time `t`, where `b` has a
finite integral over `[0, T)`. Then there is a smooth periodic solution up to some later time `T' > T` with the same
velocity before `T`. With `nu = 0` this is about Euler's equations. It does not say that such a `b` always exists. -/
theorem beale_kato_majda {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ico 0 T)) (hω : ∀ t ∈ Ico 0 T, ∀ x, ‖curl (v · t) x‖ ≤ b t) :
    ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t :=
  LeanBoard.BKM.beale_kato_majda hnu hT hsol hb hω

/-- **The same, turned around.** If a smooth periodic solution for the times `0 ≤ t < T` has no continuation past `T`,
then the integral over `[0, T)` of its largest spin is infinite. It does not say that there is such a solution. -/
theorem spin_integral_at_breakdown {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p)
    (hstop : ¬ ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t) :
    ∫⁻ t in Ico 0 T, ⨆ x, ‖curl (v · t) x‖ₑ = ⊤ := by
  by_contra h
  exact hstop (LeanBoard.BKM.beale_kato_majda_integral hnu hT hsol h)

/-- So its spin exceeds every number `W` somewhere, at some time before `T`. -/
theorem spin_unbounded_at_breakdown {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p)
    (hstop : ¬ ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t) :
    ∀ W : ℝ, ∃ t ∈ Ico 0 T, ∃ x, W < ‖curl (v · t) x‖ := by
  by_contra h
  push Not at h
  obtain ⟨W, hW⟩ := h
  exact hstop (LeanBoard.BKM.continues_of_bounded_spin hnu hT hsol hW)

end ClayNavierStokes
