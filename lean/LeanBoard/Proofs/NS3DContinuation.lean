import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.NS3D.ClayTimes
import LeanBoard.NS3D.Continuation

/-!
# A periodic flow in space goes on smoothly while its squared gradient stays bounded in the mean

The proof is in `LeanBoard/NS3D/`; `Continuation.lean` restarts the flow shortly before `T` and joins the two pieces.
The last theorem of this file turns the statement around.
-/

open Set MeasureTheory LeanBoard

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
  have h := NS3D.periodicSolutionOn_Ico.1 hsol
  have hu₀ : InitialVelocityConditionPeriodic u₀ := by
    have e : (v · 0) = u₀ := funext h.initial_condition
    exact e ▸ NS3D.halfOpen_slice h ⟨le_rfl, hT⟩
  obtain ⟨δ, v', p', hδ, h1, h2⟩ := NS3D.ns3d_bounded_enstrophy_extends hnu hT hu₀ h hbound
  exact ⟨T + δ, by linarith, v', p', NS3D.periodicSolutionOn_Icc.2 h1, h2⟩

/-- **The same, turned around.** If a smooth periodic solution for the times `0 ≤ t < T` has no continuation past `T`,
then the integral of its squared gradient exceeds every bound before `T`. Whether such a solution
exists is not settled. -/
theorem ns3d_breakdown {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p)
    (hstop : ¬ ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t) :
    ∀ E : ℝ, ∃ t ∈ Ico 0 T, E < ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2 := by
  by_contra h
  push Not at h
  exact hstop (ns3d_continuation hnu hT hsol h)

end ClayNavierStokes
