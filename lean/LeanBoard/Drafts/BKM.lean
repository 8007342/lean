import LeanBoard.BKM.Calculus
import LeanBoard.NS3D.Continuation
import LeanBoard.NS3D.ClayTimes

/-!
# DRAFT: the criterion of Beale, Kato and Majda for smooth periodic flows in space

**Status: DRAFT, not trusted.** The proposed statement is `beale_kato_majda`. The milestones `K1` to `K4` have `sorry`
here; the end proof from them has none. Plan: `plan/bkm.md`. Known mathematics (Beale, Kato, Majda 1984).

The maximum of the spin is given through any function `b`, integrable on `[0, T)`, with `|curl v(x, t)| ≤ b(t)` for all
`x`. This is the textbook condition `∫₀ᵀ max |ω| dt < ∞`: the smallest such `b` is the maximum itself.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.BKM

/-- **K1.** The logarithmic estimate in space: the maximum of the spin bounds the first derivatives, up to the logarithm
of the size of the third derivatives. The mean velocity plays no part. -/
theorem gradient_log_bound3 : ∃ C : ℝ, 0 < C ∧ ∀ u : Space 3 → Space 3, InitialVelocityConditionPeriodic u →
    ∀ W : ℝ, (∀ x, ‖curl u x‖ ≤ W) → ∀ x, ‖fderiv ℝ u x‖ ≤ C * ((1 + W) * (1 + Real.log (1 + third u))) := by
  sorry

/-- **K2.** The growth of the third derivatives: at most the maximum of the gradient times their size, for every
viscosity `nu ≥ 0` with one constant. -/
theorem third_growth : ∃ C : ℝ, 0 < C ∧ ∀ (nu S : ℝ) (v : Space 3 → ℝ → Space 3) (p : Space 3 → ℝ → ℝ), 0 ≤ nu → 0 < S →
    NSOn nu (Icc 0 S) v p → ContinuousOn (fun t => third (v · t)) (Icc 0 S) ∧
      ∀ t ∈ Ioo 0 S, ∃ d, HasDerivAt (fun t => third (v · t)) d t ∧
        ∀ M : ℝ, 0 < M → (∀ x, ‖fderiv ℝ (v · t) x‖ ≤ M) → d ≤ C * (M * third (v · t)) := by
  sorry

/-- **K3.** With an integrable bound of the spin the third derivatives stay bounded up to `T`. -/
theorem third_bounded {nu T : ℝ} (hnu : 0 ≤ nu) {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (hv : NSOn nu (Ico 0 T) v p) {b : ℝ → ℝ} (hb : IntegrableOn b (Ico 0 T))
    (hω : ∀ t ∈ Ico 0 T, ∀ x, ‖curl (v · t) x‖ ≤ b t) : ∃ B : ℝ, ∀ t ∈ Ico 0 T, third (v · t) ≤ B := by
  sorry

/-- **K4.** A local solution for every viscosity `nu ≥ 0`, for a time that depends only on the energy and the size of
the third derivatives. -/
theorem local_of_third (R : ℝ) : ∃ τ : ℝ, 0 < τ ∧ ∀ (nu : ℝ) (u₀ : Space 3 → Space 3), 0 ≤ nu →
    InitialVelocityConditionPeriodic u₀ → (∫ x in box 3, ‖u₀ x‖ ^ 2) + third u₀ ≤ R →
    ∃ v p, LocalNavierStokesPeriodic nu τ u₀ v p := by
  sorry

/-- **The criterion of Beale, Kato and Majda.** Let a smooth periodic solution in space be given for the times
`0 ≤ t < T`, with viscosity `nu ≥ 0`, and let its spin be at most `b(t)` everywhere at the time `t`, where `b` has a
finite integral over `[0, T)`. Then there is a smooth periodic solution up to some later time `T' > T` with the same
velocity before `T`. With `nu = 0` this is about Euler's equations. It does not say that such a `b` always exists. -/
theorem beale_kato_majda {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ico 0 T)) (hω : ∀ t ∈ Ico 0 T, ∀ x, ‖curl (v · t) x‖ ≤ b t) :
    ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  have hs := periodicSolutionOn_Ico.1 hsol
  obtain ⟨B, hB⟩ := third_bounded hnu hs.nsOn hb hω
  obtain ⟨τ, hτ, hloc⟩ := local_of_third ((∫ x in box 3, ‖u₀ x‖ ^ 2) + B)
  have ht₀ : max 0 (T - τ / 2) ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  have hlt : T < max 0 (T - τ / 2) + τ := by linarith [le_max_right 0 (T - τ / 2)]
  obtain ⟨w, q, hw⟩ := hloc nu _ hnu (halfOpen_slice hs ht₀) (add_le_add (halfOpen_energy_le hnu hs ht₀) (hB _ ht₀))
  obtain ⟨v', p', h1, h2⟩ := glue_restart hnu ht₀ hlt hs hw
  exact ⟨_, hlt, v', p', periodicSolutionOn_Icc.2 h1, h2⟩

end LeanBoard.BKM
