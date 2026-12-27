import Mathlib
import LeanBoard.Decay.Early
import LeanBoard.Decay.RestTest

/-!
# A test: the theorem on early trouble reaches starts that are too steep for the theorem on slow flows

The sliding layers of `RestTest.lean`, met a time `ν` earlier, are stronger by the factor `e^(4π²ν²)`:
`loud(x, t) = c + e^(-4π²ν(t - ν)) sin (2π (x₁ - c₁ (t - ν))) e₀`.
Their start has a squared gradient whose integral is above `ν²`, for every `ν > 0`. So `ns3d_slow_global` does not apply
to it (`loud_not_slow`). But it is a smooth solution on every `[0, T)`, so `trouble_only_early` applies (`loud_early`).

This flow has a formula, so that it goes on for ever is no news. The test shows that the conditions of the theorem can
be met by a real flow, and by one that the slow theorem does not cover.
-/

open MeasureTheory Set ClayNavierStokes LeanBoard.NS3D

namespace LeanBoard.Decay.Test

/-- The sliding layers in space, met a time `ν` earlier. -/
noncomputable def loud (nu : ℝ) (c : Space 3) (x : Space 3) (t : ℝ) : Space 3 := layers nu c 0 1 x (-nu + t)

/-- It is a smooth solution on every `[0, T)`. -/
theorem loud_halfOpen (nu T : ℝ) (c : Space 3) :
    HalfOpenNavierStokesPeriodic nu T (loud nu c · 0) (loud nu c) fun _ _ => 0 :=
  ((layers_nsOn nu c (by decide : (0 : Fin 3) ≠ 1) uniqueDiffOn_univ).shift (c := -nu) (uniqueDiffOn_Ico 0 T)
    fun _ _ => mem_univ _).toHalfOpen fun _ => rfl

/-- It is an allowed start. -/
theorem loud_ok (nu : ℝ) (c : Space 3) : InitialVelocityConditionPeriodic (loud nu c · 0) :=
  halfOpen_slice (loud_halfOpen nu 1 c) ⟨le_rfl, one_pos⟩

/-- Its start is the wind plus layers of strength `e^(4π²ν²)`. -/
theorem loud_start (nu : ℝ) (c x : Space 3) : loud nu c x 0 =
    c + (Real.exp (4 * Real.pi ^ 2 * nu ^ 2) * Real.sin (2 * Real.pi * (x 1 + c 1 * nu))) •
      EuclideanSpace.single 0 1 := by
  have e1 : -(4 * Real.pi ^ 2 * nu * (-nu + 0)) = 4 * Real.pi ^ 2 * nu ^ 2 := by ring
  have e2 : x 1 - c 1 * (-nu + 0) = x 1 + c 1 * nu := by ring
  rw [loud, layers, fade, e1, e2]

/-- **Its start is too steep for the theorem on slow flows,** whatever the viscosity `ν > 0`. -/
theorem loud_not_slow {nu : ℝ} (hnu : 0 < nu) (c : Space 3) :
    nu ^ 2 < ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (loud nu c · 0) x‖ ^ 2 := by
  have hs : ContDiff ℝ 1 (loud nu c · 0) := (loud_ok nu c).smooth.of_le (by simp)
  have hc := hs.continuous_fderiv one_ne_zero
  -- only the direction across the layers counts
  have h0 : ∀ k : Fin 3, k ≠ 1 → ∀ x, fderiv ℝ (loud nu c · 0) x (EuclideanSpace.single k 1) = 0 := fun k hk x => by
    rw [← (hs.differentiable one_ne_zero x).lineDeriv_eq_fderiv, lineDeriv]
    have : (fun r : ℝ => loud nu c (x + r • EuclideanSpace.single k 1) 0) = fun _ => loud nu c x 0 := funext fun r => by
      simp [loud, layers, hk.symm]
    rw [this, deriv_const]
  have h1 : steepness (loud nu c · 0) ≤ ∫ x in box 3, ‖fderiv ℝ (loud nu c · 0) x‖ ^ 2 := by
    rw [steepness, Finset.sum_eq_single 1 (fun k _ hk => by simp [h0 k hk]) (by simp)]
    refine integral_mono (integrableOn_box ((hc.clm_apply continuous_const).norm.pow 2))
      (integrableOn_box (hc.norm.pow 2)) fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa using (fderiv ℝ (loud nu c · 0) x).le_opNorm (EuclideanSpace.single 1 1)
  have h2 := poincare_box hs (loud_ok nu c).isOnePeriodic
  simp only [loud] at h2
  rw [layers_mean, layers_energy] at h2
  change _ ≤ steepness (loud nu c · 0) at h2
  have e : -(8 * Real.pi ^ 2 * nu * (-nu + 0)) = 8 * Real.pi ^ 2 * nu ^ 2 := by ring
  rw [e] at h2
  have h3 := Real.add_one_le_exp (8 * Real.pi ^ 2 * nu ^ 2)
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hn : 0 < nu ^ 2 := by positivity
  have h4 : nu ^ 2 < 8 * Real.pi ^ 2 * nu ^ 2 := by nlinarith
  have h5 : Real.exp (8 * Real.pi ^ 2 * nu ^ 2) ≤ 4 * Real.pi ^ 2 * (Real.exp (8 * Real.pi ^ 2 * nu ^ 2) / 2) := by
    nlinarith [Real.exp_pos (8 * Real.pi ^ 2 * nu ^ 2)]
  exact (by linarith : nu ^ 2 < steepness (loud nu c · 0)).trans_le h1

/-- **The theorem applies where the slow theorem does not.** For every `ν > 0` and every wind `c`, this start is
allowed, is too steep for `ns3d_slow_global`, and has a smooth solution on `[0, T)` for some `T` beyond the time
of `trouble_only_early`. The theorem then gives a solution for ever that agrees with it before `T`. -/
theorem loud_early {nu : ℝ} (hnu : 0 < nu) (c : Space 3) :
    InitialVelocityConditionPeriodic (loud nu c · 0) ∧
    ¬ (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (loud nu c · 0) x‖ ^ 2) ≤ nu ^ 2 ∧
    ∃ T, (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖loud nu c x 0‖ ^ 2) / (2 * nu ^ 3) < T ∧
      HalfOpenNavierStokesPeriodic nu T (loud nu c · 0) (loud nu c) (fun _ _ => 0) ∧
      ∃ v' p', NavierStokesExistenceAndSmoothnessPeriodic nu (loud nu c · 0) 0 v' p' ∧
        ∀ x, ∀ t ∈ Ico 0 T, v' x t = loud nu c x t :=
  ⟨loud_ok nu c, (loud_not_slow hnu c).not_ge, _, lt_add_one _, loud_halfOpen nu _ c,
    trouble_only_early hnu (loud_halfOpen nu _ c) (lt_add_one _)⟩

/-- The form with the logarithm applies to it too. -/
example {nu : ℝ} (hnu : 0 < nu) (c : Space 3) : ∃ T v' p',
    NavierStokesExistenceAndSmoothnessPeriodic nu (loud nu c · 0) 0 v' p' ∧
      ∀ x, ∀ t ∈ Ico 0 T, v' x t = loud nu c x t :=
  ⟨_, trouble_only_early_log hnu (loud_halfOpen nu _ c) (lt_add_one _)⟩

end LeanBoard.Decay.Test
