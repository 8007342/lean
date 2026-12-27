import Mathlib
import LeanBoard.PlaneSpin.Test
import LeanBoard.Decay.RestTest
import LeanBoard.HeightIndep.Test

/-!
# Hostile tests for the theorem that the greatest spin in the plane never grows

The shear flow of `Test.lean` stands still where it matters: its velocity is at a right angle to the change of its spin,
so the term `(v · ∇)ω` is 0 there. These tests go further.

* `drift_moves`: a flow whose spin pattern is carried along. The theorem applies, and at one place the spin goes from
  the smallest value to the greatest. So the bounds must hold at every place at the earlier time, not only at `x`.
* `false_for_negative_viscosity`: for `ν = -1` the claim is false. The condition `0 ≤ ν` is needed.
* `false_in_space`: in space, without friction, the claim for the length of the spin is false: spin can be stretched.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM LeanBoard.Decay.Test LeanBoard.HeightIndep.Test
open scoped ContDiff

namespace LeanBoard.PlaneSpin.Attack

/-- Layers in the plane, carried across by a wind of speed 1, without friction. -/
noncomputable def drift : Space 2 → ℝ → Space 2 := layers 0 (EuclideanSpace.single 1 1) 0 1

theorem drift_solution : NavierStokesExistenceAndSmoothnessPeriodic 0 (drift · 0) 0 drift fun _ _ => 0 := by
  have h := layers_nsOn 0 (EuclideanSpace.single 1 1 : Space 2) (by decide : (0 : Fin 2) ≠ 1) (uniqueDiffOn_Ici 0)
  exact periodicSolutionOn_Ici.1 ⟨fun x t ht => (h t ht).eqn x, fun x t ht => (h t ht).div_free x, fun _ => rfl,
    fun z hz => (h z.2 hz.2).vel z.1, fun z hz => (h z.2 hz.2).pre z.1, fun t ht => (h t ht).per_v,
    fun t ht => (h t ht).per_p⟩

theorem drift_spin (x : Space 2) (t : ℝ) :
    vorticity (drift · t) x = -(2 * Real.pi * Real.cos (2 * Real.pi * (x 1 - t))) := by
  have h1 : HasFDerivAt (fun x : Space 2 => 2 * Real.pi * (x 1 - t))
      ((2 * Real.pi) • (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)) x :=
    ((EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ).hasFDerivAt.sub_const t).const_mul _
  have h2 := (h1.sin.smul_const (EuclideanSpace.single 0 (1 : ℝ) : Space 2)).const_add
    (EuclideanSpace.single 1 1 : Space 2)
  have e : (drift · t) = fun x : Space 2 => (EuclideanSpace.single 1 1 : Space 2) +
      Real.sin (2 * Real.pi * (x 1 - t)) • EuclideanSpace.single 0 (1 : ℝ) := by
    funext y
    simp [drift, layers, LeanBoard.Decay.Test.fade]
  rw [vorticity, e, h2.fderiv]
  simp
  ring

/-- **The transport is really there.** The theorem gives the range `[-2π, 2π]` for all times. At the place 0 the spin
starts at the lower end and is at the upper end at the time `1/2`: a bound at one place alone is not kept. -/
theorem drift_moves :
    (∀ t ≥ 0, ∀ x, -(2 * Real.pi) ≤ vorticity (drift · t) x ∧ vorticity (drift · t) x ≤ 2 * Real.pi) ∧
    vorticity (drift · 0) 0 = -(2 * Real.pi) ∧ vorticity (drift · (1 / 2)) 0 = 2 * Real.pi := by
  have hp := Real.pi_pos
  refine ⟨plane_spin_range_preserved le_rfl (by linarith) drift_solution fun x => ?_, ?_, ?_⟩
  · rw [drift_spin]
    constructor <;> nlinarith [Real.neg_one_le_cos (2 * Real.pi * (x 1 - 0)), Real.cos_le_one (2 * Real.pi * (x 1 - 0))]
  · simp [drift_spin]
  · rw [drift_spin, show 2 * Real.pi * ((0 : Space 2) 1 - 1 / 2) = -Real.pi by simp; ring, Real.cos_neg, Real.cos_pi]
    ring

/-- **`0 ≤ ν` is needed.** With the viscosity `-1` there is a smooth periodic solution whose spin does grow. -/
theorem false_for_negative_viscosity : ∃ (u₀ : Space 2 → Space 2) (v : Space 2 → ℝ → Space 2) (p : Space 2 → ℝ → ℝ)
    (M : ℝ), NavierStokesExistenceAndSmoothnessPeriodic (-1) u₀ 0 v p ∧ (∀ x, |vorticity u₀ x| ≤ M) ∧
      M < |vorticity (v · 1) 0| := by
  have h := Test.shear_solution (-1)
  have hp := Real.pi_pos
  refine ⟨_, _, _, 2 * Real.pi, h, fun x => ?_, ?_⟩
  · rw [← funext h.initial_condition, Test.shear_vorticity]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, abs_neg, abs_mul, abs_of_pos hp, abs_two]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · rw [Test.shear_vorticity]
    have h1 : 1 < Real.exp (-(4 * Real.pi ^ 2 * -1 * 1)) := Real.one_lt_exp_iff.2 (by
      have : 0 < 4 * Real.pi ^ 2 := by positivity
      linarith)
    simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, mul_one, abs_neg] at h1 ⊢
    rw [abs_of_pos (by positivity)]
    nlinarith

/-- **In space the claim is false.** The stretched flow of `HeightIndep/Test.lean` is an exact solution, no friction.
Every bound for the length of its spin at the start is broken later. -/
theorem false_in_space : PeriodicSolutionOn (Ici 0) 0 (stretch · 0) stretch (fun _ _ => 0) ∧
    ∃ M, (∀ x, ‖curl (stretch · 0) x‖ ≤ M) ∧ ∃ t ≥ 0, M < ‖curl (stretch · t) 0‖ := by
  have hs := stretch_ok.smooth
  have hc : Continuous (curl (stretch · 0)) := by
    have hd : ∀ i : Fin 3, Continuous (D i (stretch · 0)) := fun i => (D_contDiff hs i).continuous
    have h : ∀ i j : Fin 3, Continuous fun x => fderiv ℝ (stretch · 0) x (EuclideanSpace.single i 1) j := fun i j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hd i)
    unfold curl
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (h 1 2).sub (h 2 1)
    · exact (h 2 0).sub (h 0 2)
    · exact (h 0 1).sub (h 1 0)
  have hper : IsOnePeriodic (curl (stretch · 0)) := fun x i => by
    simp only [curl, stretch_ok.isOnePeriodic.fderiv x i]
  obtain ⟨M, hM0, hM⟩ := exists_bound hc hper
  have hp : 0 < 4 * Real.pi ^ 2 := by positivity
  have ht : 0 ≤ (M + 1) / (4 * Real.pi ^ 2) := div_nonneg (by linarith) hp.le
  refine ⟨stretch_solution (uniqueDiffOn_Ici 0), M, hM, _, ht, ?_⟩
  have h := stretch_spin _ ht
  rw [mul_div_cancel₀ _ hp.ne'] at h
  linarith

end LeanBoard.PlaneSpin.Attack
