import LeanBoard.NS3D.Continuation
import LeanBoard.NS3D.LocalGlobal

/-!
# A test of the two 3D theorems: their conditions can be met by a flow that is not constant

The shear flow `(sin 2πy, 0, 0)` is smooth, periodic and free of divergence, and it is not constant. The short-time
theorem gives a solution that starts from it. Restricted to `[0, T)`, that solution meets all conditions of the
continuation theorem at once. The condition of the corollary, a solution that cannot be continued, has no such test:
whether one exists is the open question.
-/

open MeasureTheory Set

namespace LeanBoard.NS3D.ContinuationTest

open ClayNavierStokes

/-- A shear flow, `(sin 2πy, 0, 0)`: not constant, and an allowed start. -/
noncomputable def shear (x : Space 3) : Space 3 := Real.sin (2 * Real.pi * x 1) • EuclideanSpace.single 0 1

theorem shear_hasFDerivAt (x : Space 3) : HasFDerivAt shear
    (((Real.cos (2 * Real.pi * x 1) * (2 * Real.pi)) • (EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 0 1 : Space 3)) x := by
  have h1 : HasFDerivAt (fun x : Space 3 => x 1) (EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ).hasFDerivAt
  have h2 := ((h1.const_mul (2 * Real.pi)).sin).smul_const (EuclideanSpace.single 0 1 : Space 3)
  rw [smul_smul] at h2
  exact h2

theorem shear_ok : InitialVelocityConditionPeriodic shear where
  div_free x := by
    rw [divergence, (shear_hasFDerivAt x).fderiv]
    simp [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three, inner_smul_right,
      EuclideanSpace.inner_single_left]
  smooth := by unfold shear; fun_prop
  isOnePeriodic x i := by
    fin_cases i
    · simp [shear]
    · simp [shear, mul_add]
    · simp [shear]

theorem shear_not_const : shear 0 ≠ shear (EuclideanSpace.single 1 (1 / 4)) := by
  intro h
  have := congrArg (fun v : Space 3 => v 0) h
  simp [shear] at this
  rw [show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring] at this
  simp at this

/-- The short-time theorem gives a solution whose velocity is not constant at time 0. -/
theorem short_time_not_const : ∃ T v p, 0 < T ∧ LocalNavierStokesPeriodic 1 T shear v p ∧ ∃ x y, v x 0 ≠ v y 0 := by
  obtain ⟨T, v, p, hT, h⟩ := ns3d_local_regularity one_pos shear_ok
  refine ⟨T, v, p, hT, h, 0, EuclideanSpace.single 1 (1 / 4), ?_⟩
  rw [h.initial_condition, h.initial_condition]
  exact shear_not_const

/-- All conditions of the continuation theorem hold together for a flow that is not constant. -/
theorem continuation_hypotheses_met : ∃ T v p, 0 < T ∧ InitialVelocityConditionPeriodic shear ∧
    HalfOpenNavierStokesPeriodic 1 T shear v p ∧
    (∃ E : ℝ, ∀ t ∈ Ico (0 : ℝ) T,
      (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2) ≤ E) ∧
    ∃ x y, v x 0 ≠ v y 0 := by
  obtain ⟨T, v, p, hT, h, hne⟩ := short_time_not_const
  obtain ⟨E, hE⟩ := exists_enstrophy_bound_Icc hT h.velocity_smooth h.isOnePeriodic_velocity
  exact ⟨T, v, p, hT, shear_ok,
    (h.nsOn.mono (uniqueDiffOn_Ico 0 T) Ico_subset_Icc_self).toHalfOpen h.initial_condition,
    ⟨E, fun t ht => hE t (Ico_subset_Icc_self ht)⟩, hne⟩

/-- So the continuation theorem applies to it. -/
example : ∃ T v p, 0 < T ∧ HalfOpenNavierStokesPeriodic 1 T shear v p ∧
    ∃ δ v' p', 0 < δ ∧ LocalNavierStokesPeriodic 1 (T + δ) shear v' p' ∧ ∀ x, ∀ t ∈ Ico (0 : ℝ) T, v' x t = v x t := by
  obtain ⟨T, v, p, hT, h0, h, hE, -⟩ := continuation_hypotheses_met
  exact ⟨T, v, p, hT, h, ns3d_bounded_enstrophy_extends one_pos hT h0 h hE⟩

end LeanBoard.NS3D.ContinuationTest
