import LeanBoard.NS2D.Global

/-!
# A test of the 2D theorem: a start that is not constant

The conditions on the start in `ns2d_global_regularity` can be met by a flow that moves: the shear flow
`(sin 2πy, 0)` is smooth, periodic and free of divergence, and it is not constant.
-/

namespace LeanBoard.NS2D.GlobalTest

open ClayNavierStokes

/-- A shear flow, `(sin 2πy, 0)`: not constant, and an allowed start. -/
noncomputable def shear (x : Space 2) : Space 2 := Real.sin (2 * Real.pi * x 1) • EuclideanSpace.single 0 1
theorem shear_hasFDerivAt (x : Space 2) : HasFDerivAt shear
    (((Real.cos (2 * Real.pi * x 1) * (2 * Real.pi)) • (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 0 1 : Space 2)) x := by
  have h1 : HasFDerivAt (fun x : Space 2 => x 1) (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ).hasFDerivAt
  have h2 := ((h1.const_mul (2 * Real.pi)).sin).smul_const (EuclideanSpace.single 0 1 : Space 2)
  rw [smul_smul] at h2
  exact h2
theorem shear_ok : InitialVelocityConditionPeriodic shear where
  div_free x := by
    rw [divergence, (shear_hasFDerivAt x).fderiv]
    simp [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two, inner_smul_right,
      EuclideanSpace.inner_single_left]
  smooth := by unfold shear; fun_prop
  isOnePeriodic x i := by
    fin_cases i
    · simp [shear]
    · simp [shear, mul_add]
theorem shear_not_const : shear 0 ≠ shear (EuclideanSpace.single 1 (1 / 4)) := by
  intro h
  have := congrArg (fun v : Space 2 => v 0) h
  have h2 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  simp [shear] at this
  rw [show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring] at this
  simp at this
example : ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 shear 0 v p :=
  LeanBoard.NS2D.ns2d_global_regularity one_pos shear_ok

end LeanBoard.NS2D.GlobalTest
