import LeanBoard.Euler2D.Global
import LeanBoard.Euler2D.Carried

/-!
# A test of the theorem for the plane without friction: a flow that must change

The start is the sum of two shear flows that cross, `(sin 2πy, sin 4πx)`. Each of them alone would stay as it is.
The sum cannot: at `(1/8, 1/4)` it would carry the vorticity from places with another vorticity. So the theorem gives a
solution that is not the start repeated at all times.
-/

open Set ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff

namespace LeanBoard.Euler2D.Test

/-- Two crossing shear flows, `(sin 2πy, sin 4πx)`. -/
noncomputable def cross (x : Space 2) : Space 2 :=
  Real.sin (2 * Real.pi * x 1) • EuclideanSpace.single 0 1 + Real.sin (4 * Real.pi * x 0) • EuclideanSpace.single 1 1

theorem cross_smooth : ContDiff ℝ ∞ cross := by unfold cross; fun_prop

private lemma sin_deriv (c : ℝ) (j : Fin 2) (x : Space 2) : HasFDerivAt (fun x : Space 2 => Real.sin (c * x j))
    (Real.cos (c * x j) • c • (EuclideanSpace.proj j : Space 2 →L[ℝ] ℝ)) x :=
  (((EuclideanSpace.proj j : Space 2 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul c).sin

private lemma cos_deriv (c : ℝ) (j : Fin 2) (x : Space 2) : HasFDerivAt (fun x : Space 2 => Real.cos (c * x j))
    (-Real.sin (c * x j) • c • (EuclideanSpace.proj j : Space 2 →L[ℝ] ℝ)) x :=
  (((EuclideanSpace.proj j : Space 2 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul c).cos

private lemma cross_fderiv (x : Space 2) : HasFDerivAt cross
    ((Real.cos (2 * Real.pi * x 1) • (2 * Real.pi) • (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single 0 1 : Space 2) +
      (Real.cos (4 * Real.pi * x 0) • (4 * Real.pi) • (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single 1 1 : Space 2)) x :=
  ((sin_deriv _ 1 x).smul_const _).add ((sin_deriv _ 0 x).smul_const _)

/-- It is an allowed start. -/
theorem cross_ok : InitialVelocityConditionPeriodic cross where
  div_free x := by
    rw [divergence, (cross_fderiv x).fderiv]
    simp [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two,
      EuclideanSpace.inner_single_left]
  smooth := cross_smooth
  isOnePeriodic x i := by
    have h : Real.sin (4 * Real.pi * (x 0 + 1)) = Real.sin (4 * Real.pi * x 0) := by
      rw [show 4 * Real.pi * (x 0 + 1) = 4 * Real.pi * x 0 + (2 : ℕ) * (2 * Real.pi) by push_cast; ring]
      exact Real.sin_add_nat_mul_two_pi _ _
    fin_cases i
    · simp [cross, h]
    · simp [cross, mul_add]

theorem cross_vorticity : vorticity cross =
    fun x => 4 * Real.pi * Real.cos (4 * Real.pi * x 0) - 2 * Real.pi * Real.cos (2 * Real.pi * x 1) := by
  funext x
  rw [vorticity, (cross_fderiv x).fderiv]
  simp
  ring

/-- **The flow must change.** Every solution from this start is different from it at some later time. -/
theorem cross_moves {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic 0 cross 0 v p) : ∃ t > 0, ∃ x, v x t ≠ cross x := by
  by_contra! hc
  have hon : NSOn 0 (Ici 0) v p := fun t ht =>
    ⟨fun x => by simpa using h.navier_stokes x t ht, fun x => h.div_free x t ht,
      fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩, fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
      h.isOnePeriodic_velocity t ht, h.isOnePeriodic_pressure t ht⟩
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let x : Space 2 := (1 / 8 : ℝ) • EuclideanSpace.single 0 1 + (1 / 4 : ℝ) • EuclideanSpace.single 1 1
  have h1 : fderiv ℝ (fun z : Space 2 × ℝ => vorticity (v · z.2) z.1) (x, 1 / 2) (v x (1 / 2), 1) = 0 :=
    (vorticity_carried (hon.mono (uniqueDiffOn_Ico 0 1) Ico_subset_Ici_self) ht x).1
  have he : (fun z : Space 2 × ℝ => vorticity (v · z.2) z.1) =ᶠ[nhds (x, 1 / 2)] fun z => vorticity cross z.1 := by
    have ho : {z : Space 2 × ℝ | 0 < z.2} ∈ nhds (x, 1 / 2) := (isOpen_lt continuous_const continuous_snd).mem_nhds ht.1
    filter_upwards [ho] with z hz
    rw [show (v · z.2) = cross from funext (hc z.2 hz)]
  have hd : HasFDerivAt (fun z : Space 2 × ℝ => vorticity cross z.1)
      (((4 * Real.pi) • -Real.sin (4 * Real.pi * x 0) • (4 * Real.pi) • (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ) -
        (2 * Real.pi) • -Real.sin (2 * Real.pi * x 1) • (2 * Real.pi) • (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).comp
        (.fst ℝ (Space 2) ℝ)) (x, 1 / 2) := by
    rw [cross_vorticity]
    exact HasFDerivAt.comp (g := fun x : Space 2 =>
      4 * Real.pi * Real.cos (4 * Real.pi * x 0) - 2 * Real.pi * Real.cos (2 * Real.pi * x 1)) (x, 1 / 2)
      (((cos_deriv _ 0 x).const_mul _).sub ((cos_deriv _ 1 x).const_mul _)) hasFDerivAt_fst
  rw [he.fderiv_eq, hd.fderiv, hc _ ht.1] at h1
  have e0 : Real.sin (4 * Real.pi * x 0) = 1 := by
    rw [show 4 * Real.pi * x 0 = Real.pi / 2 by simp [x]; ring, Real.sin_pi_div_two]
  have e1 : Real.sin (2 * Real.pi * x 1) = 1 := by
    rw [show 2 * Real.pi * x 1 = Real.pi / 2 by simp [x]; ring, Real.sin_pi_div_two]
  have h2 : (4 * Real.pi) * (-1 * (4 * Real.pi * 1)) - (2 * Real.pi) * (-1 * (2 * Real.pi * 1)) = 0 := by
    rw [e0, e1] at h1
    simpa [cross, e0, e1] using h1
  nlinarith [Real.pi_pos]

/-- The theorem gives a solution for all times from this start, and it is not at rest: the flow changes. -/
theorem cross_global : ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 0 cross 0 v p ∧
    ∃ t > 0, ∃ x, v x t ≠ cross x := by
  obtain ⟨v, p, h⟩ := plane_euler_global cross_ok
  exact ⟨v, p, h, cross_moves h⟩

end LeanBoard.Euler2D.Test
