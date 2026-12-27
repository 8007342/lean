import Mathlib
import LeanBoard.PlaneSpin.MaxSpin

/-!
# Sharpness and non-vacuity test for `LeanBoard.PlaneSpin.MaxSpin`

An explicit periodic 2D shear flow
`v_ν(x, t) = (e^{-4π²νt} sin(2π x₁), 0)`, `p = 0`:
- solves `NavierStokesExistenceAndSmoothnessPeriodic nu shearStart 0 (shearVel nu) shearPres`
  for every `nu : ℝ`,
- has vorticity `ω(x, t) = -2π e^{-4π²νt} cos(2π x₁)`,
- achieves exact equality `⨆ x, |ω(x, t)| = 2π` when `nu = 0` (sharpness),
- strictly decays `|ω(x, t)| < 2π` for all `x` whenever `nu > 0` and `t > 0`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.PlaneSpin
open scoped ContDiff Laplacian

namespace LeanBoard.PlaneSpin.Test

noncomputable def shearStart (x : Space 2) : Space 2 :=
  !₂[Real.sin (2 * Real.pi * x 1), 0]

noncomputable def shearVel (nu : ℝ) (x : Space 2) (t : ℝ) : Space 2 :=
  !₂[Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * x 1), 0]

noncomputable def shearPres (_ : Space 2) (_ : ℝ) : ℝ := 0

private lemma shearVel_eq (nu : ℝ) (x : Space 2) (t : ℝ) :
    shearVel nu x t =
      (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * x 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [shearVel]

private lemma shearVel_smooth (nu : ℝ) :
    ContDiff ℝ ∞ (fun z : Space 2 × ℝ => shearVel nu z.1 z.2) := by
  have e : (fun z : Space 2 × ℝ => shearVel nu z.1 z.2) =
      fun z => (Real.exp (-(4 * Real.pi ^ 2 * nu * z.2)) * Real.sin (2 * Real.pi * z.1 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    funext fun z => shearVel_eq nu z.1 z.2
  rw [e]
  have h1 : ContDiff ℝ ∞ (fun z : Space 2 × ℝ => Real.exp (-(4 * Real.pi ^ 2 * nu * z.2))) :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_snd).neg)
  have h2 : ContDiff ℝ ∞ (fun z : Space 2 × ℝ => Real.sin (2 * Real.pi * z.1 1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst))
  exact (h1.mul h2).smul contDiff_const

private lemma shearVel_fderiv (nu : ℝ) (t : ℝ) (x : Space 2) :
    HasFDerivAt (shearVel nu · t)
      ((2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 1)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) x := by
  have e : (shearVel nu · t) = fun y =>
      (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * y 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    funext fun y => shearVel_eq nu y t
  rw [e]
  have harg : HasFDerivAt (fun y : Space 2 => 2 * Real.pi * y 1)
      ((2 * Real.pi) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Space 2 →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Space 2 →L[ℝ] ℝ).hasFDerivAt.const_mul (2 * Real.pi)
  have hsc : HasFDerivAt
      (fun y : Space 2 => Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * y 1))
      ((2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Space 2 →L[ℝ] ℝ)) x := by
    refine (harg.sin.const_mul (Real.exp (-(4 * Real.pi ^ 2 * nu * t)))).congr_fderiv ?_
    ext y
    simp
    ring
  refine (hsc.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2)).congr_fderiv ?_
  ext y i
  simp [ContinuousLinearMap.smulRight_apply]

private lemma shearVel_div (nu : ℝ) (x : Space 2) (t : ℝ) :
    divergence (shearVel nu · t) x = 0 := by
  rw [LeanBoard.BKM.divergence_eq]
  simp only [LeanBoard.BKM.D, (shearVel_fderiv nu t x).fderiv, Fin.sum_univ_two]
  simp

private lemma shearVel_periodic (nu : ℝ) (t : ℝ) : IsOnePeriodic (shearVel nu · t) := by
  intro x i
  ext j
  fin_cases j
  · fin_cases i
    · simp [shearVel]
    · simp [shearVel, show 2 * Real.pi * (x 1 + 1) = 2 * Real.pi * x 1 + 2 * Real.pi by ring]
  · simp [shearVel]

private lemma shearVel_dt (nu : ℝ) (x : Space 2) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (shearVel nu x ·) (Ici 0) t = -(4 * Real.pi ^ 2 * nu) • shearVel nu x t := by
  have hlin : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2 * nu * s)) (-(4 * Real.pi ^ 2 * nu)) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * Real.pi ^ 2 * nu)).fun_neg
  have hsc : HasDerivAt (fun s : ℝ => Real.exp (-(4 * Real.pi ^ 2 * nu * s)) * Real.sin (2 * Real.pi * x 1))
      (-(4 * Real.pi ^ 2 * nu) * (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * x 1))) t := by
    refine (hlin.exp.mul_const (Real.sin (2 * Real.pi * x 1))).congr_deriv ?_
    ring
  have hd : HasDerivAt (shearVel nu x ·) (-(4 * Real.pi ^ 2 * nu) • shearVel nu x t) t := by
    have e : (shearVel nu x ·) = fun s =>
        (Real.exp (-(4 * Real.pi ^ 2 * nu * s)) * Real.sin (2 * Real.pi * x 1)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := funext fun s => shearVel_eq nu x s
    rw [e, shearVel_eq nu x t]
    exact (hsc.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2)).congr_deriv
      (by simp [smul_smul])
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma shearVel_laplacian (nu : ℝ) (x : Space 2) (t : ℝ) :
    Δ (shearVel nu · t) x = -(4 * Real.pi ^ 2) • shearVel nu x t := by
  have hslice : ContDiff ℝ 2 (shearVel nu · t) :=
    ((shearVel_smooth nu).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  rw [laplacian_eq_partialD hslice]
  have hp0 : partialD 0 (shearVel nu · t) = fun _ => 0 := by
    funext y
    rw [partialD, (shearVel_fderiv nu t y).fderiv]
    simp [ContinuousLinearMap.smulRight_apply]
  have hp1 : partialD 1 (shearVel nu · t) = fun y =>
      (2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * y 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext y
    rw [partialD, (shearVel_fderiv nu t y).fderiv]
    simp [ContinuousLinearMap.smulRight_apply]
  have hp00 : partialD 0 (partialD 0 (shearVel nu · t)) x = 0 := by
    rw [hp0]; simp [partialD]
  have hp11 : partialD 1 (partialD 1 (shearVel nu · t)) x = -(4 * Real.pi ^ 2) • shearVel nu x t := by
    rw [hp1]
    have harg : HasFDerivAt (fun y : Space 2 => 2 * Real.pi * y 1)
        ((2 * Real.pi) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Space 2 →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Space 2 →L[ℝ] ℝ).hasFDerivAt.const_mul (2 * Real.pi)
    have hsc : HasFDerivAt
        (fun y : Space 2 => 2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * y 1))
        ((-(4 * Real.pi ^ 2 * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * x 1))) •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Space 2 →L[ℝ] ℝ)) x := by
      refine (harg.cos.const_mul (2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)))).congr_fderiv ?_
      ext y
      simp
      ring
    rw [partialD, (hsc.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2)).fderiv,
      shearVel_eq nu x t]
    ext i
    fin_cases i <;> simp
    ring
  dsimp only
  rw [hp00, hp11, zero_add]

/-- The explicit 2D shear flow solves the unforced periodic equations for every `nu : ℝ`. -/
theorem shear_solution (nu : ℝ) :
    NavierStokesExistenceAndSmoothnessPeriodic nu shearStart 0 (shearVel nu) shearPres where
  navier_stokes x t ht := by
    rw [shearVel_dt nu x ht, (shearVel_fderiv nu t x).fderiv, shearVel_laplacian]
    have hadv : ((2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 1)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) (shearVel nu x t) = 0 := by
      simp [ContinuousLinearMap.smulRight_apply, shearVel]
    have hgrad : gradient (shearPres · t) x = 0 := by simp [gradient, shearPres]
    rw [hadv, hgrad, add_zero, sub_zero]
    simp [smul_smul]
    ring_nf
  div_free x t _ := shearVel_div nu x t
  initial_condition x := by
    ext i
    fin_cases i <;> simp [shearVel, shearStart]
  velocity_smooth := (shearVel_smooth nu).contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ := shearVel_periodic nu t
  isOnePeriodic_pressure _ _ _ _ := rfl

/-- Exact vorticity formula for the shear flow. -/
theorem shear_vorticity (nu : ℝ) (x : Space 2) (t : ℝ) :
    vorticity (shearVel nu · t) x =
      -(2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 1)) := by
  rw [vorticity, (shearVel_fderiv nu t x).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

/-- Sharpness for `nu = 0`: the supremum of `|ω(x, t)|` stays equal to `2π` for all `t ≥ 0`. -/
theorem shear_sharp_inviscid (t : ℝ) (ht : 0 ≤ t) :
    (⨆ x, |vorticity (shearVel 0 · t) x|) = 2 * Real.pi := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x => ?_
    rw [shear_vorticity]
    simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, abs_neg, abs_mul,
      abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · have hbdd : BddAbove (range fun x => |vorticity (shearVel 0 · t) x|) :=
      ⟨2 * Real.pi, by
        rintro _ ⟨x, rfl⟩
        dsimp only
        rw [shear_vorticity]
        simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, abs_neg, abs_mul,
          abs_of_pos (show 0 < 2 * Real.pi by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)⟩
    refine le_trans ?_ (le_ciSup hbdd 0)
    rw [shear_vorticity]
    simp [abs_of_pos (show 0 < 2 * Real.pi by positivity)]

/-- Strict decay for `nu > 0` and `t > 0`. -/
theorem shear_strict_decay {nu t : ℝ} (hnu : 0 < nu) (ht : 0 < t) :
    ∀ x, |vorticity (shearVel nu · t) x| < 2 * Real.pi := by
  intro x
  rw [shear_vorticity, abs_neg, abs_mul,
    abs_of_pos (show 0 < 2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) by positivity)]
  have hexp : Real.exp (-(4 * Real.pi ^ 2 * nu * t)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  calc 2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * |Real.cos (2 * Real.pi * x 1)|
      ≤ 2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ = 2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) := mul_one _
    _ < 2 * Real.pi * 1 := mul_lt_mul_of_pos_left hexp (by positivity)
    _ = 2 * Real.pi := mul_one _

end LeanBoard.PlaneSpin.Test
