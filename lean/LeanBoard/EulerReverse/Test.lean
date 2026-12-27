import LeanBoard.EulerReverse.TimeReversal
import LeanBoard.Proofs.Enstrophy.Curl
import LeanBoard.BKM.Calculus

/-!
# Test for `LeanBoard.EulerReverse.TimeReversal`

Uses the explicit periodic 2D shear flow
`v_ν(x, t) = (e^{-4π²νt} sin(2π x₁), 0)`, `p = 0`:
1. When `ν = 0`, `euler_reverse_periodic` produces a genuine non-zero reversed Euler flow
   `(-sin(2π x₁), 0)` on `[0, T]`.
2. When `ν > 0`, the time-reversed flow `-v_ν(x, T - t)` **fails** the Navier–Stokes equation
   on `[0, T]` (`reversed_shear_not_ns`), showing why `ν = 0` is essential: friction gives time
   its direction.
-/

open Set ClayNavierStokes LeanBoard.EulerReverse
open scoped ContDiff Laplacian

namespace LeanBoard.EulerReverse.Test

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
    Real.contDiff_sin.comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst))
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
    ext y; simp; ring
  refine (hsc.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2)).congr_fderiv ?_
  ext y i; simp [ContinuousLinearMap.smulRight_apply]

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
      ext y; simp; ring
    rw [partialD, (hsc.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2)).fderiv,
      shearVel_eq nu x t]
    ext i
    fin_cases i <;> simp
    ring
  dsimp only
  rw [hp00, hp11, zero_add]

private lemma shearVel_dt_Icc (nu : ℝ) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : Space 2) :
    derivWithin (shearVel nu x ·) (Icc 0 T) t = -(4 * Real.pi ^ 2 * nu) • shearVel nu x t := by
  have hlin : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2 * nu * s)) (-(4 * Real.pi ^ 2 * nu)) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * Real.pi ^ 2 * nu)).fun_neg
  have hsc : HasDerivAt (fun s : ℝ => Real.exp (-(4 * Real.pi ^ 2 * nu * s)) * Real.sin (2 * Real.pi * x 1))
      (-(4 * Real.pi ^ 2 * nu) * (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * x 1))) t := by
    refine (hlin.exp.mul_const (Real.sin (2 * Real.pi * x 1))).congr_deriv ?_; ring
  have hd : HasDerivAt (shearVel nu x ·) (-(4 * Real.pi ^ 2 * nu) • shearVel nu x t) t := by
    have e : (shearVel nu x ·) = fun s =>
        (Real.exp (-(4 * Real.pi ^ 2 * nu * s)) * Real.sin (2 * Real.pi * x 1)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := funext fun s => shearVel_eq nu x s
    rw [e, shearVel_eq nu x t]
    exact (hsc.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2)).congr_deriv
      (by simp [smul_smul])
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma shearVel_periodic (nu t : ℝ) : IsOnePeriodic (shearVel nu · t) := by
  intro x i; ext j
  fin_cases j
  · fin_cases i
    · simp [shearVel]
    · simp [shearVel, show 2 * Real.pi * (x 1 + 1) = 2 * Real.pi * x 1 + 2 * Real.pi by ring]
  · simp [shearVel]

private lemma shearVel_div (nu : ℝ) (x : Space 2) (t : ℝ) : divergence (shearVel nu · t) x = 0 := by
  rw [LeanBoard.BKM.divergence_eq]
  simp only [LeanBoard.BKM.D, (shearVel_fderiv nu t x).fderiv, Fin.sum_univ_two]
  simp

theorem shear_periodicOn (nu : ℝ) {T : ℝ} (hT : 0 < T) :
    PeriodicSolutionOn (Icc 0 T) nu shearStart (shearVel nu) shearPres where
  navier_stokes x t ht := by
    rw [shearVel_dt_Icc nu hT ht x, (shearVel_fderiv nu t x).fderiv, shearVel_laplacian]
    have hadv : ((2 * Real.pi * Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 1)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) (shearVel nu x t) = 0 := by
      simp [ContinuousLinearMap.smulRight_apply, shearVel]
    have hgrad : gradient (shearPres · t) x = 0 := by simp [gradient, shearPres]
    rw [hadv, hgrad, add_zero, sub_zero]
    simp [smul_smul]; ring_nf
  div_free x t _ := shearVel_div nu x t
  initial_condition x := by ext i; fin_cases i <;> simp [shearVel, shearStart]
  velocity_smooth := (shearVel_smooth nu).contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ := shearVel_periodic nu t
  isOnePeriodic_pressure _ _ _ _ := rfl

/-- **Non-vacuous test (`ν = 0`):** Reversing the inviscid shear flow on `[0, T]` gives a genuine
non-zero periodic Euler solution. -/
theorem reversed_shear_euler {T : ℝ} (hT : 0 < T) :
    PeriodicSolutionOn (Icc 0 T) 0 (fun x => -shearVel 0 x T)
      (fun x t => -shearVel 0 x (T - t)) (fun x t => shearPres x (T - t)) ∧
    -shearVel 0 !₂[0, 1 / 4] T ≠ 0 := by
  refine ⟨euler_reverse_periodic hT (shear_periodicOn 0 hT), ?_⟩
  intro h
  have h0 := congrArg (fun v : Space 2 => v 0) h
  have hsin : Real.sin (2 * Real.pi * 4⁻¹) = 1 := by
    rw [show 2 * Real.pi * (4⁻¹ : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp [shearVel, hsin] at h0

/-- **Contrast with friction (`ν > 0`):** The time-reversed viscous shear flow is NOT a solution
of the Navier–Stokes equation with viscosity `ν > 0` on `[0, T]`. -/
theorem reversed_shear_not_ns {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) :
    ¬ PeriodicSolutionOn (Icc 0 T) nu (fun x => -shearVel nu x T)
        (fun x t => -shearVel nu x (T - t)) (fun x t => shearPres x (T - t)) := by
  intro hrev
  let x : Space 2 := !₂[0, 1 / 4]
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have heq := hrev.navier_stokes x 0 ht0
  -- Time derivative of `-shearVel nu x (T - s)` at `s = 0` is `-(4π²ν) • shearVel nu x T`
  have hdt : derivWithin (fun s => -shearVel nu x (T - s)) (Icc 0 T) 0 =
      -(4 * Real.pi ^ 2 * nu) • shearVel nu x T := by
    have hlin : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2 * nu * (T - s))) (4 * Real.pi ^ 2 * nu) 0 := by
      have := (((hasDerivAt_const (0 : ℝ) T).sub (hasDerivAt_id 0)).const_mul (4 * Real.pi ^ 2 * nu)).fun_neg
      simpa using this
    have hsc : HasDerivAt (fun s : ℝ => -(Real.exp (-(4 * Real.pi ^ 2 * nu * (T - s))) * Real.sin (2 * Real.pi * x 1)))
        (-(4 * Real.pi ^ 2 * nu *
          (Real.exp (-(4 * Real.pi ^ 2 * nu * (T - 0))) * Real.sin (2 * Real.pi * x 1)))) 0 := by
      refine (hlin.exp.mul_const (Real.sin (2 * Real.pi * x 1))).fun_neg.congr_deriv ?_; ring
    have hd : HasDerivAt (fun s => -shearVel nu x (T - s)) (-(4 * Real.pi ^ 2 * nu) • shearVel nu x T) 0 := by
      have e : (fun s => -shearVel nu x (T - s)) = fun s =>
          (-(Real.exp (-(4 * Real.pi ^ 2 * nu * (T - s))) * Real.sin (2 * Real.pi * x 1))) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        funext s; rw [shearVel_eq nu x (T - s), neg_smul]
      rw [e, shearVel_eq nu x T]
      exact (hsc.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2)).congr_deriv
        (by simp [smul_smul])
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT 0 ht0)
  have hfd : fderiv ℝ (fun y => -shearVel nu y (T - 0)) x = -fderiv ℝ (shearVel nu · T) x := by
    simp only [sub_zero]; exact fderiv_neg
  have hlap : Δ (fun y => -shearVel nu y (T - 0)) x = (4 * Real.pi ^ 2) • shearVel nu x T := by
    simp only [sub_zero]
    rw [show (fun y => -shearVel nu y T) = -(shearVel nu · T) from rfl,
      InnerProductSpace.laplacian_neg]
    change -(Δ (shearVel nu · T) x) = _
    rw [shearVel_laplacian]
    simp
  have hadv : (fderiv ℝ (fun y => -shearVel nu y (T - 0)) x) (-shearVel nu x (T - 0)) = 0 := by
    rw [hfd, sub_zero, (shearVel_fderiv nu T x).fderiv]
    simp [ContinuousLinearMap.smulRight_apply, shearVel]
  have hgrad : gradient (fun y => shearPres y (T - 0)) x = 0 := by simp [gradient, shearPres]
  rw [hdt, hadv, hlap, hgrad, add_zero, sub_zero] at heq
  have h0 := congrArg (fun v : Space 2 => v 0) heq
  have hsin : Real.sin (2 * Real.pi * 4⁻¹) = 1 := by
    rw [show 2 * Real.pi * (4⁻¹ : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp [shearVel, x, hsin] at h0
  have hpos : 0 < 8 * Real.pi ^ 2 * nu * Real.exp (-(4 * Real.pi ^ 2 * nu * T)) := by positivity
  linarith

end LeanBoard.EulerReverse.Test
