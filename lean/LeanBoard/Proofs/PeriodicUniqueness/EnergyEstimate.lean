import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.Transport
import LeanBoard.Proofs.PeriodicUniqueness.Pressure
import LeanBoard.Proofs.PeriodicUniqueness.Viscous

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- The energy of the difference of two solutions grows at most in proportion to itself. -/
theorem energy_deriv_le {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space n → Space n} {f v w : Space n → ℝ → Space n}
    {p q : Space n → ℝ → ℝ} (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p)
    (hw : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f w q) {t M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ M) :
    (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - w x s) (Ici 0) t) (v x t - w x t)) ≤
      2 * M * ∫ x in box n, ‖v x t - w x t‖ ^ 2 := by
  have sv := contDiff_slice hv.velocity_smooth ht
  have sw := contDiff_slice hw.velocity_smooth ht
  have sp := contDiff_slice hv.pressure_smooth ht
  have sq := contDiff_slice hw.pressure_smooth ht
  let V : Space n → Space n := (v · t)
  let W : Space n → Space n := (w · t)
  let d : Space n → Space n := fun x => V x - W x
  let r : Space n → ℝ := fun x => p x t - q x t
  have sd : ContDiff ℝ ∞ d := sv.sub sw
  have sr : ContDiff ℝ ∞ r := sp.sub sq
  have dV : ∀ x, DifferentiableAt ℝ V x := fun x => sv.differentiable (by simp) x
  have dW : ∀ x, DifferentiableAt ℝ W x := fun x => sw.differentiable (by simp) x
  have pV := hv.isOnePeriodic_velocity t ht
  have pW := hw.isOnePeriodic_velocity t ht
  have pd : IsOnePeriodic d := fun x i => congrArg₂ (· - ·) (pV x i) (pW x i)
  have pr : IsOnePeriodic r := fun x i =>
    congrArg₂ (· - ·) (hv.isOnePeriodic_pressure t ht x i) (hw.isOnePeriodic_pressure t ht x i)
  have fd : ∀ x, fderiv ℝ d x = fderiv ℝ V x - fderiv ℝ W x := fun x => fderiv_fun_sub (dV x) (dW x)
  have divd : ∀ x, divergence d x = 0 := by
    intro x
    have h1 := hv.div_free x t ht
    have h2 := hw.div_free x t ht
    change divergence V x = 0 at h1
    change divergence W x = 0 at h2
    rw [divergence_eq_sum] at h1 h2 ⊢
    simp [fd, Finset.sum_sub_distrib, h1, h2]
  have lapd : ∀ x, Δ d x = Δ V x - Δ W x := fun x =>
    ContDiffAt.laplacian_sub (sv.contDiffAt.of_le (by simp)) (sw.contDiffAt.of_le (by simp))
  have gradr : ∀ x, gradient r x = gradient (p · t) x - gradient (q · t) x := by
    intro x
    simp only [gradient, r]
    rw [fderiv_fun_sub (sp.differentiable (by simp) x) (sq.differentiable (by simp) x), map_sub]
  -- The equation for the difference, tested against the difference.
  have hpt : ∀ x, inner ℝ (derivWithin (fun s => v x s - w x s) (Ici 0) t) (d x) =
      nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient r x) (d x) - inner ℝ (fderiv ℝ d x (V x)) (d x)
        - inner ℝ (fderiv ℝ W x (d x)) (d x) := by
    intro x
    have hu := uniqueDiffOn_Ici (0 : ℝ) t ht
    have e1 : derivWithin (fun s => v x s - w x s) (Ici 0) t =
        derivWithin (v x ·) (Ici 0) t - derivWithin (w x ·) (Ici 0) t :=
      ((hasDerivWithinAt_time hv.velocity_smooth x ht).differentiableWithinAt.hasDerivWithinAt.sub
        (hasDerivWithinAt_time hw.velocity_smooth x ht).differentiableWithinAt.hasDerivWithinAt).derivWithin hu
    have e2 := eq_sub_of_add_eq (hv.navier_stokes x t ht)
    have e3 := eq_sub_of_add_eq (hw.navier_stokes x t ht)
    have e4 : derivWithin (fun s => v x s - w x s) (Ici 0) t =
        nu • Δ d x - gradient r x - fderiv ℝ d x (V x) - fderiv ℝ W x (d x) := by
      rw [e1, e2, e3, lapd, gradr, fd]
      have hs : ∀ (A B : Space n →L[ℝ] Space n) y, (A - B) y = A y - B y := fun _ _ _ => rfl
      simp only [d, V, W, map_sub, hs, smul_sub]
      abel
    rw [e4]
    simp only [inner_sub_left, real_inner_smul_left]
  have cd := sd.continuous
  have cL : Continuous fun x => inner ℝ (Δ d x) (d x) := by
    have : Continuous (Δ d) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis d (EuclideanSpace.basisFun (Fin n) ℝ)]
      exact continuous_finsetSum _ fun i _ =>
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space n) (Space n) _).continuous.comp
          (sd.continuous_iteratedFDeriv (by simp))
    exact this.inner cd
  have cP : Continuous fun x => inner ℝ (gradient r x) (d x) :=
    ((InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
      (sr.continuous_fderiv (by simp))).inner cd
  have cT : Continuous fun x => inner ℝ (fderiv ℝ d x (V x)) (d x) :=
    ((sd.continuous_fderiv (by simp)).clm_apply sv.continuous).inner cd
  have cW : Continuous fun x => inner ℝ (fderiv ℝ W x (d x)) (d x) :=
    ((sw.continuous_fderiv (by simp)).clm_apply cd).inner cd
  have iL := integral_box_viscous (sd.of_le (by simp)) pd
  have iP := integral_box_pressure (sr.of_le (by simp)) (sd.of_le (by simp)) pr pd divd
  have iT := integral_box_transport (sv.of_le (by simp)) (sd.of_le (by simp)) pV pd
    (fun x => hv.div_free x t ht)
  have iW : -(∫ x in box n, inner ℝ (fderiv ℝ W x (d x)) (d x)) ≤ M * ∫ x in box n, ‖d x‖ ^ 2 := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (integrableOn_box cW.neg) (integrableOn_box (by fun_prop)) fun x => ?_
    calc -inner ℝ (fderiv ℝ W x (d x)) (d x) ≤ ‖fderiv ℝ W x (d x)‖ * ‖d x‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (M * ‖d x‖) * ‖d x‖ := by
          gcongr
          exact (fderiv ℝ W x).le_of_opNorm_le (hM x) _
      _ = M * ‖d x‖ ^ 2 := by ring
  change (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - w x s) (Ici 0) t) (d x)) ≤
    2 * M * ∫ x in box n, ‖d x‖ ^ 2
  simp_rw [hpt]
  have iN := integrableOn_box (cL.const_mul nu)
  have i1 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient r x) (d x)) (box n) :=
    iN.sub (integrableOn_box cP)
  have i2 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient r x) (d x)
      - inner ℝ (fderiv ℝ d x (V x)) (d x)) (box n) := i1.sub (integrableOn_box cT)
  rw [integral_const_mul, integral_sub i2 (integrableOn_box cW), integral_sub i1 (integrableOn_box cT),
    integral_sub iN (integrableOn_box cP), integral_const_mul, iP, iT]
  nlinarith [mul_nonneg hnu (neg_nonneg.2 iL)]

end ClayNavierStokes
