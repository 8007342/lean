import LeanBoard.Inviscid.Global2D
import LeanBoard.NS2D.GlobalTest

/-!
# A test of `V2` (`inviscid_limit_2d_global`): layers that slide

Take the shear start `u₀(x₀, x₁) = (sin(2π x₁), 0)` (`NS2D.GlobalTest.shear`): horizontal layers sliding past each
other. Without friction (`nu = 0`), the layers slide unchanged forever: `v₀(x, t) = u₀(x)`, `p₀ = 0`. With friction
`nu > 0`, viscosity slows them down: `v_ν(x, t) = exp(-4π² ν t) · u₀(x)`, `p_ν = 0`.

This test verifies:
1. Both `v_ν` and `v₀` are genuine global smooth periodic solutions (`NavierStokesExistenceAndSmoothnessPeriodic`).
2. For every `t > 0`, the squared `L²` distance `∫_{box 2} ‖v_ν(x, t) - v₀(x, t)‖²` is strictly positive for `nu > 0`
   and **strictly increases** with `nu` (showing the theorem is not vacuous and the two flows genuinely separate).
3. `inviscid_limit_2d_global` bounds that exact growing distance by `C · nu²` on `[0, T]`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace ClayNavierStokes LeanBoard.NS3D LeanBoard.NS2D.GlobalTest
open scoped ContDiff Laplacian

namespace LeanBoard.Inviscid.Global2DTest

/-- Decaying shear flow `(exp(-4π² ν t) · sin(2π x₁), 0)`. For `nu = 0` this is steady sliding layers. -/
noncomputable def shearFlow (nu : ℝ) (x : Space 2) (t : ℝ) : Space 2 :=
  Real.exp (-(4 * Real.pi ^ 2) * nu * t) • shear x

private lemma shearFlow_hasDerivAt_time (nu : ℝ) (x : Space 2) (t : ℝ) :
    HasDerivAt (shearFlow nu x) ((-(4 * Real.pi ^ 2) * nu * Real.exp (-(4 * Real.pi ^ 2) * nu * t)) • shear x) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2) * nu * s) (-(4 * Real.pi ^ 2) * nu) t := by
    have h := (hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2) * nu)
    rwa [mul_one] at h
  have h2 := (h1.exp).smul_const (shear x)
  rw [mul_comm (Real.exp _)] at h2
  exact h2

private lemma shear_laplacian (x : Space 2) : Δ shear x = -(4 * Real.pi ^ 2) • shear x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis shear (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  rw [Fin.sum_univ_two]
  have hf : ∀ y, fderiv ℝ shear y =
      ((Real.cos (2 * Real.pi * y 1) * (2 * Real.pi)) • (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single 0 1 : Space 2) := fun y => (shear_hasFDerivAt y).fderiv
  have h0 : iteratedFDeriv ℝ 2 shear x
      ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 0] = 0 := by
    rw [iteratedFDeriv_two_apply]
    have hdif : DifferentiableAt ℝ (fderiv ℝ shear) x :=
      ((shear_ok.smooth.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
    have hclm := hdif.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.basisFun (Fin 2) ℝ 0) x)
    have hconst : (fun y : Space 2 => fderiv ℝ shear y (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = fun _ => 0 := by
      funext y
      rw [hf y]
      simp [EuclideanSpace.basisFun_apply]
    have hzero : fderiv ℝ (fun y : Space 2 => fderiv ℝ shear y (EuclideanSpace.basisFun (Fin 2) ℝ 0)) x = 0 := by
      rw [hconst]; simp
    have heq := congrArg (fun L => L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) hclm.fderiv
    rw [hzero] at heq
    simpa using heq.symm
  have h1 : iteratedFDeriv ℝ 2 shear x ![EuclideanSpace.basisFun (Fin 2) ℝ 1, EuclideanSpace.basisFun (Fin 2) ℝ 1] =
      -(4 * Real.pi ^ 2) • shear x := by
    rw [iteratedFDeriv_two_apply]
    have hdif : DifferentiableAt ℝ (fderiv ℝ shear) x :=
      ((shear_ok.smooth.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
    have hclm := hdif.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.basisFun (Fin 2) ℝ 1) x)
    have heval : (fun y : Space 2 => fderiv ℝ shear y (EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
        fun y => (Real.cos (2 * Real.pi * y 1) * (2 * Real.pi)) • (EuclideanSpace.single 0 1 : Space 2) := by
      funext y
      rw [hf y]
      simp [EuclideanSpace.basisFun_apply]
    have hd : HasFDerivAt
        (fun y : Space 2 => (Real.cos (2 * Real.pi * y 1) * (2 * Real.pi)) • (EuclideanSpace.single 0 1 : Space 2))
        (((-Real.sin (2 * Real.pi * x 1) * (2 * Real.pi) * (2 * Real.pi)) •
          (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 0 1 : Space 2)) x := by
      have hp : HasFDerivAt (fun y : Space 2 => y 1) (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ).hasFDerivAt
      have hc := ((hp.const_mul (2 * Real.pi)).cos).mul_const (2 * Real.pi)
      have hs := hc.smul_const (EuclideanSpace.single 0 1 : Space 2)
      convert hs using 2
      ext v
      simp
      ring
    have heq := congrArg (fun L => L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) hclm.fderiv
    rw [heval, hd.fderiv] at heq
    simp [EuclideanSpace.basisFun_apply] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply, ← heq]
    rw [← neg_smul, shear, smul_smul]
    congr 1
    ring
  rw [h0, h1, zero_add]

/-- For every viscosity `nu` (in particular `nu = 0` and `nu > 0`), `shearFlow nu` with zero pressure is an exact
global smooth periodic solution starting from `shear`. -/
theorem shearFlow_sol (nu : ℝ) :
    NavierStokesExistenceAndSmoothnessPeriodic nu shear 0 (shearFlow nu) (fun _ _ => 0) where
  navier_stokes x t ht := by
    have ht_deriv : derivWithin (shearFlow nu x) (Ici 0) t =
        (-(4 * Real.pi ^ 2) * nu * Real.exp (-(4 * Real.pi ^ 2) * nu * t)) • shear x :=
      (shearFlow_hasDerivAt_time nu x t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hadv : fderiv ℝ (shearFlow nu · t) x (shearFlow nu x t) = 0 := by
      have hf : HasFDerivAt (shearFlow nu · t)
          (Real.exp (-(4 * Real.pi ^ 2) * nu * t) •
            (((Real.cos (2 * Real.pi * x 1) * (2 * Real.pi)) • (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).smulRight
              (EuclideanSpace.single 0 1 : Space 2))) x :=
        (shear_hasFDerivAt x).const_smul (Real.exp (-(4 * Real.pi ^ 2) * nu * t))
      rw [hf.fderiv]
      simp [shearFlow, shear]
    have hlap : Δ (shearFlow nu · t) x =
        Real.exp (-(4 * Real.pi ^ 2) * nu * t) • (-(4 * Real.pi ^ 2) • shear x) := by
      let c : ℝ := Real.exp (-(4 * Real.pi ^ 2) * nu * t)
      have h1 : Δ (shearFlow nu · t) x = c • Δ shear x := by
        rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (shearFlow nu · t) (EuclideanSpace.basisFun (Fin 2) ℝ),
          laplacian_eq_iteratedFDeriv_orthonormalBasis shear (EuclideanSpace.basisFun (Fin 2) ℝ)]
        dsimp only
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsm : (shearFlow nu · t) = c • shear := rfl
        rw [hsm, iteratedFDeriv_const_smul_apply (shear_ok.smooth.contDiffAt.of_le (by simp))]
        rfl
      rw [h1, shear_laplacian]
    have hgrad : gradient (fun _ : Space 2 => (0 : ℝ)) x = 0 := by
      simp [gradient]
    rw [ht_deriv, hadv, hlap, hgrad, add_zero, sub_zero, Pi.zero_apply, Pi.zero_apply, add_zero, smul_smul, smul_smul]
    congr 1
    ring
  div_free x t _ := by
    have hf : HasFDerivAt (shearFlow nu · t)
        (Real.exp (-(4 * Real.pi ^ 2) * nu * t) •
          (((Real.cos (2 * Real.pi * x 1) * (2 * Real.pi)) • (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.single 0 1 : Space 2))) x :=
      (shear_hasFDerivAt x).const_smul (Real.exp (-(4 * Real.pi ^ 2) * nu * t))
    rw [divergence, hf.fderiv]
    simp [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two,
      EuclideanSpace.inner_single_left]
  initial_condition x := by simp [shearFlow]
  velocity_smooth := by
    have h : (↿(shearFlow nu)) = fun z : Space 2 × ℝ => Real.exp (-(4 * Real.pi ^ 2) * nu * z.2) • shear z.1 := rfl
    rw [h]
    exact (ContDiff.smul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))
      (shear_ok.smooth.comp contDiff_fst)).contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ x i := by simp [shearFlow, shear_ok.isOnePeriodic x i]
  isOnePeriodic_pressure _ _ _ _ := rfl

/-- The squared `L²` energy of the shear start is strictly positive. -/
theorem shear_energy_pos : 0 < ∫ x in box 2, ‖shear x‖ ^ 2 := by
  by_contra! hle
  have h0 : (∫ x in box 2, ‖shear x‖ ^ 2) = 0 := le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
  have hzero := eq_zero_of_integral_box shear_ok.smooth.continuous shear_ok.isOnePeriodic h0
  exact shear_not_const ((hzero 0).trans (hzero _).symm)

/-- Exact formula for the squared `L²` distance between viscous and inviscid sliding layers:
`∫_{box 2} ‖v_ν(x, t) - v₀(x, t)‖² = (1 - exp(-4π² ν t))² · ∫_{box 2} ‖u₀(x)‖²`. -/
theorem shear_diff_l2_eq (nu t : ℝ) :
    (∫ x in box 2, ‖shearFlow nu x t - shearFlow 0 x t‖ ^ 2) =
      (1 - Real.exp (-(4 * Real.pi ^ 2) * nu * t)) ^ 2 * ∫ x in box 2, ‖shear x‖ ^ 2 := by
  have hpt : ∀ x : Space 2, ‖shearFlow nu x t - shearFlow 0 x t‖ ^ 2 =
      (1 - Real.exp (-(4 * Real.pi ^ 2) * nu * t)) ^ 2 * ‖shear x‖ ^ 2 := fun x => by
    have hsub : shearFlow nu x t - shearFlow 0 x t =
        (Real.exp (-(4 * Real.pi ^ 2) * nu * t) - 1) • shear x := by
      simp [shearFlow, sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]

/-- For every `t > 0` and `nu > 0`, the viscous and inviscid sliding layers genuinely differ in `L²`. -/
theorem shear_diff_l2_pos {nu t : ℝ} (hnu : 0 < nu) (ht : 0 < t) :
    0 < ∫ x in box 2, ‖shearFlow nu x t - shearFlow 0 x t‖ ^ 2 := by
  rw [shear_diff_l2_eq]
  have hexp : Real.exp (-(4 * Real.pi ^ 2) * nu * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < 4 * Real.pi ^ 2 * nu * t := by positivity
    linarith
  exact mul_pos (sq_pos_of_pos (by linarith)) shear_energy_pos

/-- For every `t > 0`, the squared `L²` distance strictly grows with `nu` on `[0, ∞)`. -/
theorem shear_diff_l2_strictMono {t : ℝ} (ht : 0 < t) {nu₁ nu₂ : ℝ} (h1 : 0 ≤ nu₁) (h12 : nu₁ < nu₂) :
    (∫ x in box 2, ‖shearFlow nu₁ x t - shearFlow 0 x t‖ ^ 2) <
      ∫ x in box 2, ‖shearFlow nu₂ x t - shearFlow 0 x t‖ ^ 2 := by
  rw [shear_diff_l2_eq, shear_diff_l2_eq]
  refine mul_lt_mul_of_pos_right ?_ shear_energy_pos
  have hpi : 0 < 4 * Real.pi ^ 2 * t := by positivity
  have he1 : Real.exp (-(4 * Real.pi ^ 2) * nu₁ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ 4 * Real.pi ^ 2 * nu₁ * t := by positivity
    linarith
  have he12 : Real.exp (-(4 * Real.pi ^ 2) * nu₂ * t) < Real.exp (-(4 * Real.pi ^ 2) * nu₁ * t) := by
    apply Real.exp_lt_exp.2
    have hlt : 4 * Real.pi ^ 2 * t * nu₁ < 4 * Real.pi ^ 2 * t * nu₂ := mul_lt_mul_of_pos_left h12 hpi
    linarith
  nlinarith

/-- End-to-end check on `inviscid_limit_2d_global`: for every `T > 0`, the theorem bounds the strictly positive,
strictly growing shear-flow distance by `C · nu²`. -/
theorem shear_inviscid_limit_test {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {nu : ℝ}, 0 < nu →
      0 < (∫ x in box 2, ‖shearFlow nu x T - shearFlow 0 x T‖ ^ 2) ∧
      (∫ x in box 2, ‖shearFlow nu x T - shearFlow 0 x T‖ ^ 2) ≤ C * nu ^ 2 := by
  obtain ⟨-, -, hrate⟩ := inviscid_limit_2d_global shear_ok
  obtain ⟨C, hC0, hC⟩ := hrate T hT
  exact ⟨C, hC0, fun {nu} hnu =>
    ⟨shear_diff_l2_pos hnu hT, hC hnu.le (shearFlow_sol nu) (shearFlow_sol 0) T ⟨hT.le, le_rfl⟩⟩⟩

end LeanBoard.Inviscid.Global2DTest
