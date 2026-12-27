import LeanBoard.Mirror.Symmetry
import LeanBoard.Proofs.Enstrophy.Curl

/-!
# Tests for `mirror_symmetry_preserved` (Row P)

Three exact 2D flows (for every `ν ≥ 0` and `T > 0`):

1. **Taylor–Green vortex cells** (`taylorGreen`, pressure `+(1/4) e^(-16π²νt) (cos 4πx + cos 4πy)`):
   mirror-symmetric in both directions `k = 0` and `k = 1`, so nothing flows through `x = 0, 1/2`
   and `y = 0, 1/2` (`v_k = 0` there; particle paths are not formalized here), with non-zero interior flow.
2. **One-direction symmetry** (`oneWay`, `(0, e^(-4π²νt) cos 2πx)`, pressure `0`):
   symmetric across `x = 0` (`k = 0`), NOT symmetric across `y = 0` (`k = 1`); nothing flows through
   `x = 0, 1/2`, while it has positive normal flow across `y = 0`.
3. **Asymmetric flow across `x₀ = 0`** (`crossVel`, `(e^(-4π²νt) cos 2πy, 0)`, pressure `0`):
   NOT symmetric across `x = 0` (`k = 0`), and has positive normal flow across `x₀ = 0`.
-/

open Set InnerProductSpace ClayNavierStokes LeanBoard.Mirror
open scoped ContDiff Laplacian

namespace LeanBoard.Mirror.Test

private lemma coord_hfd (j : Fin 2) (x : Space 2) :
    HasFDerivAt (fun y : Space 2 => y j) (EuclideanSpace.proj j : Space 2 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj j : Space 2 →L[ℝ] ℝ).hasFDerivAt

private lemma contDiff_vec2 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f0 f1 : α → ℝ} (hf0 : ContDiff ℝ ∞ f0) (hf1 : ContDiff ℝ ∞ f1) :
    ContDiff ℝ ∞ fun x => (!₂[f0 x, f1 x] : Space 2) :=
  (contDiff_euclidean (𝕜 := ℝ) (ι := Fin 2) (n := ∞)).2 fun i => by
    fin_cases i
    · simpa using hf0
    · simpa using hf1

private lemma fderiv_euclidean2_apply {f0 f1 : Space 2 → ℝ} (hf0 : Differentiable ℝ f0)
    (hf1 : Differentiable ℝ f1) (x w : Space 2) :
    fderiv ℝ (fun y : Space 2 => (!₂[f0 y, f1 y] : Space 2)) x w = !₂[fderiv ℝ f0 x w, fderiv ℝ f1 x w] := by
  have h : HasFDerivAt (fun y : Space 2 =>
      f0 y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      f1 y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) _ x :=
    ((hf0 x).hasFDerivAt.smul_const _).add ((hf1 x).hasFDerivAt.smul_const _)
  have heq : (fun y : Space 2 => (!₂[f0 y, f1 y] : Space 2)) = fun y =>
      f0 y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      f1 y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext y; ext i; fin_cases i <;> simp
  rw [heq, h.fderiv]
  ext i; fin_cases i <;> simp

/-! ### Test 1: 2D Taylor–Green vortex cells -/

/-- Taylor–Green velocity in 2D: `e^(-8π²νt) (sin 2πx cos 2πy, -cos 2πx sin 2πy)`. -/
noncomputable def taylorGreen (nu : ℝ) (x : Space 2) (t : ℝ) : Space 2 :=
  Real.exp (-(8 * Real.pi ^ 2 * nu * t)) •
    !₂[Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1),
       -(Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1))]

/-- Taylor–Green pressure in 2D: `+(1/4) e^(-16π²νt) (cos 4πx + cos 4πy)`. -/
noncomputable def taylorGreenP (nu : ℝ) (x : Space 2) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-(16 * Real.pi ^ 2 * nu * t)) *
    (Real.cos (4 * Real.pi * x 0) + Real.cos (4 * Real.pi * x 1))

private lemma tg_exp_sq (nu t : ℝ) :
    Real.exp (-(8 * Real.pi ^ 2 * nu * t)) * Real.exp (-(8 * Real.pi ^ 2 * nu * t)) =
      Real.exp (-(16 * Real.pi ^ 2 * nu * t)) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma tg_smooth (nu : ℝ) :
    ContDiff ℝ ∞ fun z : Space 2 × ℝ => taylorGreen nu z.1 z.2 := by
  unfold taylorGreen
  refine (by fun_prop : ContDiff ℝ ∞ fun z : Space 2 × ℝ => Real.exp (-(8 * Real.pi ^ 2 * nu * z.2))).smul ?_
  exact contDiff_vec2 (by fun_prop) (by fun_prop)

private lemma tg_slice_smooth (nu t : ℝ) : ContDiff ℝ ∞ (taylorGreen nu · t) := by
  unfold taylorGreen
  refine (contDiff_const (c := Real.exp (-(8 * Real.pi ^ 2 * nu * t)))).smul
    (contDiff_vec2 (α := Space 2) ?_ ?_)
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sin.mul
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).cos
  · exact ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).cos.mul
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sin).neg

private lemma tg_fderiv_apply (nu t : ℝ) (x w : Space 2) :
    fderiv ℝ (taylorGreen nu · t) x w =
      let E := Real.exp (-(8 * Real.pi ^ 2 * nu * t))
      let s0 := Real.sin (2 * Real.pi * x 0)
      let c0 := Real.cos (2 * Real.pi * x 0)
      let s1 := Real.sin (2 * Real.pi * x 1)
      let c1 := Real.cos (2 * Real.pi * x 1)
      !₂[E * (2 * Real.pi * c0 * c1 * w 0 - 2 * Real.pi * s0 * s1 * w 1),
         E * (2 * Real.pi * s0 * s1 * w 0 - 2 * Real.pi * c0 * c1 * w 1)] := by
  let E := Real.exp (-(8 * Real.pi ^ 2 * nu * t))
  let f0 : Space 2 → ℝ := fun y => E * (Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1))
  let f1 : Space 2 → ℝ := fun y => E * -(Real.cos (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 1))
  have heq : (taylorGreen nu · t) = fun y => !₂[f0 y, f1 y] := by
    funext y; ext i; fin_cases i <;> simp [taylorGreen, f0, f1, E]
  have hd0 : ∀ y, HasFDerivAt f0 _ y := fun y =>
    (((coord_hfd 0 y).const_mul (2 * Real.pi)).sin.fun_mul
      ((coord_hfd 1 y).const_mul (2 * Real.pi)).cos).const_mul E
  have hd1 : ∀ y, HasFDerivAt f1 _ y := fun y =>
    (((coord_hfd 0 y).const_mul (2 * Real.pi)).cos.fun_mul
      ((coord_hfd 1 y).const_mul (2 * Real.pi)).sin).fun_neg.const_mul E
  rw [heq, fderiv_euclidean2_apply (fun y => (hd0 y).differentiableAt) (fun y => (hd1 y).differentiableAt) x w,
    (hd0 x).fderiv, (hd1 x).fderiv]
  ext i; fin_cases i <;> simp [E] <;> ring

private lemma tg_div_free (nu t : ℝ) (x : Space 2) : divergence (taylorGreen nu · t) x = 0 := by
  rw [divergence_eq_sum, Fin.sum_univ_two, tg_fderiv_apply, tg_fderiv_apply]
  simp

private lemma tg_laplacian (nu t : ℝ) (x : Space 2) :
    Δ (taylorGreen nu · t) x = -(8 * Real.pi ^ 2) • taylorGreen nu x t := by
  have hs := tg_slice_smooth nu t
  rw [laplacian_eq_partialD (hs.of_le (by simp))]
  let E := Real.exp (-(8 * Real.pi ^ 2 * nu * t))
  have hD0 : partialD 0 (taylorGreen nu · t) = fun y =>
      !₂[E * (2 * Real.pi * Real.cos (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1)),
         E * (2 * Real.pi * Real.sin (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 1))] := by
    funext y; rw [partialD, tg_fderiv_apply]; ext i; fin_cases i <;> simp [E]
  have hD1 : partialD 1 (taylorGreen nu · t) = fun y =>
      !₂[E * -(2 * Real.pi * Real.sin (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 1)),
         E * -(2 * Real.pi * Real.cos (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1))] := by
    funext y; rw [partialD, tg_fderiv_apply]; ext i; fin_cases i <;> simp [E]
  rw [hD0, hD1]
  have g00 : ∀ y, HasFDerivAt (fun z : Space 2 =>
      E * (2 * Real.pi * Real.cos (2 * Real.pi * z 0) * Real.cos (2 * Real.pi * z 1))) _ y := fun y =>
    ((((coord_hfd 0 y).const_mul (2 * Real.pi)).cos.const_mul (2 * Real.pi)).fun_mul
      ((coord_hfd 1 y).const_mul (2 * Real.pi)).cos).const_mul E
  have g01 : ∀ y, HasFDerivAt (fun z : Space 2 =>
      E * (2 * Real.pi * Real.sin (2 * Real.pi * z 0) * Real.sin (2 * Real.pi * z 1))) _ y := fun y =>
    ((((coord_hfd 0 y).const_mul (2 * Real.pi)).sin.const_mul (2 * Real.pi)).fun_mul
      ((coord_hfd 1 y).const_mul (2 * Real.pi)).sin).const_mul E
  have g10 : ∀ y, HasFDerivAt (fun z : Space 2 =>
      E * -(2 * Real.pi * Real.sin (2 * Real.pi * z 0) * Real.sin (2 * Real.pi * z 1))) _ y := fun y =>
    ((((coord_hfd 0 y).const_mul (2 * Real.pi)).sin.const_mul (2 * Real.pi)).fun_mul
      ((coord_hfd 1 y).const_mul (2 * Real.pi)).sin).fun_neg.const_mul E
  have g11 : ∀ y, HasFDerivAt (fun z : Space 2 =>
      E * -(2 * Real.pi * Real.cos (2 * Real.pi * z 0) * Real.cos (2 * Real.pi * z 1))) _ y := fun y =>
    ((((coord_hfd 0 y).const_mul (2 * Real.pi)).cos.const_mul (2 * Real.pi)).fun_mul
      ((coord_hfd 1 y).const_mul (2 * Real.pi)).cos).fun_neg.const_mul E
  dsimp only [partialD]
  rw [fderiv_euclidean2_apply (fun y => (g00 y).differentiableAt) (fun y => (g01 y).differentiableAt) x,
    fderiv_euclidean2_apply (fun y => (g10 y).differentiableAt) (fun y => (g11 y).differentiableAt) x,
    (g00 x).fderiv, (g01 x).fderiv, (g10 x).fderiv, (g11 x).fderiv]
  ext i; fin_cases i <;> simp [taylorGreen, E] <;> ring

private lemma tg_grad_p (nu t : ℝ) (x : Space 2) :
    gradient (taylorGreenP nu · t) x =
      !₂[-(Real.pi * Real.exp (-(16 * Real.pi ^ 2 * nu * t)) * Real.sin (4 * Real.pi * x 0)),
         -(Real.pi * Real.exp (-(16 * Real.pi ^ 2 * nu * t)) * Real.sin (4 * Real.pi * x 1))] := by
  have h : HasFDerivAt (taylorGreenP nu · t) _ x :=
    (((coord_hfd 0 x).const_mul (4 * Real.pi)).cos.fun_add
      ((coord_hfd 1 x).const_mul (4 * Real.pi)).cos).const_mul
      ((1 / 4 : ℝ) * Real.exp (-(16 * Real.pi ^ 2 * nu * t)))
  refine ext_inner_right ℝ fun y => ?_
  rw [gradient, h.fderiv, InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change (1 / 4 * Real.exp (-(16 * Real.pi ^ 2 * nu * t))) *
      (-Real.sin (4 * Real.pi * x 0) * (4 * Real.pi * y 0) +
        -Real.sin (4 * Real.pi * x 1) * (4 * Real.pi * y 1)) =
    y 0 * -(Real.pi * Real.exp (-(16 * Real.pi ^ 2 * nu * t)) * Real.sin (4 * Real.pi * x 0)) +
    y 1 * -(Real.pi * Real.exp (-(16 * Real.pi ^ 2 * nu * t)) * Real.sin (4 * Real.pi * x 1))
  ring

private lemma tg_time (nu t : ℝ) (x : Space 2) :
    HasDerivAt (taylorGreen nu x ·) (-(8 * Real.pi ^ 2 * nu) • taylorGreen nu x t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(8 * Real.pi ^ 2 * nu * s)) (-(8 * Real.pi ^ 2 * nu)) t := by
    simpa [neg_mul] using (hasDerivAt_id t).const_mul (-(8 * Real.pi ^ 2 * nu))
  have h2 := h1.exp.smul_const (!₂[Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1),
    -(Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1))] : Space 2)
  exact h2.congr_deriv (by simp [taylorGreen, smul_smul]; congr 1; ring)

/-- The 2D Taylor–Green vortex solves Navier–Stokes with pressure `+(1/4) e^(-16π²νt)(cos 4πx + cos 4πy)`. -/
theorem taylorGreen_solution (nu : ℝ) {T : ℝ} (hT : 0 < T) :
    PeriodicSolutionOn (Icc 0 T) nu (taylorGreen nu · 0) (taylorGreen nu) (taylorGreenP nu) where
  navier_stokes x t ht := by
    rw [(tg_time nu t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht),
      tg_fderiv_apply, tg_laplacian, tg_grad_p]
    ext i
    have hE := tg_exp_sq nu t
    have h2s0 : Real.sin (4 * Real.pi * x 0) = 2 * Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 0) := by
      have := Real.sin_two_mul (2 * Real.pi * x 0)
      rw [show 2 * (2 * Real.pi * x 0) = 4 * Real.pi * x 0 by ring] at this
      exact this
    have h2s1 : Real.sin (4 * Real.pi * x 1) = 2 * Real.sin (2 * Real.pi * x 1) * Real.cos (2 * Real.pi * x 1) := by
      have := Real.sin_two_mul (2 * Real.pi * x 1)
      rw [show 2 * (2 * Real.pi * x 1) = 4 * Real.pi * x 1 by ring] at this
      exact this
    have hsc0 := Real.sin_sq_add_cos_sq (2 * Real.pi * x 0)
    have hsc1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x 1)
    set E := Real.exp (-(8 * Real.pi ^ 2 * nu * t))
    set s0 := Real.sin (2 * Real.pi * x 0)
    set c0 := Real.cos (2 * Real.pi * x 0)
    set s1 := Real.sin (2 * Real.pi * x 1)
    set c1 := Real.cos (2 * Real.pi * x 1)
    fin_cases i
    · change -(8 * Real.pi ^ 2 * nu) * (E * (s0 * c1)) +
          E * (2 * Real.pi * c0 * c1 * (E * (s0 * c1)) - 2 * Real.pi * s0 * s1 * (E * -(c0 * s1))) =
        nu * (-(8 * Real.pi ^ 2) * (E * (s0 * c1))) -
          -(Real.pi * Real.exp (-(16 * Real.pi ^ 2 * nu * t)) * Real.sin (4 * Real.pi * x 0))
      rw [← hE, h2s0]
      have hmid : E * (2 * Real.pi * c0 * c1 * (E * (s0 * c1)) - 2 * Real.pi * s0 * s1 * (E * -(c0 * s1))) =
          Real.pi * (E * E) * (2 * s0 * c0) * (c1 ^ 2 + s1 ^ 2) := by ring
      rw [hmid, show c1 ^ 2 + s1 ^ 2 = 1 by linarith [hsc1]]
      ring
    · change -(8 * Real.pi ^ 2 * nu) * (E * -(c0 * s1)) +
          E * (2 * Real.pi * s0 * s1 * (E * (s0 * c1)) - 2 * Real.pi * c0 * c1 * (E * -(c0 * s1))) =
        nu * (-(8 * Real.pi ^ 2) * (E * -(c0 * s1))) -
          -(Real.pi * Real.exp (-(16 * Real.pi ^ 2 * nu * t)) * Real.sin (4 * Real.pi * x 1))
      rw [← hE, h2s1]
      have hmid : E * (2 * Real.pi * s0 * s1 * (E * (s0 * c1)) - 2 * Real.pi * c0 * c1 * (E * -(c0 * s1))) =
          Real.pi * (E * E) * (2 * s1 * c1) * (s0 ^ 2 + c0 ^ 2) := by ring
      rw [hmid, hsc0]
      ring
  div_free x t _ := tg_div_free nu t x
  initial_condition _ := rfl
  velocity_smooth := (tg_smooth nu).contDiffOn
  pressure_smooth := (by unfold taylorGreenP; fun_prop : ContDiff ℝ ∞ fun z : Space 2 × ℝ => taylorGreenP nu z.1 z.2).contDiffOn
  isOnePeriodic_velocity t _ x i := by
    fin_cases i
    · ext j; fin_cases j <;> simp [taylorGreen, mul_add]
    · ext j; fin_cases j <;> simp [taylorGreen, mul_add]
  isOnePeriodic_pressure t _ x i := by
    have h4 : ∀ r : ℝ, 4 * Real.pi * (r + 1) = 4 * Real.pi * r + 2 * Real.pi + 2 * Real.pi := fun r => by ring
    fin_cases i <;> simp [taylorGreenP, h4]

/-- **Test 1:** Taylor–Green is mirror-symmetric in both directions, so nothing flows through
`x = 0, 1/2` and `y = 0, 1/2` (`v_k = 0` there; particle paths are not formalized here), with
non-zero flow inside the cells. -/
theorem taylorGreen_cells {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, ∀ x, x 0 = 0 ∨ x 0 = 1 / 2 → taylorGreen nu x t 0 = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x, x 1 = 0 ∨ x 1 = 1 / 2 → taylorGreen nu x t 1 = 0) ∧
    0 < taylorGreen nu !₂[1 / 4, 0] 0 0 := by
  have hsym0 : ∀ x : Space 2, taylorGreen nu (mirror 0 x) 0 = mirror 0 (taylorGreen nu x 0) := by
    intro x; ext i; fin_cases i <;> simp [taylorGreen, mul_neg]
  have hsym1 : ∀ x : Space 2, taylorGreen nu (mirror 1 x) 0 = mirror 1 (taylorGreen nu x 0) := by
    intro x; ext i; fin_cases i <;> simp [taylorGreen, mul_neg]
  refine ⟨(mirror_symmetry_preserved 0 hnu hT (taylorGreen_solution nu hT) hsym0).2,
    (mirror_symmetry_preserved 1 hnu hT (taylorGreen_solution nu hT) hsym1).2, ?_⟩
  have hsin : Real.sin (2 * Real.pi * 4⁻¹) = 1 := by
    rw [show 2 * Real.pi * (4⁻¹ : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp [taylorGreen, hsin]

/-! ### Test 2: Symmetric in ONLY one direction (`k = 0`, not `k = 1`) -/

/-- Vertical cosine shear `(0, e^(-4π²νt) cos 2πx₀)`: mirror-symmetric across `x₀ = 0`, NOT across `x₁ = 0`. -/
noncomputable def oneWay (nu : ℝ) (x : Space 2) (t : ℝ) : Space 2 :=
  !₂[0, Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 0)]

private lemma oneWay_smooth (nu : ℝ) : ContDiff ℝ ∞ fun z : Space 2 × ℝ => oneWay nu z.1 z.2 :=
  contDiff_vec2 contDiff_const (by fun_prop)

private lemma oneWay_fderiv_apply (nu t : ℝ) (x w : Space 2) :
    fderiv ℝ (oneWay nu · t) x w =
      !₂[0, -(Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * (2 * Real.pi) * Real.sin (2 * Real.pi * x 0) * w 0)] := by
  have hf1 : ∀ y, HasFDerivAt (fun z : Space 2 => Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * z 0)) _ y :=
    fun y => ((coord_hfd 0 y).const_mul (2 * Real.pi)).cos.const_mul _
  rw [show (oneWay nu · t) = fun y => !₂[(0 : ℝ), Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * y 0)] from rfl,
    fderiv_euclidean2_apply (differentiable_const 0) (fun y => (hf1 y).differentiableAt) x w,
    (hf1 x).fderiv]
  ext i; fin_cases i <;> simp <;> ring

theorem oneWay_solution (nu : ℝ) {T : ℝ} (hT : 0 < T) :
    PeriodicSolutionOn (Icc 0 T) nu (oneWay nu · 0) (oneWay nu) fun _ _ => 0 where
  navier_stokes x t ht := by
    have htime : HasDerivAt (oneWay nu x ·)
        !₂[0, -(4 * Real.pi ^ 2 * nu) * (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 0))] t := by
      have h1 : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2 * nu * s)) (-(4 * Real.pi ^ 2 * nu)) t := by
        simpa [neg_mul] using (hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2 * nu))
      have h2 := (h1.exp.mul_const (Real.cos (2 * Real.pi * x 0))).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      exact (h2.congr_of_eventuallyEq (.of_forall fun s => by ext i; fin_cases i <;> simp [oneWay])).congr_deriv
        (by ext i; fin_cases i <;> simp <;> ring)
    have hlap : Δ (oneWay nu · t) x =
        !₂[0, -(4 * Real.pi ^ 2) * (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 0))] := by
      have hs : ContDiff ℝ ∞ (oneWay nu · t) :=
        contDiff_vec2 contDiff_const
          (contDiff_const.mul (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).cos)
      rw [laplacian_eq_partialD (hs.of_le (by simp))]
      have hD0 : partialD 0 (oneWay nu · t) =
          fun y => -(Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * (2 * Real.pi) * Real.sin (2 * Real.pi * y 0)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext fun y => by
        rw [partialD, oneWay_fderiv_apply]; ext i; fin_cases i <;> simp
      have hD1 : partialD 1 (oneWay nu · t) = fun _ => 0 := funext fun y => by
        rw [partialD, oneWay_fderiv_apply]; ext i; fin_cases i <;> simp
      rw [hD0, hD1]
      dsimp only [partialD]
      have hd0 := ((((coord_hfd 0 x).const_mul (2 * Real.pi)).sin.const_mul
        (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * (2 * Real.pi))).fun_neg).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      rw [hd0.fderiv, (hasFDerivAt_const (0 : Space 2) x).fderiv]
      ext i; fin_cases i <;> simp <;> ring
    rw [htime.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht), oneWay_fderiv_apply, hlap]
    ext i; fin_cases i <;> simp [oneWay, gradient] <;> ring
  div_free x t _ := by rw [divergence_eq_sum, Fin.sum_univ_two, oneWay_fderiv_apply, oneWay_fderiv_apply]; simp
  initial_condition _ := rfl
  velocity_smooth := (oneWay_smooth nu).contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ x i := by fin_cases i <;> (ext j; fin_cases j <;> simp [oneWay, mul_add])
  isOnePeriodic_pressure _ _ _ _ := rfl

/-- **Test 2:** `oneWay` is mirror-symmetric in `k = 0` (nothing flows through `x₀ = 0, 1/2`),
NOT in `k = 1`, and has positive normal flow across `x₁ = 0`. -/
theorem oneWay_only_one_direction {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, ∀ x, x 0 = 0 ∨ x 0 = 1 / 2 → oneWay nu x t 0 = 0) ∧
    (¬ ∀ x, oneWay nu (mirror 1 x) 0 = mirror 1 (oneWay nu x 0)) ∧
    ∀ t ∈ Icc 0 T, 0 < oneWay nu 0 t 1 := by
  have hsym0 : ∀ x : Space 2, oneWay nu (mirror 0 x) 0 = mirror 0 (oneWay nu x 0) := by
    intro x; ext i; fin_cases i <;> simp [oneWay, mul_neg]
  refine ⟨(mirror_symmetry_preserved 0 hnu hT (oneWay_solution nu hT) hsym0).2, fun h => ?_, fun t _ => ?_⟩
  · have h0 := congrArg (fun w : Space 2 => w 1) (h 0)
    simp [oneWay] at h0
    norm_num at h0
  · simp [oneWay, Real.exp_pos]

/-! ### Test 3: Not symmetric in `k = 0`, and does cross `x₀ = 0` -/

/-- Horizontal cosine shear `(e^(-4π²νt) cos 2πx₁, 0)`: NOT mirror-symmetric across `x₀ = 0`, and crosses it. -/
noncomputable def crossVel (nu : ℝ) (x : Space 2) (t : ℝ) : Space 2 :=
  !₂[Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 1), 0]

private lemma crossVel_smooth (nu : ℝ) : ContDiff ℝ ∞ fun z : Space 2 × ℝ => crossVel nu z.1 z.2 :=
  contDiff_vec2 (by fun_prop) contDiff_const

private lemma crossVel_fderiv_apply (nu t : ℝ) (x w : Space 2) :
    fderiv ℝ (crossVel nu · t) x w =
      !₂[-(Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * (2 * Real.pi) * Real.sin (2 * Real.pi * x 1) * w 1), 0] := by
  have hf0 : ∀ y, HasFDerivAt (fun z : Space 2 => Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * z 1)) _ y :=
    fun y => ((coord_hfd 1 y).const_mul (2 * Real.pi)).cos.const_mul _
  rw [show (crossVel nu · t) = fun y => !₂[Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * y 1), (0 : ℝ)] from rfl,
    fderiv_euclidean2_apply (fun y => (hf0 y).differentiableAt) (differentiable_const 0) x w,
    (hf0 x).fderiv]
  ext i; fin_cases i <;> simp <;> ring

theorem crossVel_solution (nu : ℝ) {T : ℝ} (hT : 0 < T) :
    PeriodicSolutionOn (Icc 0 T) nu (crossVel nu · 0) (crossVel nu) fun _ _ => 0 where
  navier_stokes x t ht := by
    have htime : HasDerivAt (crossVel nu x ·)
        !₂[-(4 * Real.pi ^ 2 * nu) * (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 1)), 0] t := by
      have h1 : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2 * nu * s)) (-(4 * Real.pi ^ 2 * nu)) t := by
        simpa [neg_mul] using (hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2 * nu))
      have h2 := (h1.exp.mul_const (Real.cos (2 * Real.pi * x 1))).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      exact (h2.congr_of_eventuallyEq (.of_forall fun s => by ext i; fin_cases i <;> simp [crossVel])).congr_deriv
        (by ext i; fin_cases i <;> simp <;> ring)
    have hlap : Δ (crossVel nu · t) x =
        !₂[-(4 * Real.pi ^ 2) * (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 1)), 0] := by
      have hs : ContDiff ℝ ∞ (crossVel nu · t) :=
        contDiff_vec2
          (contDiff_const.mul (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).cos)
          contDiff_const
      rw [laplacian_eq_partialD (hs.of_le (by simp))]
      have hD0 : partialD 0 (crossVel nu · t) = fun _ => 0 := funext fun y => by
        rw [partialD, crossVel_fderiv_apply]; ext i; fin_cases i <;> simp
      have hD1 : partialD 1 (crossVel nu · t) =
          fun y => -(Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * (2 * Real.pi) * Real.sin (2 * Real.pi * y 1)) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := funext fun y => by
        rw [partialD, crossVel_fderiv_apply]; ext i; fin_cases i <;> simp
      rw [hD0, hD1]
      dsimp only [partialD]
      have hd1 := ((((coord_hfd 1 x).const_mul (2 * Real.pi)).sin.const_mul
        (Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * (2 * Real.pi))).fun_neg).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      rw [(hasFDerivAt_const (0 : Space 2) x).fderiv, hd1.fderiv]
      ext i; fin_cases i <;> simp <;> ring
    rw [htime.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht), crossVel_fderiv_apply, hlap]
    ext i; fin_cases i <;> simp [crossVel, gradient] <;> ring
  div_free x t _ := by rw [divergence_eq_sum, Fin.sum_univ_two, crossVel_fderiv_apply, crossVel_fderiv_apply]; simp
  initial_condition _ := rfl
  velocity_smooth := (crossVel_smooth nu).contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ x i := by fin_cases i <;> (ext j; fin_cases j <;> simp [crossVel, mul_add])
  isOnePeriodic_pressure _ _ _ _ := rfl

/-- **Test 3:** Without mirror symmetry in `k = 0`, the flow has positive normal flow across `x₀ = 0`. -/
theorem crossVel_breaks_symmetry (nu : ℝ) {T : ℝ} (hT : 0 < T) :
    PeriodicSolutionOn (Icc 0 T) nu (crossVel nu · 0) (crossVel nu) (fun _ _ => 0) ∧
    (¬ ∀ x, crossVel nu (mirror 0 x) 0 = mirror 0 (crossVel nu x 0)) ∧
    ∀ t ∈ Icc 0 T, 0 < crossVel nu 0 t 0 := by
  refine ⟨crossVel_solution nu hT, fun h => ?_, fun t _ => ?_⟩
  · have h0 := congrArg (fun w : Space 2 => w 0) (h 0)
    simp [crossVel] at h0
    norm_num at h0
  · simp [crossVel, Real.exp_pos]

end LeanBoard.Mirror.Test
