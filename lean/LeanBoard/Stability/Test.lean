import LeanBoard.Stability.ContinuousDep
import LeanBoard.BKM.Calculus

/-!
# Test for `LeanBoard.Stability.ContinuousDep`

An exact pair of periodic 2D unforced Euler (`ν = 0`) solutions differing by a constant drift `a`:
- `w(x, t) = (0, sin(2π x₀))`, `q = 0`
- `v(a, x, t) = (a, sin(2π (x₀ - a t)))`, `p = 0`

Shows:
1. `continuous_dep_periodic` applies cleanly for every `a : ℝ` and `T > 0` with `G = 2π`
   (`drift_shear_stability`).
2. When `a ≠ 0`, the initial difference `E(0) = a²` is strictly positive, AND at time
   `t = 1 / (2 |a|)` the velocity difference grows to `E(t) = a² + 2 > a²` (`drift_shear_grows`),
   proving both non-vacuity and genuine growth of initially small differences.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.Stability
open scoped ContDiff Laplacian

namespace LeanBoard.Stability.Test

noncomputable def refVel (x : Space 2) (_ : ℝ) : Space 2 :=
  !₂[0, Real.sin (2 * Real.pi * x 0)]

noncomputable def driftVel (a : ℝ) (x : Space 2) (t : ℝ) : Space 2 :=
  !₂[a, Real.sin (2 * Real.pi * (x 0 - a * t))]

noncomputable def zeroPres (_ : Space 2) (_ : ℝ) : ℝ := 0

private lemma driftVel_eq (a : ℝ) (x : Space 2) (t : ℝ) :
    driftVel a x t =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin (2 * Real.pi * (x 0 - a * t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [driftVel]

private lemma refVel_eq_drift0 : refVel = driftVel 0 := by
  funext x t; ext i; fin_cases i <;> simp [refVel, driftVel]

private lemma driftVel_smooth (a : ℝ) :
    ContDiff ℝ ∞ (fun z : Space 2 × ℝ => driftVel a z.1 z.2) := by
  have e : (fun z : Space 2 × ℝ => driftVel a z.1 z.2) = fun z =>
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin (2 * Real.pi * (z.1 0 - a * z.2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun z => driftVel_eq a z.1 z.2
  rw [e]
  have harg : ContDiff ℝ ∞ (fun z : Space 2 × ℝ => 2 * Real.pi * (z.1 0 - a * z.2)) :=
    contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).sub
        (contDiff_const.mul contDiff_snd))
  exact contDiff_const.add ((Real.contDiff_sin.comp harg).smul contDiff_const)

private lemma driftVel_fderiv (a t : ℝ) (x : Space 2) :
    HasFDerivAt (driftVel a · t)
      ((2 * Real.pi * Real.cos (2 * Real.pi * (x 0 - a * t))) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) x := by
  have e : (driftVel a · t) = fun y =>
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin (2 * Real.pi * (y 0 - a * t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun y => driftVel_eq a y t
  rw [e]
  have harg : HasFDerivAt (fun y : Space 2 => 2 * Real.pi * (y 0 - a * t))
      ((2 * Real.pi) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Space 2 →L[ℝ] ℝ)) x := by
    have := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Space 2 →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const
      (a * t)).const_mul (2 * Real.pi)
    exact this
  have hsin : HasFDerivAt (fun y : Space 2 => Real.sin (2 * Real.pi * (y 0 - a * t)))
      ((2 * Real.pi * Real.cos (2 * Real.pi * (x 0 - a * t))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Space 2 →L[ℝ] ℝ)) x := by
    refine harg.sin.congr_fderiv ?_; ext y; simp; ring
  have hadd := (hasFDerivAt_const (a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2) x).add
    (hsin.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Space 2))
  refine hadd.congr_fderiv ?_
  ext y i; simp [ContinuousLinearMap.smulRight_apply]

private lemma driftVel_dt (a : ℝ) (x : Space 2) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (driftVel a x ·) (Ici 0) t =
      (-(2 * Real.pi * a * Real.cos (2 * Real.pi * (x 0 - a * t)))) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have harg : HasDerivAt (fun s : ℝ => 2 * Real.pi * (x 0 - a * s)) (-(2 * Real.pi * a)) t := by
    have := (((hasDerivAt_id t).const_mul a).const_sub (x 0)).const_mul (2 * Real.pi)
    refine this.congr_deriv ?_; ring
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * (x 0 - a * s)))
      (-(2 * Real.pi * a * Real.cos (2 * Real.pi * (x 0 - a * t)))) t := by
    refine harg.sin.congr_deriv ?_; ring
  have hd : HasDerivAt (driftVel a x ·)
      ((-(2 * Real.pi * a * Real.cos (2 * Real.pi * (x 0 - a * t)))) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
    have e : (driftVel a x ·) = fun s =>
        a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin (2 * Real.pi * (x 0 - a * s)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun s => driftVel_eq a x s
    rw [e]
    exact (hsin.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Space 2)).const_add
      (a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- For every drift `a : ℝ`, `driftVel a` is an exact global periodic 2D Euler (`ν = 0`) flow. -/
theorem driftVel_solution (a : ℝ) :
    NavierStokesExistenceAndSmoothnessPeriodic 0 (fun x => driftVel a x 0) 0
      (driftVel a) zeroPres where
  navier_stokes x t ht := by
    rw [driftVel_dt a x ht, (driftVel_fderiv a t x).fderiv]
    have hgrad : gradient (zeroPres · t) x = 0 := by simp [gradient, zeroPres]
    rw [hgrad, zero_smul, sub_zero]
    ext i; fin_cases i <;> simp [ContinuousLinearMap.smulRight_apply, driftVel] <;> ring
  div_free x t _ := by
    rw [LeanBoard.BKM.divergence_eq]
    simp only [LeanBoard.BKM.D, (driftVel_fderiv a t x).fderiv, Fin.sum_univ_two]
    simp
  initial_condition _ := rfl
  velocity_smooth := (driftVel_smooth a).contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ x i := by
    ext j
    fin_cases j
    · simp [driftVel]
    · fin_cases i
      · simp [driftVel,
          show 2 * Real.pi * (x 0 + 1 - a * t) = 2 * Real.pi * (x 0 - a * t) + 2 * Real.pi by ring]
      · simp [driftVel]
  isOnePeriodic_pressure _ _ _ _ := rfl

private lemma refVel_fderiv_le (t : ℝ) (x : Space 2) :
    ‖fderiv ℝ (refVel · t) x‖ ≤ 2 * Real.pi := by
  rw [refVel_eq_drift0, (driftVel_fderiv 0 t x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
  have hnorm : ‖((2 * Real.pi * Real.cos (2 * Real.pi * (x 0 - 0 * t))) •
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) d‖ =
      |2 * Real.pi * Real.cos (2 * Real.pi * x 0) * d 0| := by
    have h1 : (((2 * Real.pi * Real.cos (2 * Real.pi * (x 0 - 0 * t))) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) d) =
        (2 * Real.pi * Real.cos (2 * Real.pi * x 0) * d 0) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [ContinuousLinearMap.smulRight_apply]
    rw [h1, norm_smul, Real.norm_eq_abs]
    simp
  rw [hnorm, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
  have hcos : |Real.cos (2 * Real.pi * x 0)| ≤ 1 := Real.abs_cos_le_one _
  have hd0 : |d 0| ≤ ‖d‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d (0 : Fin 2)
  calc 2 * Real.pi * |Real.cos (2 * Real.pi * x 0)| * |d 0|
      ≤ 2 * Real.pi * 1 * ‖d‖ := by gcongr
    _ = 2 * Real.pi * ‖d‖ := by ring

/-- Applying `continuous_dep_periodic` to the drifting shear pair with `ν = 0` and `G = 2π`. -/
theorem drift_shear_stability (a : ℝ) {T : ℝ} (hT : 0 < T) :
    ∀ t ∈ Icc 0 T,
      ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, ‖driftVel a x t - refVel x t‖ ^ 2 ≤
        Real.exp (4 * Real.pi * t) *
          ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1},
            ‖driftVel a x 0 - refVel x 0‖ ^ 2 := by
  have hv := driftVel_solution a
  have hw := driftVel_solution 0
  have h := continuous_dep_periodic (n := 2) (nu := 0) (G := 2 * Real.pi) le_rfl hT hv hw
    (fun t _ x => by simpa [refVel_eq_drift0] using refVel_fderiv_le t x)
  intro t ht
  have ht' := h t ht
  rw [show 2 * (2 * Real.pi) * t = 4 * Real.pi * t by ring] at ht'
  simpa [refVel_eq_drift0] using ht'

private lemma integral_box2_const (c : ℝ) :
    ∫ _ in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, c = c := by
  have hvol : volume ({x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}) = 1 := by
    have : {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} =
        WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 2 => Ico (0 : ℝ) 1) := by
      ext x; simp
    rw [this, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
      Real.volume_pi_Ico]
    simp
  rw [setIntegral_const, Measure.real, hvol]
  simp

private lemma integral_box2_sin_sq :
    ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, Real.sin (2 * Real.pi * x 0) ^ 2 = 1 / 2 := by
  have htrig : ∀ y : ℝ, Real.sin (2 * Real.pi * y) ^ 2 = (1 - Real.cos (4 * Real.pi * y)) / 2 := by
    intro y
    have h1 := Real.cos_two_mul (2 * Real.pi * y)
    have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * y)
    have h3 : 2 * (2 * Real.pi * y) = 4 * Real.pi * y := by ring
    rw [h3] at h1
    linarith
  have hcos_zero :
      ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, Real.cos (4 * Real.pi * x 0) = 0 := by
    have hg : ContDiff ℝ 1 (fun x : Space 2 => (4 * Real.pi)⁻¹ * Real.sin (4 * Real.pi * x 0)) := by
      have harg : ContDiff ℝ 1 (fun x : Space 2 => 4 * Real.pi * x 0) :=
        contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      exact contDiff_const.mul (Real.contDiff_sin.comp harg)
    have hp : IsOnePeriodic (fun x : Space 2 => (4 * Real.pi)⁻¹ * Real.sin (4 * Real.pi * x 0)) := by
      intro x i
      fin_cases i
      · change (4 * Real.pi)⁻¹ * Real.sin (4 * Real.pi * (x 0 + 1)) =
            (4 * Real.pi)⁻¹ * Real.sin (4 * Real.pi * x 0)
        rw [show 4 * Real.pi * (x 0 + 1) = (4 * Real.pi * x 0 + 2 * Real.pi) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_add_two_pi]
      · simp
    have hzero := integral_box_fderiv hg hp (0 : Fin 2)
    have heq : ∀ x : Space 2,
        fderiv ℝ (fun y : Space 2 => (4 * Real.pi)⁻¹ * Real.sin (4 * Real.pi * y 0)) x
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = Real.cos (4 * Real.pi * x 0) := by
      intro x
      have harg : HasFDerivAt (fun y : Space 2 => 4 * Real.pi * y 0)
          ((4 * Real.pi) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Space 2 →L[ℝ] ℝ)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Space 2 →L[ℝ] ℝ).hasFDerivAt.const_mul (4 * Real.pi)
      have hf := (harg.sin.const_mul (4 * Real.pi)⁻¹).fderiv
      rw [hf]
      have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      simp
      field_simp
    simp_rw [heq] at hzero
    exact hzero
  have hcont : Continuous (fun x : Space 2 => Real.cos (4 * Real.pi * x 0)) :=
    Real.continuous_cos.comp (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  calc ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, Real.sin (2 * Real.pi * x 0) ^ 2
      = ∫ x in box 2, (1 - Real.cos (4 * Real.pi * x 0)) / 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => htrig (x 0))
    _ = ((∫ _ in box 2, (1 : ℝ)) - ∫ x in box 2, Real.cos (4 * Real.pi * x 0)) / 2 := by
        rw [integral_div, integral_sub (integrableOn_box continuous_const) (integrableOn_box hcont)]
    _ = 1 / 2 := by
        change ((∫ _ in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, (1 : ℝ)) -
          ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, Real.cos (4 * Real.pi * x 0)) / 2 = 1 / 2
        rw [integral_box2_const, hcos_zero]; norm_num

/-- **Non-vacuity & growth:** for any non-zero drift `a`, the initial squared `L²` distance is
`a² > 0`, and at time `t = 1 / (2 |a|)` it has grown to `a² + 2 > a²` (bounded by `a² e^{4πt}`). -/
theorem drift_shear_grows {a : ℝ} (ha : a ≠ 0) :
    let t := 1 / (2 * |a|)
    (∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, ‖driftVel a x 0 - refVel x 0‖ ^ 2) = a ^ 2 ∧
    (∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, ‖driftVel a x t - refVel x t‖ ^ 2) = a ^ 2 + 2 ∧
    0 < a ^ 2 ∧ a ^ 2 < a ^ 2 + 2 := by
  intro t
  have h0_pt : ∀ x : Space 2, ‖driftVel a x 0 - refVel x 0‖ ^ 2 = a ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [driftVel, refVel]
  have hsin_flip : ∀ x : Space 2, Real.sin (2 * Real.pi * (x 0 - a * t)) = -Real.sin (2 * Real.pi * x 0) := by
    intro x
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hat : a * t = -(1 / 2 : ℝ) := by
        dsimp only [t]; rw [abs_of_neg hneg]; field_simp
      rw [hat, show 2 * Real.pi * (x 0 - -(1 / 2 : ℝ)) = 2 * Real.pi * x 0 + Real.pi by ring,
        Real.sin_add_pi]
    · have hat : a * t = 1 / 2 := by
        dsimp only [t]; rw [abs_of_pos hpos]; field_simp
      rw [hat, show 2 * Real.pi * (x 0 - (1 / 2 : ℝ)) = 2 * Real.pi * x 0 - Real.pi by ring,
        Real.sin_sub_pi]
  have ht_pt : ∀ x : Space 2,
      ‖driftVel a x t - refVel x t‖ ^ 2 = a ^ 2 + 4 * Real.sin (2 * Real.pi * x 0) ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, driftVel, refVel, hsin_flip x]
    norm_num
    ring
  have hcont_s : Continuous (fun x : Space 2 => 4 * Real.sin (2 * Real.pi * x 0) ^ 2) :=
    continuous_const.mul ((Real.continuous_sin.comp
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).pow 2)
  refine ⟨?_, ?_, sq_pos_of_ne_zero ha, by linarith⟩
  · simp_rw [h0_pt]; exact integral_box2_const (a ^ 2)
  · simp_rw [ht_pt]
    change ∫ x in box 2, (a ^ 2 + 4 * Real.sin (2 * Real.pi * x 0) ^ 2) = a ^ 2 + 2
    rw [integral_add (integrableOn_box continuous_const) (integrableOn_box hcont_s),
      integral_const_mul]
    change (∫ _ in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, a ^ 2) +
      4 * ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, Real.sin (2 * Real.pi * x 0) ^ 2 = a ^ 2 + 2
    rw [integral_box2_const, integral_box2_sin_sq]
    norm_num

end LeanBoard.Stability.Test
