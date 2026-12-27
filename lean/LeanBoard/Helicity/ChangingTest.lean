import LeanBoard.Euler2D.SpaceShort
import LeanBoard.Helicity.Conserved

/-!
# A second test of the helicity: a flow without friction that changes, with helicity not 0

The start is `(sin 2πz, cos 2πz, sin 2πx)`, a corkscrew and a shear flow. Its helicity is `2π`. No formula for the flow
is known here, but it exists for a short time. It cannot stay as it is: then the pressure would grow at a constant rate
along the line `x = z = 1/4`, and a periodic pressure cannot do that. So helicity is conserved here while the flow
changes.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.Helicity.ChangingTest

/-- A corkscrew and a shear flow together. -/
noncomputable def mixed (x : Space 3) : Space 3 :=
  !₂[Real.sin (2 * Real.pi * x 2), Real.cos (2 * Real.pi * x 2), Real.sin (2 * Real.pi * x 0)]

private lemma mixed_smooth : ContDiff ℝ ∞ mixed := contDiff_euclidean.2 fun i => by
  fin_cases i <;> simp [mixed] <;> fun_prop

private lemma coord (j : Fin 3) (x : Space 3) :
    HasFDerivAt (fun x : Space 3 => x j) (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).hasFDerivAt

private lemma D_zero (i : Fin 3) (x : Space 3) : D i (fun y => mixed y 0) x =
    Real.cos (2 * Real.pi * x 2) * (2 * Real.pi) * (if 2 = i then 1 else 0) := by
  change fderiv ℝ (fun y : Space 3 => Real.sin (2 * Real.pi * y 2)) x (EuclideanSpace.single i 1) = _
  rw [((coord 2 x).const_mul (2 * Real.pi)).sin.fderiv]
  simp [Pi.single_apply]

private lemma D_one (i : Fin 3) (x : Space 3) : D i (fun y => mixed y 1) x =
    -(Real.sin (2 * Real.pi * x 2) * (2 * Real.pi) * (if 2 = i then 1 else 0)) := by
  change fderiv ℝ (fun y : Space 3 => Real.cos (2 * Real.pi * y 2)) x (EuclideanSpace.single i 1) = _
  rw [((coord 2 x).const_mul (2 * Real.pi)).cos.fderiv]
  simp [Pi.single_apply]
  split_ifs <;> simp

private lemma D_two (i : Fin 3) (x : Space 3) : D i (fun y => mixed y 2) x =
    Real.cos (2 * Real.pi * x 0) * (2 * Real.pi) * (if 0 = i then 1 else 0) := by
  change fderiv ℝ (fun y : Space 3 => Real.sin (2 * Real.pi * y 0)) x (EuclideanSpace.single i 1) = _
  rw [((coord 0 x).const_mul (2 * Real.pi)).sin.fderiv]
  simp [Pi.single_apply]

/-- It is an allowed start. -/
theorem mixed_ok : InitialVelocityConditionPeriodic mixed where
  div_free x := by
    rw [divergence_eq, Fin.sum_univ_three, ← D_apply mixed_smooth, ← D_apply mixed_smooth, ← D_apply mixed_smooth,
      D_zero, D_one, D_two]
    simp
  smooth := mixed_smooth
  isOnePeriodic x i := by fin_cases i <;> simp [mixed, mul_add]

/-- Its helicity is `2π`. -/
theorem helicity_mixed :
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (mixed x) (curl mixed x) = 2 * Real.pi := by
  change ∫ x in box 3, _ = _
  let g : Space 3 → ℝ := fun x => Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 2)
  have hg : ContDiff ℝ 1 g := by fun_prop
  have hp : IsOnePeriodic g := fun x i => by fin_cases i <;> simp [g, mul_add]
  have hd : ∀ x, fderiv ℝ g x (EuclideanSpace.single 0 1) =
      Real.cos (2 * Real.pi * x 0) * (2 * Real.pi) * Real.cos (2 * Real.pi * x 2) := fun x => by
    have h := (((coord 0 x).const_mul (2 * Real.pi)).sin.mul ((coord 2 x).const_mul (2 * Real.pi)).cos).fderiv
    refine (congrArg (fun A => A (EuclideanSpace.single 0 1)) h).trans ?_
    simp
    ring
  have h0 := integral_box_fderiv hg hp 0
  have h : ∀ x, inner ℝ (mixed x) (curl mixed x) = 2 * Real.pi - fderiv ℝ g x (EuclideanSpace.single 0 1) := fun x => by
    obtain ⟨h0, h1, h2⟩ := curl_apply mixed_smooth x
    simp only [D_zero, D_one, D_two] at h0 h1 h2
    rw [PiLp.inner_apply, Fin.sum_univ_three, h0, h1, h2, hd]
    simp [mixed]
    linear_combination (2 * Real.pi) * Real.sin_sq_add_cos_sq (2 * Real.pi * x 2)
  have hv : volume.real (box 3) = 1 := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv
      (univ.pi fun _ : Fin 3 => Ico (0 : ℝ) 1)
    have e : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (univ.pi fun _ : Fin 3 => Ico (0 : ℝ) 1) = box 3 := by
      ext x
      simp [Set.mem_pi, box]
    rw [Measure.real, ← e, h, Real.volume_pi_Ico]
    simp
  simp only [h]
  rw [integral_sub (integrableOn_box continuous_const)
    (integrableOn_box ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)), h0, setIntegral_const, hv]
  simp

/-- **The flow must change**: no solution without friction stays equal to this start. -/
theorem mixed_moves {T : ℝ} (hT : 0 < T) {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (h : PeriodicSolutionOn (Icc 0 T) 0 mixed v p) : ∃ t ∈ Icc 0 T, ∃ x, v x t ≠ mixed x := by
  by_contra! hc
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have sp : ContDiff ℝ ∞ (p · 0) := contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 T)
    (g := fun z : Space 3 × ℝ => p z.1 z.2) (f := fun y : Space 3 => (y, 0)) x
    (h.pressure_smooth (x, 0) ⟨mem_univ _, h0⟩)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, h0⟩
  -- the derivative of the pressure in the second direction
  have hD : ∀ x, fderiv ℝ (p · 0) x (EuclideanSpace.single 1 1) =
      2 * Real.pi * (Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 2)) := fun x => by
    have e := h.navier_stokes x 0 h0
    have e1 : derivWithin (v x ·) (Icc 0 T) 0 = 0 := by
      rw [derivWithin_congr (f := fun _ => mixed x) (fun s hs => hc s hs x) (hc 0 h0 x)]
      simp
    rw [e1, show (v · 0) = mixed from funext (hc 0 h0), hc 0 h0 x, zero_add, zero_smul, zero_sub] at e
    have e2 := congrArg (fun w : Space 3 => w 1) e
    have e3 : gradient (p · 0) x 1 = fderiv ℝ (p · 0) x (EuclideanSpace.single 1 1) := by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (y := fderiv ℝ (p · 0) x)
      rw [← this, EuclideanSpace.inner_single_right]
      simp [gradient]
    have e4 : fderiv ℝ mixed x (mixed x) 1 = -(2 * Real.pi * (Real.sin (2 * Real.pi * x 0) *
        Real.sin (2 * Real.pi * x 2))) := by
      rw [fderiv_eq_sum, Fin.sum_univ_three]
      change mixed x 0 * D 0 mixed x 1 + mixed x 1 * D 1 mixed x 1 + mixed x 2 * D 2 mixed x 1 = _
      rw [← D_apply mixed_smooth, ← D_apply mixed_smooth, ← D_apply mixed_smooth, D_one, D_one, D_one]
      simp [mixed]
      ring
    change fderiv ℝ mixed x (mixed x) 1 = -gradient (p · 0) x 1 at e2
    rw [e3, e4] at e2
    linarith
  -- along the line `x = z = 1/4` the pressure grows at the rate `2π`
  let a : Space 3 := !₂[1 / 4, 0, 1 / 4]
  let l : ℝ → Space 3 := fun s => a + s • EuclideanSpace.single 1 1
  have hl : ∀ s, HasDerivAt l (EuclideanSpace.single 1 1) s := fun s => by
    have h := ((hasDerivAt_id s).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add a
    rwa [one_smul] at h
  have hs : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hg : ∀ s, HasDerivAt (fun s => p (l s) 0) (2 * Real.pi) s := fun s => by
    have h1 := HasFDerivAt.comp_hasDerivAt (l := (p · 0)) s (sp.differentiable (by simp) (l s)).hasFDerivAt (hl s)
    have l0 : l s 0 = 1 / 4 := by simp [l, a]
    have l2 : l s 2 = 1 / 4 := by simp [l, a]
    rw [hD, l0, l2, hs, mul_one, mul_one] at h1
    exact h1
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => hg s)
    intervalIntegrable_const
  have hper : p (l 1) 0 = p (l 0) 0 := by
    simp only [l, one_smul, zero_smul, add_zero]
    exact h.isOnePeriodic_pressure 0 h0 a 1
  rw [hper, sub_self, intervalIntegral.integral_const] at hi
  simp [Real.pi_ne_zero] at hi

/-- **Helicity is conserved, and not 0, while the flow changes.** -/
theorem changing_flow : ∃ T > 0, ∃ v p, PeriodicSolutionOn (Icc 0 T) 0 mixed v p ∧
    (∃ t ∈ Icc 0 T, ∃ x, v x t ≠ v x 0) ∧ ∀ t ∈ Icc 0 T,
      ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x t) (curl (v · t) x) = 2 * Real.pi := by
  obtain ⟨T, hT, v, p, h⟩ := Euler2D.space_euler_short_time mixed_ok
  obtain ⟨t, ht, x, hx⟩ := mixed_moves hT h
  refine ⟨T, hT, v, p, h, ⟨t, ht, x, by rwa [h.initial_condition]⟩, fun s hs => ?_⟩
  rw [helicity_conserved hT h s hs, show (v · 0) = mixed from funext h.initial_condition]
  simp only [h.initial_condition]
  exact helicity_mixed

end LeanBoard.Helicity.ChangingTest
