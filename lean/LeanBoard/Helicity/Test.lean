import LeanBoard.Helicity.Conserved

/-!
# Tests of the helicity: a twisted flow and its mirror image

The flow `(sin 2πz, σ cos 2πz, 0)` turns like a corkscrew, to one side for `σ = 1` and to the other for `σ = -1`. It is
a Beltrami flow: `curl v = 2πσ v`. Its helicity is `2πσ`.

* It is not 0, so the theorem speaks about more than zeros.
* It changes its sign in the mirror. A wrong sign in `curl` or in the integral would be noticed.
* With friction the flow fades as `e^(-4π²νt)`, and its helicity is not conserved. So viscosity 0 is needed.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.Helicity.Test

/-- The twisted flow. -/
noncomputable def twist (σ : ℝ) (x : Space 3) : Space 3 :=
  !₂[Real.sin (2 * Real.pi * x 2), σ * Real.cos (2 * Real.pi * x 2), 0]

/-- The twisted flow, slowed by friction. -/
noncomputable def fading (nu σ : ℝ) (x : Space 3) (t : ℝ) : Space 3 :=
  Real.exp (-(4 * Real.pi ^ 2 * nu) * t) • twist σ x

private lemma twist_smooth (σ : ℝ) : ContDiff ℝ ∞ (twist σ) := contDiff_euclidean.2 fun i => by
  fin_cases i <;> simp [twist] <;> fun_prop

private lemma coord (x : Space 3) : HasFDerivAt (fun x : Space 3 => x 2) (EuclideanSpace.proj 2 : Space 3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj 2 : Space 3 →L[ℝ] ℝ).hasFDerivAt

private lemma D_zero (σ : ℝ) (i : Fin 3) (x : Space 3) : D i (fun y => twist σ y 0) x =
    Real.cos (2 * Real.pi * x 2) * (2 * Real.pi) * (if 2 = i then 1 else 0) := by
  change fderiv ℝ (fun y : Space 3 => Real.sin (2 * Real.pi * y 2)) x (EuclideanSpace.single i 1) = _
  rw [((coord x).const_mul (2 * Real.pi)).sin.fderiv]
  simp [Pi.single_apply]

private lemma D_one (σ : ℝ) (i : Fin 3) (x : Space 3) : D i (fun y => twist σ y 1) x =
    -(σ * Real.sin (2 * Real.pi * x 2) * (2 * Real.pi) * (if 2 = i then 1 else 0)) := by
  change fderiv ℝ (fun y : Space 3 => σ * Real.cos (2 * Real.pi * y 2)) x (EuclideanSpace.single i 1) = _
  rw [(((coord x).const_mul (2 * Real.pi)).cos.const_mul σ).fderiv]
  simp [Pi.single_apply]
  split_ifs <;> ring

private lemma D_two (σ : ℝ) (i : Fin 3) (x : Space 3) : D i (fun y => twist σ y 2) x = 0 := by
  change fderiv ℝ (fun _ : Space 3 => (0 : ℝ)) x (EuclideanSpace.single i 1) = _
  simp

private lemma curl_smul {u : Space 3 → Space 3} (hu : ContDiff ℝ ∞ u) (c : ℝ) (x : Space 3) :
    curl (fun y => c • u y) x = c • curl u x := by
  have e : ∀ i, fderiv ℝ (fun y => c • u y) x (EuclideanSpace.single i 1) =
      c • fderiv ℝ u x (EuclideanSpace.single i 1) := fun i => congrFun (D_smul hu c i) x
  ext a
  simp only [curl, e]
  fin_cases a <;> simp <;> ring

variable {σ : ℝ}

/-- It is a Beltrami flow: its spin points along the flow for `σ = 1`, and against it for `σ = -1`. -/
theorem curl_twist (hσ : σ ^ 2 = 1) (x : Space 3) : curl (twist σ) x = (2 * Real.pi * σ) • twist σ x := by
  obtain ⟨h0, h1, h2⟩ := curl_apply (twist_smooth σ) x
  simp only [D_zero, D_one, D_two] at h0 h1 h2
  ext a
  fin_cases a
  · refine h0.trans ?_
    simp [twist]
    ring
  · refine h1.trans ?_
    simp [twist]
    linear_combination (-(2 * Real.pi * Real.cos (2 * Real.pi * x 2))) * hσ
  · refine h2.trans ?_
    simp [twist]

private lemma div_twist (x : Space 3) : divergence (twist σ) x = 0 := by
  rw [divergence_eq, Fin.sum_univ_three, ← D_apply (twist_smooth σ), ← D_apply (twist_smooth σ),
    ← D_apply (twist_smooth σ), D_zero, D_one, D_two]
  simp

private lemma laplacian_twist (hσ : σ ^ 2 = 1) (x : Space 3) : Δ (twist σ) x = -(4 * Real.pi ^ 2) • twist σ x := by
  have h := curl_curl (twist_smooth σ) div_twist x
  rw [funext (curl_twist hσ), curl_smul (twist_smooth σ), curl_twist hσ, smul_smul] at h
  rw [← neg_neg (Δ (twist σ) x), ← h, ← neg_smul]
  congr 1
  linear_combination (-(4 * Real.pi ^ 2)) * hσ

private lemma adv_twist (x : Space 3) : adv (twist σ) (twist σ) x = 0 := by
  rw [adv, fderiv_eq_sum, Fin.sum_univ_three]
  ext a
  change twist σ x 0 * D 0 (twist σ) x a + twist σ x 1 * D 1 (twist σ) x a + twist σ x 2 * D 2 (twist σ) x a = 0
  rw [← D_apply (twist_smooth σ), ← D_apply (twist_smooth σ), ← D_apply (twist_smooth σ)]
  have h2 : twist σ x 2 = 0 := rfl
  fin_cases a <;> simp [D_zero, D_one, D_two, h2]

/-- The twisted flow is an exact solution, for every viscosity and on every set of times with unique derivatives. -/
theorem fading_solution (nu : ℝ) (hσ : σ ^ 2 = 1) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) :
    PeriodicSolutionOn J nu (twist σ) (fading nu σ) fun _ _ => 0 where
  navier_stokes x t ht := by
    have s := twist_smooth σ
    set c := Real.exp (-(4 * Real.pi ^ 2 * nu) * t) with hc
    have h1 : HasDerivAt (fun s => fading nu σ x s) ((c * -(4 * Real.pi ^ 2 * nu)) • twist σ x) t := by
      have h := (((hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2 * nu))).exp).smul_const (twist σ x)
      simpa [fading, hc] using h
    have h2 : fderiv ℝ (fun y => fading nu σ y t) x (fading nu σ x t) = 0 := by
      have h := ((s.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv
      refine (congrArg (fun A => A (fading nu σ x t)) h).trans ?_
      change c • fderiv ℝ (twist σ) x (c • twist σ x) = 0
      rw [map_smul, show fderiv ℝ (twist σ) x (twist σ x) = 0 from adv_twist x, smul_zero, smul_zero]
    have h3 : Δ (fun y => fading nu σ y t) x = c • Δ (twist σ) x := by
      refine (congrFun (laplacian_eq (s.const_smul c)) x).trans ?_
      rw [laplacian_eq s, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D_smul s, D_smul (D_contDiff s i)]
    have h4 : gradient (fun _ : Space 3 => (0 : ℝ)) x = 0 := by simp [gradient]
    rw [h1.hasDerivWithinAt.derivWithin (hJ t ht), h2, h3, h4, laplacian_twist hσ, add_zero, sub_zero, smul_smul,
      smul_smul]
    congr 1
    ring
  div_free x t _ := by
    have h0 := div_twist (σ := σ) x
    rw [divergence_eq] at h0 ⊢
    have e : ∀ i, D i (fun y => fading nu σ y t) x = Real.exp (-(4 * Real.pi ^ 2 * nu) * t) • D i (twist σ) x :=
      fun i => congrFun (D_smul (twist_smooth σ) _ i) x
    simp only [e, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, mul_zero]
  initial_condition x := by simp [fading]
  velocity_smooth := by
    have : ContDiff ℝ ∞ fun z : Space 3 × ℝ => Real.exp (-(4 * Real.pi ^ 2 * nu) * z.2) • twist σ z.1 := by
      have h := twist_smooth σ
      fun_prop
    exact this.contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ x i := by
    refine congrArg (Real.exp (-(4 * Real.pi ^ 2 * nu) * t) • ·) ?_
    fin_cases i <;> simp [twist, mul_add]
  isOnePeriodic_pressure _ _ _ _ := rfl

private lemma volume_cell : volume {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1} = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv
    (univ.pi fun _ : Fin 3 => Ico (0 : ℝ) 1)
  have e : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (univ.pi fun _ : Fin 3 => Ico (0 : ℝ) 1) =
      {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1} := by
    ext x
    simp [Set.mem_pi]
  rw [← e, h, Real.volume_pi_Ico]
  simp

/-- **The helicity of the twisted flow**, computed: `2πσ e^(-8π²νt)`. -/
theorem helicity_fading (nu t : ℝ) (hσ : σ ^ 2 = 1) :
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (fading nu σ x t) (curl (fading nu σ · t) x) =
      2 * Real.pi * σ * Real.exp (-(8 * Real.pi ^ 2 * nu) * t) := by
  have h : ∀ x, inner ℝ (fading nu σ x t) (curl (fading nu σ · t) x) =
      2 * Real.pi * σ * Real.exp (-(8 * Real.pi ^ 2 * nu) * t) := fun x => by
    have h1 : curl (fading nu σ · t) x = _ := curl_smul (twist_smooth σ) (Real.exp (-(4 * Real.pi ^ 2 * nu) * t)) x
    have h2 : ‖twist σ x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change Real.sin (2 * Real.pi * x 2) ^ 2 + (σ * Real.cos (2 * Real.pi * x 2)) ^ 2 + 0 ^ 2 = 1
      linear_combination Real.cos (2 * Real.pi * x 2) ^ 2 * hσ + Real.sin_sq_add_cos_sq (2 * Real.pi * x 2)
    have h3 : Real.exp (-(8 * Real.pi ^ 2 * nu) * t) =
        Real.exp (-(4 * Real.pi ^ 2 * nu) * t) * Real.exp (-(4 * Real.pi ^ 2 * nu) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1, curl_twist hσ, fading, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h2, h3]
    ring
  simp only [h]
  rw [setIntegral_const, Measure.real, volume_cell]
  simp

/-- The corkscrew has the helicity `2π`, its mirror image `-2π`. -/
theorem helicity_twist : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (twist 1 x) (curl (twist 1) x)) =
      2 * Real.pi ∧
    (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (twist (-1) x) (curl (twist (-1)) x)) =
      -(2 * Real.pi) := by
  have e : ∀ σ, (fading 0 σ · 0) = twist σ := fun σ => funext fun x => by simp [fading]
  have h1 := helicity_fading (σ := 1) 0 0 (by norm_num)
  have h2 := helicity_fading (σ := -1) 0 0 (by norm_num)
  have e' : ∀ σ x, fading 0 σ x 0 = twist σ x := fun σ => congrFun (e σ)
  simp only [e'] at h1 h2
  exact ⟨h1.trans (by simp), h2.trans (by simp)⟩

/-- The theorem applies to the twisted flow without friction, whose helicity is `2π` and not 0. -/
example {T : ℝ} (hT : 0 < T) : ∀ t ∈ Icc 0 T,
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (fading 0 1 x t) (curl (fading 0 1 · t) x) =
      2 * Real.pi := fun t ht =>
  (helicity_conserved hT (fading_solution 0 (by norm_num) (uniqueDiffOn_Icc hT)) t ht).trans
    ((helicity_fading 0 0 (by norm_num)).trans (by simp))

/-- **Friction breaks the law.** For every viscosity `ν > 0` there is a solution whose helicity is not conserved. -/
theorem not_conserved_with_friction {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) : ∃ u₀ v p,
    PeriodicSolutionOn (Icc 0 T) nu u₀ v p ∧
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x T) (curl (v · T) x) ≠
      ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x 0) (curl (v · 0) x) := by
  refine ⟨twist 1, fading nu 1, fun _ _ => 0, fading_solution nu (by norm_num) (uniqueDiffOn_Icc hT), ?_⟩
  rw [helicity_fading nu T (by norm_num), helicity_fading nu 0 (by norm_num)]
  have h1 : Real.exp (-(8 * Real.pi ^ 2 * nu) * T) < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < 8 * Real.pi ^ 2 * nu * T := by positivity
    linarith)
  have h2 := Real.pi_pos
  rw [mul_zero, Real.exp_zero]
  intro h
  nlinarith

end LeanBoard.Helicity.Test
