import LeanBoard.BKM.Criterion
import LeanBoard.Euler2D.SpaceTest
import LeanBoard.NS3D.ContinuationTest

/-!
# Two tests of the criterion: an exact flow that spins, and a flow without friction that changes

The layers `e^(-4π²νt) (sin 2πy, 0, 0)` slide over each other. This is an exact solution for every viscosity `ν ≥ 0`,
without friction it is steady, and its spin `(0, 0, -2π e^(-4π²νt) cos 2πy)` is not zero. It meets all conditions of the
criterion.

The second flow starts from `(sin 2πy, sin 4πx, 0)` with viscosity 0. No formula for it is known here, but it exists for
a short time, it must change, and its spin is bounded. So the criterion is also tested on a flow that is not steady.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D LeanBoard.NS3D.ContinuationTest
open scoped ContDiff Laplacian

namespace LeanBoard.BKM.CriterionTest

/-- The factor `e^(-4π²νt)` by which friction slows the layers. -/
noncomputable def fade (nu t : ℝ) : ℝ := Real.exp (-(4 * Real.pi ^ 2 * nu) * t)

/-- The sliding layers. -/
noncomputable def layers (nu : ℝ) (x : Space 3) (t : ℝ) : Space 3 := fade nu t • shear x

private lemma shear_smooth : ContDiff ℝ ∞ shear := shear_ok.smooth

private lemma D_shear (i : Fin 3) : D i shear = fun x =>
    (Real.cos (2 * Real.pi * x 1) * (2 * Real.pi) * (if 1 = i then 1 else 0)) • EuclideanSpace.single 0 1 :=
  funext fun x => by
    rw [D, (shear_hasFDerivAt x).fderiv]
    simp [Pi.single_apply]

private lemma laplacian_shear (x : Space 3) : Δ shear x = -(4 * Real.pi ^ 2) • shear x := by
  have h1 : HasFDerivAt (fun x : Space 3 => x 1) (EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ).hasFDerivAt
  have h2 : ∀ c : ℝ, D 1 (fun x : Space 3 => (Real.cos (2 * Real.pi * x 1) * (2 * Real.pi) * c) •
      (EuclideanSpace.single 0 1 : Space 3)) x = (-(4 * Real.pi ^ 2) * c * Real.sin (2 * Real.pi * x 1)) •
        EuclideanSpace.single 0 1 := fun c => by
    rw [D, ((((h1.const_mul (2 * Real.pi)).cos.mul_const (2 * Real.pi)).mul_const c).smul_const
      (EuclideanSpace.single 0 1 : Space 3)).fderiv]
    simp
    ring_nf
  have h0 : ∀ i, D i (fun _ : Space 3 => (0 : Space 3)) x = 0 := fun i => by simp [D]
  rw [laplacian_eq shear_smooth]
  simp only [Fin.sum_univ_three]
  rw [D_shear 0, D_shear 1, D_shear 2]
  have e : ∀ i : Fin 3, 1 ≠ i → (fun x : Space 3 => (Real.cos (2 * Real.pi * x 1) * (2 * Real.pi) *
      (if 1 = i then 1 else 0)) • (EuclideanSpace.single 0 1 : Space 3)) = fun _ => 0 := fun i hi => by simp [hi]
  rw [e 0 (by decide), e 2 (by decide), h0, h0, if_pos rfl, h2, shear, smul_smul]
  simp

/-- The layers are an exact solution on every set of times with unique derivatives, for every viscosity. -/
theorem layers_solution (nu : ℝ) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) :
    PeriodicSolutionOn J nu shear (layers nu) fun _ _ => 0 where
  navier_stokes x t ht := by
    have h1 : HasDerivAt (fun s => layers nu x s) ((fade nu t * -(4 * Real.pi ^ 2 * nu)) • shear x) t := by
      have h := (((hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2 * nu))).exp).smul_const (shear x)
      simpa [layers, fade] using h
    have h2 : fderiv ℝ (fun y => layers nu y t) x (layers nu x t) = 0 := by
      have h := ((shear_hasFDerivAt x).const_smul (fade nu t)).fderiv
      refine (congrArg (fun A => A (layers nu x t)) h).trans ?_
      simp [layers, shear]
    have h3 : Δ (fun y => layers nu y t) x = fade nu t • Δ shear x := by
      have h := congrFun (laplacian_eq (shear_smooth.const_smul (fade nu t))) x
      refine h.trans ?_
      rw [laplacian_eq shear_smooth, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D_smul shear_smooth, D_smul (D_contDiff shear_smooth i)]
    have h4 : gradient (fun _ : Space 3 => (0 : ℝ)) x = 0 := by simp [gradient]
    rw [h1.hasDerivWithinAt.derivWithin (hJ t ht), h2, h3, h4, laplacian_shear, add_zero, sub_zero, smul_smul,
      smul_smul]
    congr 1
    ring
  div_free x t _ := by
    have h0 := shear_ok.div_free x
    rw [divergence_eq] at h0 ⊢
    have e : ∀ i, D i (fun y => layers nu y t) x = fade nu t • D i shear x := fun i =>
      congrFun (D_smul shear_smooth (fade nu t) i) x
    simp only [e, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, mul_zero]
  initial_condition x := by simp [layers, fade]
  velocity_smooth := by
    have : ContDiff ℝ ∞ fun z : Space 3 × ℝ => fade nu z.2 • shear z.1 := by
      have h := shear_smooth
      unfold fade
      fun_prop
    exact this.contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ x i := congrArg (fade nu t • ·) (shear_ok.isOnePeriodic x i)
  isOnePeriodic_pressure _ _ _ _ := rfl

/-- The spin of the layers. -/
theorem curl_layers (nu t : ℝ) (x : Space 3) : curl (fun y => layers nu y t) x =
    EuclideanSpace.single 2 (-(fade nu t * (Real.cos (2 * Real.pi * x 1) * (2 * Real.pi)))) := by
  have e : ∀ i, fderiv ℝ (fun y => layers nu y t) x (EuclideanSpace.single i 1) = fade nu t • D i shear x := fun i =>
    congrFun (D_smul shear_smooth (fade nu t) i) x
  ext a
  simp only [curl, e, D_shear]
  fin_cases a <;> simp

/-- It is at most `2π`. -/
theorem curl_layers_le {nu t : ℝ} (hnu : 0 ≤ nu) (ht : 0 ≤ t) (x : Space 3) :
    ‖curl (fun y => layers nu y t) x‖ ≤ 2 * Real.pi := by
  have h1 : fade nu t ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ 4 * Real.pi ^ 2 * nu * t := by positivity
    linarith)
  have h0 : 0 ≤ fade nu t := (Real.exp_pos _).le
  rw [curl_layers, PiLp.norm_single, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg Real.two_pi_pos.le]
  calc _ ≤ 1 * (1 * (2 * Real.pi)) := by
        gcongr
        exact Real.abs_cos_le_one _
    _ = _ := by ring

/-- It is not zero, at any time. -/
theorem curl_layers_ne (nu t : ℝ) : curl (fun y => layers nu y t) 0 ≠ 0 := by
  rw [curl_layers]
  have h : fade nu t ≠ 0 := (Real.exp_pos _).ne'
  simp [h, Real.pi_ne_zero]

/-- The criterion applies to a flow that spins, with friction and without. -/
example {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) : (∀ t, curl (layers nu · t) 0 ≠ 0) ∧ ∃ T' > T, ∃ v' p',
    PeriodicSolutionOn (Icc 0 T') nu shear v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = layers nu x t :=
  ⟨curl_layers_ne nu, beale_kato_majda hnu hT (layers_solution nu (uniqueDiffOn_Ico 0 T)) (b := fun _ => 2 * Real.pi)
    (integrableOn_const (by simp)) fun _ ht x => curl_layers_le hnu ht.1 x⟩

/-- The form of the textbook applies to it too: the integral of the largest spin is finite. -/
example {nu T : ℝ} (hnu : 0 ≤ nu) : ∫⁻ t in Ico 0 T, ⨆ x, ‖curl (layers nu · t) x‖ₑ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (2 * Real.pi)) measurableSet_Ico
    fun t ht => iSup_le fun x => ?_)
  · rw [setLIntegral_const, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (curl_layers_le hnu ht.1 x)

/-! ### A flow without friction that changes -/

/-- The spin of a smooth periodic solution on a closed stretch of time is bounded. -/
theorem exists_curl_bound {nu T : ℝ} (hT : 0 < T) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : PeriodicSolutionOn (Icc 0 T) nu u₀ v p) :
    ∃ W : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖curl (v · t) x‖ ≤ W := by
  have hs : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) := h.velocity_smooth
  have hD : ∀ i a, ContinuousOn (fun z : Space 3 × ℝ => fderiv ℝ (v · z.2) z.1 (EuclideanSpace.single i 1) a)
      (univ ×ˢ Icc 0 T) := fun i a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_continuousOn (D_joint (uniqueDiffOn_Icc hT) hs i).continuousOn
  have hc : ContinuousOn (fun z : Space 3 × ℝ => curl (v · z.2) z.1) (univ ×ˢ Icc 0 T) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    exacts [(hD 1 2).sub (hD 2 1), (hD 2 0).sub (hD 0 2), (hD 0 1).sub (hD 1 0)]
  have hK : IsCompact (cube 3 ×ˢ Icc 0 T) := isCompact_cube.prod isCompact_Icc
  obtain ⟨W, hW⟩ := hK.exists_bound_of_continuousOn (hc.mono (prod_mono_left (subset_univ _)))
  refine ⟨W, fun t ht x => ?_⟩
  have hp : IsOnePeriodic (curl (v · t)) := fun x i => by
    simp only [curl, (h.isOnePeriodic_velocity t ht).fderiv x i]
  obtain ⟨m, hm⟩ := exists_add_int_mem_box x
  rw [← hp.add_int m x]
  exact hW (_, t) ⟨box_subset_cube hm, ht⟩

/-- **All conditions of the criterion hold together for a flow without friction that changes** before the time `T`. The
last line is the condition in the form of the textbook. -/
theorem changing_flow : ∃ T > 0, ∃ v p, PeriodicSolutionOn (Ico 0 T) 0 Euler2D.Test.cross3 v p ∧
    (∃ t ∈ Ico 0 T, ∃ x, v x t ≠ v x 0) ∧ (∃ W : ℝ, ∀ t ∈ Ico 0 T, ∀ x, ‖curl (v · t) x‖ ≤ W) ∧
    ∫⁻ t in Ico 0 T, ⨆ x, ‖curl (v · t) x‖ₑ ≠ ⊤ := by
  obtain ⟨T, hT, v, p, h, -⟩ := Euler2D.Test.cross3_short
  have hn := (periodicSolutionOn_Icc.1 h).nsOn
  have h2 : 0 < T / 2 := by linarith
  -- on the first half the flow changes too
  obtain ⟨t, ht, x, hx⟩ := Euler2D.Test.cross3_moves h2 (periodicSolutionOn_Icc.2 ((hn.mono (uniqueDiffOn_Icc h2)
    (Icc_subset_Icc_right (by linarith))).toLocal h.initial_condition))
  obtain ⟨W, hW⟩ := exists_curl_bound hT h
  refine ⟨T, hT, v, p, periodicSolutionOn_Ico.2 ((hn.mono (uniqueDiffOn_Ico 0 T) Ico_subset_Icc_self).toHalfOpen
    h.initial_condition), ⟨t, ⟨ht.1, by linarith [ht.2]⟩, x, by rwa [h.initial_condition]⟩,
    ⟨W, fun t ht => hW t (Ico_subset_Icc_self ht)⟩, ?_⟩
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (g := fun _ => ENNReal.ofReal W) measurableSet_Ico
    fun t ht => iSup_le fun x => ?_)
  · rw [setLIntegral_const, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hW t (Ico_subset_Icc_self ht) x)

/-- So the criterion carries this changing flow beyond `T`. -/
theorem changing_flow_continues : ∃ T > 0, ∃ v p, PeriodicSolutionOn (Ico 0 T) 0 Euler2D.Test.cross3 v p ∧
    (∃ t ∈ Ico 0 T, ∃ x, v x t ≠ v x 0) ∧ ∃ T' > T, ∃ v' p',
      PeriodicSolutionOn (Icc 0 T') 0 Euler2D.Test.cross3 v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  obtain ⟨T, hT, v, p, h, hne, -, hω⟩ := changing_flow
  exact ⟨T, hT, v, p, h, hne, beale_kato_majda_integral le_rfl hT h hω⟩

end LeanBoard.BKM.CriterionTest
