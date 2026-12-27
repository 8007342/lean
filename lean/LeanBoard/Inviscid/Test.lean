import LeanBoard.BKM.Calculus
import LeanBoard.Inviscid.Global2D
import LeanBoard.Inviscid.Space3D

/-!
# A test of the two limits: sliding layers, where the distance is known exactly

The layers `sin(2π xⱼ) eᵢ`, `i ≠ j`, slide over each other. With friction `nu` they slow down as `e^(-4π²νt)`, without
friction they go on as they are. Both are exact solutions, in the plane and in space, and the proof is the same for both.

* So the two flows of the theorems can really differ: the square mean of their distance is `(1 - e^(-4π²νt))² / 2`.
* For small `nu` this lies between two positive multiples of `nu²`. So the rate in the theorems is right, and no power
  `nu ^ a` with `a > 2` can stand in the place of `nu ^ 2`.

This says nothing about the bound `C √nu` for the largest distance: for the layers that distance is of order `nu`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.Inviscid.Test

variable {n : ℕ} {i j : Fin n}

/-- Layers that slide in the direction `i`, with a speed that depends on the coordinate `j` only. -/
noncomputable def shear (i j : Fin n) (x : Space n) : Space n :=
  Real.sin (2 * Real.pi * x j) • EuclideanSpace.single i 1

/-- The factor `e^(-4π²νt)` by which friction slows the layers. -/
noncomputable def fade (nu t : ℝ) : ℝ := Real.exp (-(4 * Real.pi ^ 2 * nu) * t)

/-- The layers at the time `t`. -/
noncomputable def layers (i j : Fin n) (nu : ℝ) (x : Space n) (t : ℝ) : Space n := fade nu t • shear i j x

private lemma coord (j : Fin n) (x : Space n) :
    HasFDerivAt (fun x : Space n => x j) (EuclideanSpace.proj j : Space n →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj j : Space n →L[ℝ] ℝ).hasFDerivAt

private lemma shear_smooth : ContDiff ℝ ∞ (shear i j) := by unfold shear; fun_prop

private lemma D_shear (k : Fin n) : D k (shear i j) = fun x =>
    (Real.cos (2 * Real.pi * x j) * (2 * Real.pi) * (if j = k then 1 else 0)) • EuclideanSpace.single i 1 :=
  funext fun x => by
    unfold shear
    rw [D, (((coord j x).const_mul (2 * Real.pi)).sin.smul_const (EuclideanSpace.single i 1 : Space n)).fderiv]
    simp [Pi.single_apply]

private lemma laplacian_shear (x : Space n) : Δ (shear i j) x = -(4 * Real.pi ^ 2) • shear i j x := by
  have h2 : ∀ c : ℝ, D j (fun x : Space n => (Real.cos (2 * Real.pi * x j) * (2 * Real.pi) * c) •
      (EuclideanSpace.single i 1 : Space n)) x = (-(4 * Real.pi ^ 2) * c * Real.sin (2 * Real.pi * x j)) •
        EuclideanSpace.single i 1 := fun c => by
    rw [D, ((((coord j x).const_mul (2 * Real.pi)).cos.mul_const (2 * Real.pi)).mul_const c |>.smul_const
      (EuclideanSpace.single i 1 : Space n)).fderiv]
    simp
    ring_nf
  rw [laplacian_eq shear_smooth]
  change ∑ k, D k (D k (shear i j)) x = _
  rw [Finset.sum_eq_single j]
  · rw [D_shear j, h2, shear, smul_smul]
    simp
  · intro k _ hk
    rw [D_shear k]
    simp [hk.symm, D]
  · simp

private lemma div_shear (hij : i ≠ j) (x : Space n) : divergence (shear i j) x = 0 := by
  rw [divergence_eq]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [D_shear k]
  by_cases hk : j = k
  · subst hk
    simp [hij.symm]
  · simp [hk]

private lemma shear_periodic : IsOnePeriodic (shear i j) := fun x k => by
  by_cases hk : j = k
  · subst hk
    simp [shear, mul_add]
  · simp [shear, hk]

/-- They are an allowed start. -/
theorem shear_ok (hij : i ≠ j) : InitialVelocityConditionPeriodic (shear i j) where
  div_free := div_shear hij
  smooth := shear_smooth
  isOnePeriodic := shear_periodic

/-- The layers are an exact solution for every viscosity, on every set of times with unique derivatives. -/
theorem layers_solution (hij : i ≠ j) (nu : ℝ) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) :
    PeriodicSolutionOn J nu (shear i j) (layers i j nu) fun _ _ => 0 where
  navier_stokes x t ht := by
    have h1 : HasDerivAt (fun s => layers i j nu x s) ((fade nu t * -(4 * Real.pi ^ 2 * nu)) • shear i j x) t := by
      have h := (((hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2 * nu))).exp).smul_const (shear i j x)
      simpa [layers, fade] using h
    have h2 : fderiv ℝ (fun y => layers i j nu y t) x (layers i j nu x t) = 0 := by
      have h := ((shear_smooth.differentiable (by simp) x).hasFDerivAt.const_smul (fade nu t)).fderiv (𝕜 := ℝ)
        (f := fun y => fade nu t • shear i j y)
      refine (congrArg (fun A => A (layers i j nu x t)) h).trans ?_
      change fade nu t • fderiv ℝ (shear i j) x (fade nu t • Real.sin (2 * Real.pi * x j) •
        EuclideanSpace.single i 1) = 0
      have h0 : fderiv ℝ (shear i j) x (EuclideanSpace.single i 1) = 0 := by
        have := congrFun (D_shear (i := i) (j := j) i) x
        rw [D] at this
        rw [this]
        simp [hij.symm]
      rw [map_smul, map_smul, h0, smul_zero, smul_zero, smul_zero]
    have h3 : Δ (fun y => layers i j nu y t) x = fade nu t • Δ (shear i j) x := by
      refine (congrFun (laplacian_eq (shear_smooth.const_smul (fade nu t))) x).trans ?_
      rw [laplacian_eq shear_smooth, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [D_smul shear_smooth, D_smul (D_contDiff shear_smooth k)]
    have h4 : gradient (fun _ : Space n => (0 : ℝ)) x = 0 := by simp [gradient]
    rw [h1.hasDerivWithinAt.derivWithin (hJ t ht), h2, h3, h4, laplacian_shear, add_zero, sub_zero, smul_smul,
      smul_smul]
    congr 1
    ring
  div_free x t _ := by
    have h0 := div_shear hij x
    rw [divergence_eq] at h0 ⊢
    have e : ∀ k, D k (fun y => layers i j nu y t) x = fade nu t • D k (shear i j) x := fun k =>
      congrFun (D_smul shear_smooth (fade nu t) k) x
    simp only [e, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, mul_zero]
  initial_condition x := by simp [layers, fade]
  velocity_smooth := by
    have : ContDiff ℝ ∞ fun z : Space n × ℝ => fade nu z.2 • shear i j z.1 := by
      have h := shear_smooth (i := i) (j := j)
      unfold fade
      fun_prop
    exact this.contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ x k := congrArg (fade nu t • ·) (shear_periodic x k)
  isOnePeriodic_pressure _ _ _ _ := rfl

/-! ### The distance -/

private lemma volume_box : volume (box n) = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv
    (univ.pi fun _ : Fin n => Ico (0 : ℝ) 1)
  have e : (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' (univ.pi fun _ : Fin n => Ico (0 : ℝ) 1) = box n := by
    ext x
    simp [Set.mem_pi, box]
  rw [← e, h, Real.volume_pi_Ico]
  simp

private lemma integral_sin_sq (j : Fin n) : ∫ x in box n, Real.sin (2 * Real.pi * x j) ^ 2 = 1 / 2 := by
  let g : Space n → ℝ := fun x => Real.sin (4 * Real.pi * x j)
  have hg : ContDiff ℝ 1 g := by fun_prop
  have hp : IsOnePeriodic g := fun x k => by
    by_cases hk : j = k
    · subst hk
      have h : 4 * Real.pi * (x j + 1) = 4 * Real.pi * x j + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
      simp only [g, PiLp.add_apply, PiLp.single_apply, if_true, h]
      exact Real.sin_add_nat_mul_two_pi _ _
    · simp [g, hk]
  have h0 := integral_box_fderiv hg hp j
  have hd : ∀ x, fderiv ℝ g x (EuclideanSpace.single j 1) = Real.cos (4 * Real.pi * x j) * (4 * Real.pi) := fun x => by
    rw [((coord j x).const_mul (4 * Real.pi)).sin.fderiv]
    simp
  simp only [hd] at h0
  rw [integral_mul_const] at h0
  have h1 : ∫ x in box n, Real.cos (4 * Real.pi * x j) = 0 :=
    (mul_eq_zero.1 h0).resolve_right (by positivity)
  have e : ∀ x : Space n, Real.sin (2 * Real.pi * x j) ^ 2 = 1 / 2 - 1 / 2 * Real.cos (4 * Real.pi * x j) := fun x => by
    rw [Real.sin_sq_eq_half_sub, show 2 * (2 * Real.pi * x j) = 4 * Real.pi * x j by ring]
    ring
  simp only [e]
  rw [integral_sub (integrableOn_box continuous_const) (integrableOn_box (by fun_prop)), integral_const_mul, h1,
    setIntegral_const, Measure.real, volume_box]
  simp

/-- A periodic solution, in the words of the proofs. -/
theorem nsOn_of_solution {J : Set ℝ} {nu : ℝ} {u₀ : Space n → Space n} {v : Space n → ℝ → Space n}
    {p : Space n → ℝ → ℝ} (h : PeriodicSolutionOn J nu u₀ v p) : NSOn nu J v p := fun t ht =>
  ⟨fun x => h.navier_stokes x t ht, fun x => h.div_free x t ht, fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
    fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩, h.isOnePeriodic_velocity t ht, h.isOnePeriodic_pressure t ht⟩

/-- **The exact distance**, for all solutions that start from the layers: `(1 - e^(-4π²νt))² / 2`. -/
theorem distance (hij : i ≠ j) {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {v v₀ : Space n → ℝ → Space n}
    {p p₀ : Space n → ℝ → ℝ} (h : PeriodicSolutionOn (Icc 0 T) nu (shear i j) v p)
    (h₀ : PeriodicSolutionOn (Icc 0 T) 0 (shear i j) v₀ p₀) :
    ∀ t ∈ Icc 0 T, ∫ x in box n, ‖v x t - v₀ x t‖ ^ 2 = (1 - fade nu t) ^ 2 / 2 := fun t ht => by
  have hJ := uniqueDiffOn_Icc hT
  have l := layers_solution hij nu hJ
  have l₀ := layers_solution hij 0 hJ
  have e := (nsOn_of_solution h).unique hnu hT (nsOn_of_solution l)
    (fun x => (h.initial_condition x).trans (l.initial_condition x).symm) t ht
  have e₀ := (nsOn_of_solution h₀).unique le_rfl hT (nsOn_of_solution l₀)
    (fun x => (h₀.initial_condition x).trans (l₀.initial_condition x).symm) t ht
  have hx : ∀ x, ‖v x t - v₀ x t‖ ^ 2 = (1 - fade nu t) ^ 2 * Real.sin (2 * Real.pi * x j) ^ 2 := fun x => by
    have h1 : fade 0 t = 1 := by simp [fade]
    rw [e, e₀, layers, layers, h1, ← sub_smul, shear, smul_smul, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  simp only [hx]
  rw [integral_const_mul, integral_sin_sq]
  ring

/-- The distance is at least a multiple of `nu²`, as long as `4π²νT ≤ 1`. -/
theorem distance_ge (hij : i ≠ j) {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) (hs : 4 * Real.pi ^ 2 * nu * T ≤ 1)
    {v v₀ : Space n → ℝ → Space n} {p p₀ : Space n → ℝ → ℝ} (h : PeriodicSolutionOn (Icc 0 T) nu (shear i j) v p)
    (h₀ : PeriodicSolutionOn (Icc 0 T) 0 (shear i j) v₀ p₀) :
    2 * Real.pi ^ 4 * T ^ 2 * nu ^ 2 ≤ ∫ x in box n, ‖v x T - v₀ x T‖ ^ 2 := by
  rw [distance hij hnu hT h h₀ T ⟨hT.le, le_rfl⟩]
  set s := 4 * Real.pi ^ 2 * nu * T with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hf : fade nu T * (1 + s) ≤ 1 := by
    have h1 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have h2 : fade nu T * Real.exp s = 1 := by
      rw [fade, ← Real.exp_add, show -(4 * Real.pi ^ 2 * nu) * T + s = 0 by rw [hsdef]; ring, Real.exp_zero]
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h2.le
  have hf0 : 0 < fade nu T := Real.exp_pos _
  have h3 : s / 2 ≤ 1 - fade nu T := by nlinarith
  have h4 : (s / 2) ^ 2 ≤ (1 - fade nu T) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : 2 * Real.pi ^ 4 * T ^ 2 * nu ^ 2 = (s / 2) ^ 2 / 2 := by rw [hsdef]; ring
  linarith

/-- **No better rate.** No bound `C * nu ^ a` with `a > 2` holds for all small `nu`: for every such `a` and `C` there is
a viscosity between 0 and 1 for which all solutions that start from the layers are further apart at the time `T`. -/
theorem no_better_rate (hij : i ≠ j) {T a : ℝ} (hT : 0 < T) (ha : 2 < a) (C : ℝ) : ∃ nu ∈ Ioo (0 : ℝ) 1,
    ∀ v p v₀ p₀, PeriodicSolutionOn (Icc 0 T) nu (shear i j) v p → PeriodicSolutionOn (Icc 0 T) 0 (shear i j) v₀ p₀ →
      C * nu ^ a < ∫ x in box n, ‖v x T - v₀ x T‖ ^ 2 := by
  have hc : 0 < 2 * Real.pi ^ 4 * T ^ 2 := by positivity
  have h1 : Tendsto (fun nu : ℝ => C * nu ^ (a - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (a - 2) (.inr (by linarith))).tendsto.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow (by linarith), mul_zero] at h
  have h2 : Tendsto (fun nu : ℝ => 4 * Real.pi ^ 2 * nu * T) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun nu : ℝ => 4 * Real.pi ^ 2 * nu * T := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨nu, h1, h2, h3⟩ := ((h1.eventually_lt_const hc).and
    ((h2.eventually_le_const one_pos).and (Ioo_mem_nhdsGT one_pos))).exists
  refine ⟨nu, h3, fun v p v₀ p₀ h h₀ => lt_of_lt_of_le ?_ (distance_ge hij h3.1.le hT h2 h h₀)⟩
  have h4 : nu ^ a = nu ^ (a - 2) * nu ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h3.1]
    norm_num
  rw [h4, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h1 (by have := h3.1; positivity)

/-! ### Together with the two theorems -/

/-- **In the plane**, on every `[0, T]`: the square mean of the distance lies between two positive multiples of `nu²`.
The upper bound is the theorem, the lower one comes from the exact flow. -/
theorem plane_rate {T : ℝ} (hT : 0 < T) : ∃ c > 0, ∃ C, ∃ δ > 0, ∀ nu ∈ Ioo 0 δ, ∀ v p v₀ p₀,
    NavierStokesExistenceAndSmoothnessPeriodic nu (shear (0 : Fin 2) 1) 0 v p →
    NavierStokesExistenceAndSmoothnessPeriodic 0 (shear (0 : Fin 2) 1) 0 v₀ p₀ →
      c * nu ^ 2 ≤ ∫ x in box 2, ‖v x T - v₀ x T‖ ^ 2 ∧ ∫ x in box 2, ‖v x T - v₀ x T‖ ^ 2 ≤ C * nu ^ 2 := by
  have hij : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨-, -, h⟩ := inviscid_limit_2d_global (shear_ok hij)
  obtain ⟨C, -, hC⟩ := h T hT
  refine ⟨2 * Real.pi ^ 4 * T ^ 2, by positivity, C, 1 / (4 * Real.pi ^ 2 * T), by positivity,
    fun nu hnu v p v₀ p₀ h h₀ => ⟨?_, hC hnu.1.le h h₀ T ⟨hT.le, le_rfl⟩⟩⟩
  have hs : 4 * Real.pi ^ 2 * nu * T ≤ 1 := by
    have := (lt_div_iff₀ (by positivity)).1 hnu.2
    linarith
  have hJ := uniqueDiffOn_Icc hT
  have hn := (globalPeriodic_to_nsOn h).mono hJ Icc_subset_Ici_self
  have hn₀ := (globalPeriodic_to_nsOn h₀).mono hJ Icc_subset_Ici_self
  have k : ∀ {μ : ℝ} {w : Space 2 → ℝ → Space 2} {q : Space 2 → ℝ → ℝ}, NSOn μ (Icc 0 T) w q →
      (∀ x, w x 0 = shear 0 1 x) → PeriodicSolutionOn (Icc 0 T) μ (shear 0 1) w q := fun h h0 =>
    ⟨fun x t ht => (h t ht).eqn x, fun x t ht => (h t ht).div_free x, h0, fun z hz => (h z.2 hz.2).vel z.1,
      fun z hz => (h z.2 hz.2).pre z.1, fun t ht => (h t ht).per_v, fun t ht => (h t ht).per_p⟩
  exact distance_ge hij hnu.1.le hT hs (k hn h.initial_condition) (k hn₀ h₀.initial_condition)

/-- **In space**, at the end of the short time that the theorem gives. -/
theorem space_rate : ∃ T > 0, ∃ c > 0, ∃ C, ∃ δ > 0, ∀ nu ∈ Ioo 0 δ, ∀ v p v₀ p₀,
    PeriodicSolutionOn (Icc 0 T) nu (shear (0 : Fin 3) 1) v p →
    PeriodicSolutionOn (Icc 0 T) 0 (shear (0 : Fin 3) 1) v₀ p₀ →
      c * nu ^ 2 ≤ ∫ x in box 3, ‖v x T - v₀ x T‖ ^ 2 ∧ ∫ x in box 3, ‖v x T - v₀ x T‖ ^ 2 ≤ C * nu ^ 2 := by
  have hij : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨T, hT, -, C, -, hC⟩ := inviscid_limit_3d_local (shear_ok hij)
  refine ⟨T, hT, 2 * Real.pi ^ 4 * T ^ 2, by positivity, C, 1 / (4 * Real.pi ^ 2 * T), by positivity,
    fun nu hnu v p v₀ p₀ h h₀ => ⟨distance_ge hij hnu.1.le hT ?_ h h₀, (hC hnu.1.le h h₀).1 T ⟨hT.le, le_rfl⟩⟩⟩
  have := (lt_div_iff₀ (by positivity)).1 hnu.2
  linarith

end LeanBoard.Inviscid.Test
