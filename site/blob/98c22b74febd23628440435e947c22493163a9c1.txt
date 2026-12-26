import Mathlib
import LeanBoard.NS2D.Series
import LeanBoard.NS2D.ModeAlgebra

/-! L13 and L14: the velocity and the pressure. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-! ### Scalar series -/

theorem evalScalar_hasSum {a : ScalarMode} (ha : RapidScalar a) (x : ClayNavierStokes.Space 2) :
    HasSum (fun k => a k * wave k x) (evalScalar a x) := (ha.summable x).hasSum

theorem RapidScalar.summable_coeff {a : ScalarMode} (ha : RapidScalar a) : Summable a := by
  simpa [wave] using ha.summable 0

theorem star_wave (k : Freq) (x : ClayNavierStokes.Space 2) : star (wave k x) = wave (-k) x := by
  simp only [wave, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp
  rw [map_ofNat]
  ring

/-- A series whose coefficients satisfy the reality condition is real. -/
theorem evalScalar_im_eq_zero {a : ScalarMode} (h : ∀ k, a (-k) = star (a k)) (x : ClayNavierStokes.Space 2) :
    (evalScalar a x).im = 0 := by
  have e : star (evalScalar a x) = evalScalar a x := by
    unfold evalScalar
    rw [tsum_star, ← (Equiv.neg Freq).tsum_eq fun k => a k * wave k x]
    refine tsum_congr fun k => ?_
    rw [Equiv.neg_apply, h, ← star_wave, star_mul']
  exact Complex.conj_eq_iff_im.1 e

theorem evalScalar_fderiv_single {a : ScalarMode} (ha : RapidScalar a) (x : ClayNavierStokes.Space 2) (i : Fin 2) :
    fderiv ℝ (evalScalar a) x (EuclideanSpace.single i 1) = evalScalar (diffMode i a) x := by
  rw [evalScalar_fderiv ha, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem evalScalar_laplacian {a : ScalarMode} (ha : RapidScalar a) (x : ClayNavierStokes.Space 2) :
    Δ (evalScalar a) x = ∑ i, evalScalar (diffMode i (diffMode i a)) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hD : Differentiable ℝ (fderiv ℝ (evalScalar a)) :=
    ((evalScalar_contDiff ha).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have h1 : HasFDerivAt (fun y => fderiv ℝ (evalScalar a) y (EuclideanSpace.single i 1))
      ((fderiv ℝ (fderiv ℝ (evalScalar a)) x).flip (EuclideanSpace.single i 1)) x := by
    simpa using (hD x).hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)
  have h2 := h1.fderiv
  simp_rw [evalScalar_fderiv_single ha] at h2
  rw [← evalScalar_fderiv_single (ha.diff i), h2]
  simp [iteratedFDeriv_two_apply]

theorem fderiv_re_evalScalar {a : ScalarMode} (ha : RapidScalar a) (x e : ClayNavierStokes.Space 2) :
    fderiv ℝ (fun y => (evalScalar a y).re) x e = (fderiv ℝ (evalScalar a) x e).re := by
  have h := ((evalScalar_contDiff ha).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => (evalScalar a y).re) (Complex.reCLM.comp (fderiv ℝ (evalScalar a) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x h
  rw [h2.fderiv]
  rfl

/-- Coefficients that do not depend on time. -/
theorem smoothModes_const {a : ScalarMode} (ha : RapidScalar a) : SmoothModes fun _ => a := by
  refine ⟨fun k => contDiffOn_const, fun j m T _ => ?_⟩
  obtain ⟨M, hM⟩ := ha m
  refine ⟨M, fun t _ k => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sobolevWeight_pos k).le m)) (hM k)
  rw [iteratedDerivWithin_const]
  split_ifs <;> simp

/-! ### Fields with values in the plane -/

theorem evalMode_apply (u : Mode2) (x : ClayNavierStokes.Space 2) (i : Fin 2) :
    evalMode u x i = (evalScalar (fun k => u k i) x).re := rfl

theorem evalMode_contDiff {u : Mode2} (hu : ∀ i, RapidScalar fun k => u k i) : ContDiff ℝ ∞ (evalMode u) :=
  contDiff_euclidean.2 fun i => Complex.reCLM.contDiff.comp (evalScalar_contDiff (hu i))

theorem evalMode_fderiv {u : Mode2} (hu : ∀ i, RapidScalar fun k => u k i) (x e : ClayNavierStokes.Space 2)
    (i : Fin 2) : fderiv ℝ (evalMode u) x e i = (fderiv ℝ (evalScalar fun k => u k i) x e).re := by
  have h := ((evalMode_contDiff hu).differentiable (by simp) x).hasFDerivAt
  rw [← fderiv_re_evalScalar (hu i)]
  have h2 : HasFDerivAt (fun y => evalMode u y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (evalMode u) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h
  change _ = fderiv ℝ (fun y => evalMode u y i) x e
  rw [h2.fderiv]
  rfl

theorem evalMode_laplacian {u : Mode2} (hu : ∀ i, RapidScalar fun k => u k i) (x : ClayNavierStokes.Space 2)
    (i : Fin 2) : Δ (evalMode u) x i = (Δ (evalScalar fun k => u k i) x).re := by
  have h1 := ((evalMode_contDiff hu).of_le (m := 2) (by simp)).contDiffAt (x := x)
  have h2 := ((evalScalar_contDiff (hu i)).of_le (m := 2) (by simp)).contDiffAt (x := x)
  have e1 := h1.laplacian_CLM_comp_left (l := EuclideanSpace.proj (𝕜 := ℝ) i)
  have e2 := h2.laplacian_CLM_comp_left (l := Complex.reCLM)
  exact e1.symm.trans e2

theorem evalMode_hasDerivWithinAt {u : ℝ → Mode2} (hu : ∀ i, SmoothModes fun t k => u t k i) {t : ℝ} (ht : 0 ≤ t)
    (x : ClayNavierStokes.Space 2) :
    HasDerivWithinAt (fun τ => evalMode (u τ) x) (evalMode (fun k i => dtMode (fun τ k => u τ k i) t k) x)
      (Ici 0) t := by
  have h : HasDerivWithinAt (fun τ => fun i => (evalScalar (fun k => u τ k i) x).re)
      (fun i => (evalScalar (dtMode (fun τ k => u τ k i) t) x).re) (Ici 0) t :=
    hasDerivWithinAt_pi.2 fun i =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (evalScalar_hasDerivWithinAt (hu i) ht x)
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t h

theorem gradient_apply (f : ClayNavierStokes.Space 2 → ℝ) (x : ClayNavierStokes.Space 2) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-! ### The nonlinear term and the pressure -/

theorem summable_conv_term {a b : ScalarMode} (ha : RapidScalar a) (hb : RapidScalar b) (k : Freq) :
    Summable fun m => a m * b (k - m) := by
  obtain ⟨M, hM⟩ := hb 0
  refine Summable.of_norm_bounded (ha.summable_coeff.norm.mul_right M) fun m => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hM (k - m)) (norm_nonneg _)

/-- The coefficients of `(u · ∇) u`, written with convolutions. -/
noncomputable def convAdvect (u : Mode2) (j : Fin 2) : ScalarMode := fun k =>
  scalarConv (fun m => u m 0) (diffMode 0 fun m => u m j) k +
    scalarConv (fun m => u m 1) (diffMode 1 fun m => u m j) k

theorem advectMode_eq_convAdvect {u : Mode2} (hu : ∀ i, RapidScalar fun k => u k i) (k : Freq) (j : Fin 2) :
    advectMode u u k j = convAdvect u j k := by
  unfold advectMode convAdvect scalarConv
  rw [← (summable_conv_term (hu 0) ((hu j).diff 0) k).tsum_add (summable_conv_term (hu 1) ((hu j).diff 1) k),
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [diffMode, Pi.sub_apply]
  ring

theorem abs_le_sobolevWeight (k : Freq) (j : Fin 2) : |(k j : ℝ)| ≤ sobolevWeight k := by
  have h : (k j : ℝ) ^ 2 ≤ freqNormSq k := by
    unfold freqNormSq
    fin_cases j <;> simp <;> positivity
  unfold sobolevWeight
  nlinarith [sq_abs (k j : ℝ), sq_nonneg (|(k j : ℝ)| - 1), abs_nonneg (k j : ℝ)]

theorem smoothModes_diffMode {a : ℝ → ScalarMode} (ha : SmoothModes a) (j : Fin 2) :
    SmoothModes fun t => diffMode j (a t) := by
  refine ha.multiplier (c := fun k => 2 * Real.pi * Complex.I * (k j : ℂ)) (C := 2 * Real.pi) (n := 1) fun k => ?_
  have e : ‖2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)‖ = 2 * Real.pi * |(k j : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [e, pow_one]
  exact mul_le_mul_of_nonneg_left (abs_le_sobolevWeight k j) (by positivity)

theorem smoothModes_convAdvect {u : ℝ → Mode2} (hu : ∀ i, SmoothModes fun t k => u t k i) (j : Fin 2) :
    SmoothModes fun t => convAdvect (u t) j :=
  ((hu 0).conv (smoothModes_diffMode (hu j) 0)).add ((hu 1).conv (smoothModes_diffMode (hu j) 1))

/-- The multiplier that gives the pressure from component `j` of the nonlinear term. -/
noncomputable def pressureFactor (j : Fin 2) (k : Freq) : ℂ :=
  Complex.I * (k j : ℂ) / (2 * Real.pi * (freqNormSq k : ℂ))

theorem norm_pressureFactor_le (j : Fin 2) (k : Freq) : ‖pressureFactor j k‖ ≤ 1 := by
  have h0 := freqNormSq_nonneg k
  have h1 : |(k j : ℝ)| ≤ (k j : ℝ) ^ 2 := by
    have : |k j| ≤ k j ^ 2 := by
      rw [← sq_abs]
      rcases (abs_nonneg (k j)).eq_or_lt with h | h
      · rw [← h]; norm_num
      · nlinarith
    exact_mod_cast this
  have h2 : (k j : ℝ) ^ 2 ≤ freqNormSq k := by
    unfold freqNormSq
    fin_cases j <;> simp <;> positivity
  have e : ‖pressureFactor j k‖ = |(k j : ℝ)| / (2 * Real.pi * freqNormSq k) := by
    simp [pressureFactor, abs_of_pos Real.pi_pos, abs_of_nonneg h0]
  rw [e]
  refine div_le_one_of_le₀ ?_ (by positivity)
  nlinarith [Real.pi_gt_three]

/-- The coefficients of the pressure. -/
noncomputable def pressureMode (u : Mode2) : ScalarMode := fun k =>
  pressureFactor 0 k * convAdvect u 0 k + pressureFactor 1 k * convAdvect u 1 k

theorem smoothModes_pressureMode {u : ℝ → Mode2} (hu : ∀ i, SmoothModes fun t k => u t k i) :
    SmoothModes fun t => pressureMode (u t) := by
  have h : ∀ j, SmoothModes fun t k => pressureFactor j k * convAdvect (u t) j k := fun j =>
    (smoothModes_convAdvect hu j).multiplier (C := 1) (n := 0) fun k => by simpa using norm_pressureFactor_le j k
  exact (h 0).add (h 1)

theorem freqNormSq_ne_zero {k : Freq} (hk : k ≠ 0) : freqNormSq k ≠ 0 := by
  intro h
  unfold freqNormSq at h
  apply hk
  have h0 : (k 0 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
  have h1 : (k 1 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
  ext i
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1

/-- What the Leray projection takes away is the gradient of the pressure. -/
theorem sub_lerayMode {u : Mode2} (hu : ∀ i, RapidScalar fun k => u k i) (k : Freq) (i : Fin 2) :
    convAdvect u i k - lerayMode (advectMode u u) k i = -diffMode i (pressureMode u) k := by
  unfold lerayMode lerayAt
  split_ifs with hk
  · subst hk
    simp [advectMode_eq_convAdvect hu, diffMode]
  · have h : (freqNormSq k : ℂ) ≠ 0 := by exact_mod_cast freqNormSq_ne_zero hk
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [advectMode_eq_convAdvect hu, diffMode, pressureMode, pressureFactor]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

theorem rapidScalar_dtMode {a : ℝ → ScalarMode} (ha : SmoothModes a) {t : ℝ} (ht : 0 ≤ t) :
    RapidScalar (dtMode a t) := by
  intro m
  obtain ⟨M, hM⟩ := ha.bound 1 m t ht
  refine ⟨M, fun k => ?_⟩
  have := hM t ⟨ht, le_rfl⟩ k
  rwa [iteratedDerivWithin_one] at this

/-- The product `(u · ∇) u_j` of real fields. -/
theorem evalScalar_convAdvect {u : Mode2} (hu : ∀ i, RapidScalar fun k => u k i) (hr : IsRealMode u)
    (x : ClayNavierStokes.Space 2) (j : Fin 2) :
    (evalScalar (convAdvect u j) x).re = fderiv ℝ (evalMode u) x (evalMode u x) j := by
  have hreal : ∀ i, evalScalar (fun k => u k i) x = ((evalMode u x i : ℝ) : ℂ) := fun i =>
    Complex.ext rfl (evalScalar_im_eq_zero (fun k => hr k i) x)
  have hs : ∀ l, HasSum (fun k => scalarConv (fun m => u m l) (diffMode l fun m => u m j) k * wave k x)
      (evalScalar (fun k => u k l) x * evalScalar (diffMode l fun m => u m j) x) := fun l => by
    rw [← evalScalar_conv (hu l) ((hu j).diff l)]
    refine Summable.hasSum ?_
    have h := ((smoothModes_const (hu l)).conv (smoothModes_const ((hu j).diff l))).rapid le_rfl
    exact h.summable x
  have e : evalScalar (convAdvect u j) x = _ :=
    (((hs 0).add (hs 1)).congr_fun fun k => by simp only [convAdvect]; ring).tsum_eq
  rw [evalMode_fderiv hu, evalScalar_fderiv (hu j), Fin.sum_univ_two, e, hreal 0, hreal 1]

/-- The equation, as an identity between complex series. -/
theorem evalScalar_equation {nu : ℝ} {u : ℝ → Mode2} (hu : ∀ i, SmoothModes fun t k => u t k i) {t : ℝ} (ht : 0 ≤ t)
    (hode : ∀ k : Freq, ∀ i : Fin 2, HasDerivWithinAt (fun τ => u τ k i)
      ((nu : ℂ) * laplacianMode (u t) k i - lerayMode (advectMode (u t) (u t)) k i) (Ici 0) t)
    (x : ClayNavierStokes.Space 2) (i : Fin 2) :
    evalScalar (dtMode (fun τ k => u τ k i) t) x + evalScalar (convAdvect (u t) i) x =
      nu * Δ (evalScalar fun k => u t k i) x - evalScalar (diffMode i (pressureMode (u t))) x := by
  have hR : ∀ i, RapidScalar fun k => u t k i := fun i => (hu i).rapid ht
  have h1 := (evalScalar_hasSum (rapidScalar_dtMode (hu i) ht) x).add
    (evalScalar_hasSum ((smoothModes_convAdvect hu i).rapid ht) x)
  have h2 := (((evalScalar_hasSum (((hR i).diff 0).diff 0) x).add
    (evalScalar_hasSum (((hR i).diff 1).diff 1) x)).mul_left (nu : ℂ)).sub
    (evalScalar_hasSum (((smoothModes_pressureMode hu).rapid ht).diff i) x)
  rw [evalScalar_laplacian (hR i), Fin.sum_univ_two]
  refine h1.unique ?_
  convert h2 using 2 with k
  have hd : dtMode (fun τ k => u τ k i) t k = _ := (hode k i).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hl := sub_lerayMode hR k i
  rw [hd]
  generalize diffMode i (pressureMode (u t)) k = P at hl ⊢
  simp only [laplacianMode, diffMode, freqNormSq]
  push_cast
  linear_combination wave k x * hl + (-(nu : ℂ) * (2 * Real.pi) ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * u t k i *
    wave k x) *
    (Complex.I_sq)

theorem divergence_evalMode {u : Mode2} (hu : ∀ i, RapidScalar fun k => u k i) (hd : IsDivFreeMode u)
    (x : ClayNavierStokes.Space 2) : ClayNavierStokes.divergence (evalMode u) x = 0 := by
  have e : ClayNavierStokes.divergence (evalMode u) x =
      ∑ i, fderiv ℝ (evalMode u) x (EuclideanSpace.single i 1) i := by
    unfold ClayNavierStokes.divergence
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [EuclideanSpace.inner_single_left]
  have h := (evalScalar_hasSum ((hu 0).diff 0) x).add (evalScalar_hasSum ((hu 1).diff 1) x)
  have h0 : evalScalar (diffMode 0 fun k => u k 0) x + evalScalar (diffMode 1 fun k => u k 1) x = 0 := by
    refine h.unique ?_
    convert hasSum_zero with k
    simp only [diffMode]
    linear_combination (2 * Real.pi * Complex.I * wave k x) * hd k
  rw [e, Fin.sum_univ_two, evalMode_fderiv hu, evalMode_fderiv hu, evalScalar_fderiv_single (hu 0),
    evalScalar_fderiv_single (hu 1), ← Complex.add_re, h0, Complex.zero_re]

theorem contDiffOn_re_evalScalar {a : ℝ → ScalarMode} (ha : SmoothModes a) :
    ContDiffOn ℝ ∞ (fun p : ClayNavierStokes.Space 2 × ℝ => (evalScalar (a p.2) p.1).re) (univ ×ˢ Ici 0) :=
  Complex.reCLM.contDiff.comp_contDiffOn (evalScalar_contDiffOn ha)

theorem contDiffOn_evalMode {u : ℝ → Mode2} (hu : ∀ i, SmoothModes fun t k => u t k i) :
    ContDiffOn ℝ ∞ (fun p : ClayNavierStokes.Space 2 × ℝ => evalMode (u p.2) p.1) (univ ×ˢ Ici 0) := by
  refine contDiffOn_euclidean.2 fun i => ?_
  have h := contDiffOn_re_evalScalar (hu i)
  simp only [evalMode_apply]
  exact h

theorem evalMode_periodic (u : Mode2) : ClayNavierStokes.IsOnePeriodic (evalMode u) := by
  intro x i
  ext j
  rw [evalMode_apply, evalMode_apply, evalScalar_periodic (fun k => u k j) x i]

/-- **L13 & L14:** Smooth velocity + explicit Fourier pressure reconstruction:
given the limit mode trajectory `v̂` from L12, define `v(x, t) = evalMode (v̂ t) x` and
`p(x, t)` via `p̂(0, t) = 0`, `p̂(k, t) = i (k · advectMode(v̂, v̂)(k)) / (2π |k|²)` (`k ≠ 0`).
Then `(v, p)` is a smooth 1-periodic Navier–Stokes solution with viscosity `ν` and force `0`. -/
theorem reconstruct_periodic_solution {nu : ℝ} (hnu : 0 < nu)
    {u₀ : ClayNavierStokes.Space 2 → ClayNavierStokes.Space 2}
    {m₀ : Mode2} (hm₀ : ∀ x, evalMode m₀ x = u₀ x)
    {vHat : ℝ → Mode2}
    (hv_reg : ∀ t ≥ 0, RapidDecay (vHat t) ∧ IsRealMode (vHat t) ∧ IsDivFreeMode (vHat t))
    (hv_init : vHat 0 = m₀)
    (hv_smooth : ∀ k i, ContDiffOn ℝ ∞ (fun τ => vHat τ k i) (Ici 0))
    (hv_dt : ∀ j m : ℕ, ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      MemH (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Ici 0) t) ∧
      sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Ici 0) t) ≤ M)
    (hv_ode : ∀ t ≥ 0, ∀ k : Freq, ∀ i : Fin 2,
      HasDerivWithinAt (fun τ => vHat τ k i)
        ((nu : ℂ) * laplacianMode (vHat t) k i - lerayMode (advectMode (vHat t) (vHat t)) k i)
        (Ici 0) t) :
    ∃ v p, ClayNavierStokes.NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  have hV : ∀ i, SmoothModes fun t k => vHat t k i := smoothModes_of_sobolev hv_smooth hv_dt
  have hR : ∀ t ≥ 0, ∀ i, RapidScalar fun k => vHat t k i := fun t ht i => (hV i).rapid ht
  have hP := smoothModes_pressureMode hV
  refine ⟨fun x t => evalMode (vHat t) x, fun x t => (evalScalar (pressureMode (vHat t)) x).re,
    ⟨⟨fun x t ht => ?_, fun x t ht => divergence_evalMode (hR t ht) (hv_reg t ht).2.2 x, fun x => ?_, ?_, ?_⟩,
      fun t _ x i => ?_, fun t _ x i => ?_⟩⟩
  · rw [(evalMode_hasDerivWithinAt hV ht x).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    ext i
    have h := congrArg Complex.re (evalScalar_equation hV ht (hv_ode t ht) x i)
    rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, evalScalar_convAdvect (hR t ht) (hv_reg t ht).2.1,
      ← evalMode_laplacian (hR t ht), ← evalScalar_fderiv_single (hP.rapid ht),
      ← fderiv_re_evalScalar (hP.rapid ht), ← gradient_apply] at h
    change (evalScalar (dtMode (fun τ k => vHat τ k i) t) x).re +
      fderiv ℝ (evalMode (vHat t)) x (evalMode (vHat t) x) i = nu * Δ (evalMode (vHat t)) x i -
        gradient (fun y => (evalScalar (pressureMode (vHat t)) y).re) x i + 0
    rw [add_zero]
    exact h
  · change evalMode (vHat 0) x = u₀ x
    rw [hv_init, hm₀]
  · exact contDiffOn_evalMode hV
  · have h := contDiffOn_re_evalScalar hP
    exact h
  · exact evalMode_periodic (vHat t) x i
  · exact congrArg Complex.re (evalScalar_periodic (pressureMode (vHat t)) x i)

end LeanBoard.NS2D
