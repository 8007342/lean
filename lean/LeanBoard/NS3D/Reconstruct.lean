import Mathlib
import LeanBoard.NS3D.Series
import LeanBoard.NS3D.ModeAlgebra

/-!
# M11: Smooth 3D velocity & explicit Fourier pressure reconstruction on `ℝ³ × [0, T]`

Proves `reconstruct_local_solution3` word-for-word from `LeanBoard/Drafts/NSNext.lean`
(`plan/ns-next.md`).
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

/-! ### 3D scalar series helpers -/

theorem evalScalar3_hasSum {a : ScalarMode3} (ha : RapidScalar3 a) (x : ClayNavierStokes.Space 3) :
    HasSum (fun k => a k * wave3 k x) (evalScalar3 a x) := (ha.summable x).hasSum

theorem RapidScalar3.summable_coeff {a : ScalarMode3} (ha : RapidScalar3 a) : Summable a := by
  simpa [wave3] using ha.summable 0

theorem star_wave3 (k : Freq3) (x : ClayNavierStokes.Space 3) : star (wave3 k x) = wave3 (-k) x := by
  simp only [wave3, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp
  rw [map_ofNat]
  ring

/-- A 3D Fourier series whose coefficients satisfy the reality condition is real-valued. -/
theorem evalScalar3_im_eq_zero {a : ScalarMode3} (h : ∀ k, a (-k) = star (a k))
    (x : ClayNavierStokes.Space 3) : (evalScalar3 a x).im = 0 := by
  have e : star (evalScalar3 a x) = evalScalar3 a x := by
    unfold evalScalar3
    rw [tsum_star, ← (Equiv.neg Freq3).tsum_eq fun k => a k * wave3 k x]
    refine tsum_congr fun k => ?_
    rw [Equiv.neg_apply, h, ← star_wave3, star_mul']
  exact Complex.conj_eq_iff_im.1 e

theorem evalScalar3_fderiv_single {a : ScalarMode3} (ha : RapidScalar3 a)
    (x : ClayNavierStokes.Space 3) (i : Fin 3) :
    fderiv ℝ (evalScalar3 a) x (EuclideanSpace.single i 1) = evalScalar3 (diffMode3 i a) x := by
  rw [evalScalar3_fderiv ha, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem evalScalar3_laplacian {a : ScalarMode3} (ha : RapidScalar3 a) (x : ClayNavierStokes.Space 3) :
    Δ (evalScalar3 a) x = ∑ i : Fin 3, evalScalar3 (diffMode3 i (diffMode3 i a)) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hD : Differentiable ℝ (fderiv ℝ (evalScalar3 a)) :=
    ((evalScalar3_contDiff ha).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have h1 : HasFDerivAt (fun y => fderiv ℝ (evalScalar3 a) y (EuclideanSpace.single i 1))
      ((fderiv ℝ (fderiv ℝ (evalScalar3 a)) x).flip (EuclideanSpace.single i 1)) x := by
    simpa using (hD x).hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)
  have h2 := h1.fderiv
  simp_rw [evalScalar3_fderiv_single ha] at h2
  rw [← evalScalar3_fderiv_single (ha.diff i), h2]
  simp [iteratedFDeriv_two_apply]

theorem fderiv_re_evalScalar3 {a : ScalarMode3} (ha : RapidScalar3 a) (x e : ClayNavierStokes.Space 3) :
    fderiv ℝ (fun y => (evalScalar3 a y).re) x e = (fderiv ℝ (evalScalar3 a) x e).re := by
  have h := ((evalScalar3_contDiff ha).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => (evalScalar3 a y).re) (Complex.reCLM.comp (fderiv ℝ (evalScalar3 a) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x h
  rw [h2.fderiv]
  rfl

/-! ### 3D vector fields -/

theorem evalMode3_apply (u : Mode3) (x : ClayNavierStokes.Space 3) (i : Fin 3) :
    evalMode3 u x i = (evalScalar3 (fun k => u k i) x).re := rfl

theorem evalMode3_contDiff {u : Mode3} (hu : ∀ i, RapidScalar3 fun k => u k i) :
    ContDiff ℝ ∞ (evalMode3 u) :=
  contDiff_euclidean.2 fun i => Complex.reCLM.contDiff.comp (evalScalar3_contDiff (hu i))

theorem evalMode3_fderiv {u : Mode3} (hu : ∀ i, RapidScalar3 fun k => u k i)
    (x e : ClayNavierStokes.Space 3) (i : Fin 3) :
    fderiv ℝ (evalMode3 u) x e i = (fderiv ℝ (evalScalar3 fun k => u k i) x e).re := by
  have h := ((evalMode3_contDiff hu).differentiable (by simp) x).hasFDerivAt
  rw [← fderiv_re_evalScalar3 (hu i)]
  have h2 : HasFDerivAt (fun y => evalMode3 u y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (evalMode3 u) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h
  change _ = fderiv ℝ (fun y => evalMode3 u y i) x e
  rw [h2.fderiv]
  rfl

theorem evalMode3_laplacian {u : Mode3} (hu : ∀ i, RapidScalar3 fun k => u k i)
    (x : ClayNavierStokes.Space 3) (i : Fin 3) :
    Δ (evalMode3 u) x i = (Δ (evalScalar3 fun k => u k i) x).re := by
  have h1 := ((evalMode3_contDiff hu).of_le (m := 2) (by simp)).contDiffAt (x := x)
  have h2 := ((evalScalar3_contDiff (hu i)).of_le (m := 2) (by simp)).contDiffAt (x := x)
  have e1 := h1.laplacian_CLM_comp_left (l := EuclideanSpace.proj (𝕜 := ℝ) i)
  have e2 := h2.laplacian_CLM_comp_left (l := Complex.reCLM)
  exact e1.symm.trans e2

theorem evalMode3_hasDerivWithinAt {T : ℝ} (hT : 0 < T) {u : ℝ → Mode3}
    (hu : ∀ i, SmoothModes3 T fun t k => u t k i) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : ClayNavierStokes.Space 3) :
    HasDerivWithinAt (fun τ => evalMode3 (u τ) x)
      (evalMode3 (fun k i => dtMode3 T (fun τ k => u τ k i) t k) x) (Icc 0 T) t := by
  have h : HasDerivWithinAt (fun τ => fun i => (evalScalar3 (fun k => u τ k i) x).re)
      (fun i => (evalScalar3 (dtMode3 T (fun τ k => u τ k i) t) x).re) (Icc 0 T) t :=
    hasDerivWithinAt_pi.2 fun i =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (evalScalar3_hasDerivWithinAt hT (hu i) ht x)
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t h

theorem gradient3_apply (f : ClayNavierStokes.Space 3 → ℝ) (x : ClayNavierStokes.Space 3) (i : Fin 3) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-! ### The 3D nonlinear term and explicit Fourier pressure -/

theorem summable_conv3_term {a b : ScalarMode3} (ha : RapidScalar3 a) (hb : RapidScalar3 b) (k : Freq3) :
    Summable fun m => a m * b (k - m) := by
  obtain ⟨M, hM⟩ := hb 0
  refine Summable.of_norm_bounded (ha.summable_coeff.norm.mul_right M) fun m => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hM (k - m)) (norm_nonneg _)

/-- The Fourier coefficients of `(u · ∇) u_j`, written as a sum of 3 convolutions. -/
noncomputable def convAdvect3 (u : Mode3) (j : Fin 3) : ScalarMode3 := fun k =>
  scalarConv3 (fun m => u m 0) (diffMode3 0 fun m => u m j) k +
    scalarConv3 (fun m => u m 1) (diffMode3 1 fun m => u m j) k +
    scalarConv3 (fun m => u m 2) (diffMode3 2 fun m => u m j) k

theorem advectMode3_eq_convAdvect3 {u : Mode3} (hu : ∀ i, RapidScalar3 fun k => u k i)
    (k : Freq3) (j : Fin 3) : advectMode3 u u k j = convAdvect3 u j k := by
  unfold advectMode3 convAdvect3 scalarConv3
  have s0 := summable_conv3_term (hu 0) ((hu j).diff 0) k
  have s1 := summable_conv3_term (hu 1) ((hu j).diff 1) k
  have s2 := summable_conv3_term (hu 2) ((hu j).diff 2) k
  rw [← s0.tsum_add s1, ← (s0.add s1).tsum_add s2, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [diffMode3, Pi.sub_apply]
  ring

theorem smoothModes3_diffMode3 {T : ℝ} (hT : 0 < T) {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a)
    (j : Fin 3) : SmoothModes3 T fun t => diffMode3 j (a t) := by
  refine ha.multiplier hT (c := fun k => 2 * Real.pi * Complex.I * (k j : ℂ)) (C := 2 * Real.pi) (n := 1) fun k => ?_
  have e : ‖2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)‖ = 2 * Real.pi * |(k j : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [e, pow_one]
  exact mul_le_mul_of_nonneg_left (abs_freq3_le k j) (by positivity)

theorem smoothModes3_convAdvect3 {T : ℝ} (hT : 0 < T) {u : ℝ → Mode3}
    (hu : ∀ i, SmoothModes3 T fun t k => u t k i) (j : Fin 3) :
    SmoothModes3 T fun t => convAdvect3 (u t) j :=
  (((hu 0).conv hT (smoothModes3_diffMode3 hT (hu j) 0)).add hT
    ((hu 1).conv hT (smoothModes3_diffMode3 hT (hu j) 1))).add hT
    ((hu 2).conv hT (smoothModes3_diffMode3 hT (hu j) 2))

/-- The Fourier multiplier producing the pressure from component `j` of the advection term. -/
noncomputable def pressureFactor3 (j : Fin 3) (k : Freq3) : ℂ :=
  Complex.I * (k j : ℂ) / (2 * Real.pi * (freqNormSq3 k : ℂ))

theorem norm_pressureFactor3_le (j : Fin 3) (k : Freq3) : ‖pressureFactor3 j k‖ ≤ 1 := by
  have h0 := freqNormSq3_nonneg k
  have h1 : |(k j : ℝ)| ≤ (k j : ℝ) ^ 2 := by
    have : |k j| ≤ k j ^ 2 := by
      rw [← sq_abs]
      rcases (abs_nonneg (k j)).eq_or_lt with h | h
      · rw [← h]; norm_num
      · nlinarith
    exact_mod_cast this
  have h2 : (k j : ℝ) ^ 2 ≤ freqNormSq3 k := by
    unfold freqNormSq3
    fin_cases j <;> simp <;> nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
  have e : ‖pressureFactor3 j k‖ = |(k j : ℝ)| / (2 * Real.pi * freqNormSq3 k) := by
    simp [pressureFactor3, abs_of_pos Real.pi_pos, abs_of_nonneg h0]
  rw [e]
  refine div_le_one_of_le₀ ?_ (by positivity)
  nlinarith [Real.pi_gt_three]

/-- Explicit 3D Fourier pressure coefficients `p̂(k) = i (k · advectMode3(u, u)(k)) / (2π |k|²)`. -/
noncomputable def pressureMode3 (u : Mode3) : ScalarMode3 := fun k =>
  pressureFactor3 0 k * convAdvect3 u 0 k +
    pressureFactor3 1 k * convAdvect3 u 1 k +
    pressureFactor3 2 k * convAdvect3 u 2 k

theorem smoothModes3_pressureMode3 {T : ℝ} (hT : 0 < T) {u : ℝ → Mode3}
    (hu : ∀ i, SmoothModes3 T fun t k => u t k i) :
    SmoothModes3 T fun t => pressureMode3 (u t) := by
  have h : ∀ j : Fin 3, SmoothModes3 T fun t k => pressureFactor3 j k * convAdvect3 (u t) j k := fun j =>
    (smoothModes3_convAdvect3 hT hu j).multiplier hT (C := 1) (n := 0) fun k => by
      simpa using norm_pressureFactor3_le j k
  exact ((h 0).add hT (h 1)).add hT (h 2)

/-- What the 3D Leray projection removes is exactly the gradient of the pressure. -/
theorem sub_lerayMode3 {u : Mode3} (hu : ∀ i, RapidScalar3 fun k => u k i) (k : Freq3) (i : Fin 3) :
    convAdvect3 u i k - lerayMode3 (advectMode3 u u) k i = -diffMode3 i (pressureMode3 u) k := by
  unfold lerayMode3 lerayAt3
  split_ifs with hk
  · subst hk
    simp [advectMode3_eq_convAdvect3 hu, diffMode3]
  · have h : (freqNormSq3 k : ℂ) ≠ 0 := by exact_mod_cast freqNormSq3_ne_zero hk
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [advectMode3_eq_convAdvect3 hu, diffMode3, pressureMode3, pressureFactor3]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

theorem rapidScalar3_dtMode3 {T : ℝ} {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a)
    {t : ℝ} (ht : t ∈ Icc 0 T) : RapidScalar3 (dtMode3 T a t) := by
  intro m
  obtain ⟨M, hM⟩ := ha.bound 1 m
  refine ⟨M, fun k => ?_⟩
  have := hM t ht k
  rwa [iteratedDerivWithin_one] at this

/-- The product `(u · ∇) u_j` of real 3D vector fields. -/
theorem evalScalar3_convAdvect3 {u : Mode3} (hu : ∀ i, RapidScalar3 fun k => u k i) (hr : IsRealMode3 u)
    (x : ClayNavierStokes.Space 3) (j : Fin 3) :
    (evalScalar3 (convAdvect3 u j) x).re = fderiv ℝ (evalMode3 u) x (evalMode3 u x) j := by
  have hreal : ∀ i : Fin 3, evalScalar3 (fun k => u k i) x = ((evalMode3 u x i : ℝ) : ℂ) := fun i =>
    Complex.ext rfl (evalScalar3_im_eq_zero (fun k => hr k i) x)
  have hs : ∀ l : Fin 3, HasSum (fun k => scalarConv3 (fun m => u m l) (diffMode3 l fun m => u m j) k * wave3 k x)
      (evalScalar3 (fun k => u k l) x * evalScalar3 (diffMode3 l fun m => u m j) x) := fun l => by
    rw [← evalScalar3_conv (hu l) ((hu j).diff l)]
    refine Summable.hasSum ?_
    have h := (((hu l).smoothModes3 1).conv zero_lt_one (((hu j).diff l).smoothModes3 1)).rapid
      (left_mem_Icc.2 zero_le_one)
    exact h.summable x
  have e : evalScalar3 (convAdvect3 u j) x = _ :=
    ((((hs 0).add (hs 1)).add (hs 2)).congr_fun fun k => by simp only [convAdvect3]; ring).tsum_eq
  rw [evalMode3_fderiv hu, evalScalar3_fderiv (hu j), Fin.sum_univ_three, e, hreal 0, hreal 1, hreal 2]

/-- The 3D Navier–Stokes equation as an identity of complex Fourier series. -/
theorem evalScalar3_equation {nu T : ℝ} (hT : 0 < T) {u : ℝ → Mode3}
    (hu : ∀ i, SmoothModes3 T fun t k => u t k i) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hode : ∀ k : Freq3, ∀ i : Fin 3, HasDerivWithinAt (fun τ => u τ k i)
      ((nu : ℂ) * laplacianMode3 (u t) k i - lerayMode3 (advectMode3 (u t) (u t)) k i) (Icc 0 T) t)
    (x : ClayNavierStokes.Space 3) (i : Fin 3) :
    evalScalar3 (dtMode3 T (fun τ k => u τ k i) t) x + evalScalar3 (convAdvect3 (u t) i) x =
      nu * Δ (evalScalar3 fun k => u t k i) x - evalScalar3 (diffMode3 i (pressureMode3 (u t))) x := by
  have hR : ∀ i, RapidScalar3 fun k => u t k i := fun i => (hu i).rapid ht
  have h1 := (evalScalar3_hasSum (rapidScalar3_dtMode3 (hu i) ht) x).add
    (evalScalar3_hasSum ((smoothModes3_convAdvect3 hT hu i).rapid ht) x)
  have h2 := (((((evalScalar3_hasSum (((hR i).diff 0).diff 0) x).add
    (evalScalar3_hasSum (((hR i).diff 1).diff 1) x)).add
    (evalScalar3_hasSum (((hR i).diff 2).diff 2) x)).mul_left (nu : ℂ)).sub
    (evalScalar3_hasSum (((smoothModes3_pressureMode3 hT hu).rapid ht).diff i) x))
  rw [evalScalar3_laplacian (hR i), Fin.sum_univ_three]
  refine h1.unique ?_
  convert h2 using 2 with k
  have hd : dtMode3 T (fun τ k => u τ k i) t k = _ := (hode k i).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hl := sub_lerayMode3 hR k i
  rw [hd]
  generalize diffMode3 i (pressureMode3 (u t)) k = P at hl ⊢
  simp only [laplacianMode3, diffMode3, freqNormSq3]
  push_cast
  linear_combination wave3 k x * hl +
    (-(nu : ℂ) * (2 * Real.pi) ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * u t k i * wave3 k x) *
      (Complex.I_sq)

theorem divergence_evalMode3 {u : Mode3} (hu : ∀ i, RapidScalar3 fun k => u k i) (hd : IsDivFreeMode3 u)
    (x : ClayNavierStokes.Space 3) : ClayNavierStokes.divergence (evalMode3 u) x = 0 := by
  have e : ClayNavierStokes.divergence (evalMode3 u) x =
      ∑ i : Fin 3, fderiv ℝ (evalMode3 u) x (EuclideanSpace.single i 1) i := by
    unfold ClayNavierStokes.divergence
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp [EuclideanSpace.inner_single_left]
  have h := ((evalScalar3_hasSum ((hu 0).diff 0) x).add (evalScalar3_hasSum ((hu 1).diff 1) x)).add
    (evalScalar3_hasSum ((hu 2).diff 2) x)
  have h0 : evalScalar3 (diffMode3 0 fun k => u k 0) x + evalScalar3 (diffMode3 1 fun k => u k 1) x +
      evalScalar3 (diffMode3 2 fun k => u k 2) x = 0 := by
    refine h.unique ?_
    convert hasSum_zero with k
    simp only [diffMode3]
    linear_combination (2 * Real.pi * Complex.I * wave3 k x) * hd k
  rw [e, Fin.sum_univ_three, evalMode3_fderiv hu, evalMode3_fderiv hu, evalMode3_fderiv hu,
    evalScalar3_fderiv_single (hu 0), evalScalar3_fderiv_single (hu 1), evalScalar3_fderiv_single (hu 2),
    ← Complex.add_re, ← Complex.add_re, h0, Complex.zero_re]

theorem contDiffOn_re_evalScalar3 {T : ℝ} (hT : 0 < T) {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a) :
    ContDiffOn ℝ ∞ (fun p : ClayNavierStokes.Space 3 × ℝ => (evalScalar3 (a p.2) p.1).re)
      (univ ×ˢ Icc 0 T) :=
  Complex.reCLM.contDiff.comp_contDiffOn (evalScalar3_contDiffOn hT ha)

theorem contDiffOn_evalMode3 {T : ℝ} (hT : 0 < T) {u : ℝ → Mode3}
    (hu : ∀ i, SmoothModes3 T fun t k => u t k i) :
    ContDiffOn ℝ ∞ (fun p : ClayNavierStokes.Space 3 × ℝ => evalMode3 (u p.2) p.1)
      (univ ×ˢ Icc 0 T) := by
  refine contDiffOn_euclidean.2 fun i => ?_
  have h := contDiffOn_re_evalScalar3 hT (hu i)
  simp only [evalMode3_apply]
  exact h

theorem evalMode3_periodic (u : Mode3) : ClayNavierStokes.IsOnePeriodic (evalMode3 u) := by
  intro x i
  ext j
  rw [evalMode3_apply, evalMode3_apply, evalScalar3_periodic (fun k => u k j) x i]

/-- **M11** without a condition on `nu`: rapidly decaying modes that solve the equations give a smooth solution. -/
theorem reconstruct_solution3 {nu T : ℝ} (hT : 0 < T)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {m₀ : Mode3} (hm₀ : ∀ x, evalMode3 m₀ x = u₀ x)
    {vHat : ℝ → Mode3}
    (hv_reg : ∀ t ∈ Icc 0 T, RapidDecay3 (vHat t) ∧ IsRealMode3 (vHat t) ∧ IsDivFreeMode3 (vHat t))
    (hv_init : vHat 0 = m₀)
    (hv_smooth : ∀ k i, ContDiffOn ℝ ∞ (fun τ => vHat τ k i) (Icc 0 T))
    (hv_dt : ∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Icc 0 T) t) ∧
      sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Icc 0 T) t) ≤ M)
    (hv_ode : ∀ t ∈ Icc 0 T, ∀ k : Freq3, ∀ i : Fin 3,
      HasDerivWithinAt (fun τ => vHat τ k i)
        ((nu : ℂ) * laplacianMode3 (vHat t) k i - lerayMode3 (advectMode3 (vHat t) (vHat t)) k i)
        (Icc 0 T) t) :
    ∃ v p, LocalNavierStokesPeriodic nu T u₀ v p := by
  have hV : ∀ i, SmoothModes3 T fun t k => vHat t k i := smoothModes3_of_sobolev hv_smooth hv_dt
  have hR : ∀ t ∈ Icc 0 T, ∀ i, RapidScalar3 fun k => vHat t k i := fun t ht i => (hV i).rapid ht
  have hP := smoothModes3_pressureMode3 hT hV
  refine ⟨fun x t => evalMode3 (vHat t) x, fun x t => (evalScalar3 (pressureMode3 (vHat t)) x).re,
    ⟨fun x t ht => ?_, fun x t ht => divergence_evalMode3 (hR t ht) (hv_reg t ht).2.2 x, fun x => ?_,
      ?_, ?_, fun t _ x i => ?_, fun t _ x i => ?_⟩⟩
  · rw [(evalMode3_hasDerivWithinAt hT hV ht x).derivWithin (uniqueDiffOn_Icc hT t ht)]
    ext i
    have h := congrArg Complex.re (evalScalar3_equation hT hV ht (hv_ode t ht) x i)
    rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
      evalScalar3_convAdvect3 (hR t ht) (hv_reg t ht).2.1,
      ← evalMode3_laplacian (hR t ht), ← evalScalar3_fderiv_single (hP.rapid ht),
      ← fderiv_re_evalScalar3 (hP.rapid ht), ← gradient3_apply] at h
    change (evalScalar3 (dtMode3 T (fun τ k => vHat τ k i) t) x).re +
      fderiv ℝ (evalMode3 (vHat t)) x (evalMode3 (vHat t) x) i =
        nu * Δ (evalMode3 (vHat t)) x i -
        gradient (fun y => (evalScalar3 (pressureMode3 (vHat t)) y).re) x i
    exact h
  · change evalMode3 (vHat 0) x = u₀ x
    rw [hv_init, hm₀]
  · exact (contDiffOn_evalMode3 hT hV).congr fun _ _ => rfl
  · exact (contDiffOn_re_evalScalar3 hT hP).congr fun _ _ => rfl
  · exact evalMode3_periodic (vHat t) x i
  · exact congrArg Complex.re (evalScalar3_periodic (pressureMode3 (vHat t)) x i)

/-- **M11:** Reconstruct smooth 1-periodic 3D velocity and pressure on `ℝ³ × [0, T]` from limit modes. -/
theorem reconstruct_local_solution3 {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {m₀ : Mode3} (hm₀ : ∀ x, evalMode3 m₀ x = u₀ x)
    {vHat : ℝ → Mode3}
    (hv_reg : ∀ t ∈ Icc 0 T, RapidDecay3 (vHat t) ∧ IsRealMode3 (vHat t) ∧ IsDivFreeMode3 (vHat t))
    (hv_init : vHat 0 = m₀)
    (hv_smooth : ∀ k i, ContDiffOn ℝ ∞ (fun τ => vHat τ k i) (Icc 0 T))
    (hv_dt : ∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Icc 0 T) t) ∧
      sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Icc 0 T) t) ≤ M)
    (hv_ode : ∀ t ∈ Icc 0 T, ∀ k : Freq3, ∀ i : Fin 3,
      HasDerivWithinAt (fun τ => vHat τ k i)
        ((nu : ℂ) * laplacianMode3 (vHat t) k i - lerayMode3 (advectMode3 (vHat t) (vHat t)) k i)
        (Icc 0 T) t) :
    ∃ v p, LocalNavierStokesPeriodic nu T u₀ v p :=
  have _ := hnu
  reconstruct_solution3 hT hm₀ hv_reg hv_init hv_smooth hv_dt hv_ode

end LeanBoard.NS3D
