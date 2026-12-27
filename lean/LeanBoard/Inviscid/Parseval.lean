import LeanBoard.NS3D.InitialH1
import LeanBoard.NS3D.Reconstruct

/-!
# `V4`: Parseval for a flow in space given by its Fourier modes

The Fourier coefficients of a rapidly converging series are its modes, so the square mean over one period is the sum of
the squares of the modes. Plan: `plan/ns-after-bkm.md`.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D LeanBoard.NS3D.FourierBridge3
open scoped ContDiff

namespace LeanBoard.Inviscid

/-! ### Rapid decay -/

theorem rapidScalar_of_rapidDecay {w : Mode3} (hw : RapidDecay3 w) (i : Fin 3) : RapidScalar3 fun k => w k i := fun m =>
  ⟨_, fun k => weight3_mul_norm_le_sqrt (hw (2 * m)) le_rfl k i⟩

private lemma vecNormSq3_sub_le (a b : Fin 3 → ℂ) : vecNormSq3 (a - b) ≤ 2 * (vecNormSq3 a + vecNormSq3 b) := by
  have h : ∀ i, ‖(a - b) i‖ ^ 2 ≤ 2 * (‖a i‖ ^ 2 + ‖b i‖ ^ 2) := fun i => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a i) (b i)) 2).trans ?_
    nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]
  unfold vecNormSq3
  linarith [h 0, h 1, h 2]

/-- The Sobolev norm of a difference. -/
theorem sobolev_sub {s : ℝ} {u w : Mode3} (hu : MemH3 s u) (hw : MemH3 s w) :
    MemH3 s (u - w) ∧ sobolevNormSq3 s (u - w) ≤ 2 * (sobolevNormSq3 s u + sobolevNormSq3 s w) := by
  have hle : ∀ k, sobolevWeight3 k ^ s * vecNormSq3 ((u - w) k) ≤
      2 * (sobolevWeight3 k ^ s * vecNormSq3 (u k) + sobolevWeight3 k ^ s * vecNormSq3 (w k)) := fun k => by
    refine (mul_le_mul_of_nonneg_left (vecNormSq3_sub_le (u k) (w k))
      (Real.rpow_nonneg (sobolevWeight3_pos k).le s)).trans_eq ?_
    ring
  have hs := (hu.add hw).mul_left 2
  have hm : MemH3 s (u - w) := .of_nonneg_of_le (sobolev_term3_nonneg s _) hle hs
  refine ⟨hm, (hm.tsum_le_tsum hle hs).trans_eq ?_⟩
  rw [tsum_mul_left, Summable.tsum_add hu hw]
  rfl

theorem rapidDecay_sub {u w : Mode3} (hu : RapidDecay3 u) (hw : RapidDecay3 w) : RapidDecay3 (u - w) := fun m =>
  (sobolev_sub (hu m) (hw m)).1

/-! ### The Fourier coefficients of a series -/

private lemma wave_contDiff (m : Freq3) : ContDiff ℝ ∞ (wave3 m) := by
  have h : ∀ i, ContDiff ℝ ∞ fun x : Space 3 => ((x i : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  unfold wave3
  exact (contDiff_const.mul (((contDiff_const.mul (h 0)).add (contDiff_const.mul (h 1))).add
    (contDiff_const.mul (h 2)))).cexp

private lemma wave_periodic (m : Freq3) : IsOnePeriodic (wave3 m) := by
  have e : evalScalar3 (Pi.single m 1) = wave3 m := funext fun x => by
    rw [evalScalar3, tsum_eq_single m fun k hk => by simp [hk]]
    simp
  exact e ▸ evalScalar3_periodic _

private lemma coeff_const_mul (c : ℂ) (g : Space 3 → ℂ) (k : Freq3) :
    fourierCoeff3D (fun x => c * g x) k = c * fourierCoeff3D g k := by
  unfold fourierCoeff3D
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z => by ring)

/-- The waves are orthonormal. -/
private lemma coeff_wave (m k : Freq3) : fourierCoeff3D (wave3 m) k = if k = m then 1 else 0 := by
  split_ifs with h
  · subst h
    have e : ∀ z : ℝ × (ℝ × ℝ), Complex.exp (-2 * Real.pi * Complex.I *
        ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ))) * wave3 k (pt3 z) = 1 :=
        fun z => by
      rw [wave3, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      simp only [pt3_apply_zero, pt3_apply_one, pt3_apply_two]
      ring
    unfold fourierCoeff3D
    simp only [e]
    rw [integral_const, Measure.real, unitMeas3, ← univ_prod_univ, ← univ_prod_univ, Measure.prod_prod,
      Measure.prod_prod, unitMeasIoc_univ]
    simp
  · obtain ⟨j, hj⟩ : ∃ j, k j ≠ m j := by
      by_contra! hc
      exact h (funext hc)
    have h1 : fourierCoeff3D (partialDeriv3 j (wave3 m)) k =
        (2 * Real.pi * Complex.I * (k j : ℂ)) * fourierCoeff3D (wave3 m) k := by
      fin_cases j
      exacts [fourierCoeff3D_partialDeriv3_0 (wave_contDiff m) (wave_periodic m) k,
        fourierCoeff3D_partialDeriv3_1 (wave_contDiff m) (wave_periodic m) k,
        fourierCoeff3D_partialDeriv3_2 (wave_contDiff m) (wave_periodic m) k]
    have h2 : partialDeriv3 j (wave3 m) = fun x => (2 * Real.pi * Complex.I * (m j : ℂ)) * wave3 m x :=
        funext fun x => by
      rw [partialDeriv3, (hasFDerivAt_wave3 m x).fderiv]
      simp [Pi.single_apply]
    rw [h2, coeff_const_mul] at h1
    have h3 : (2 * Real.pi * Complex.I) * ((k j : ℂ) - m j) * fourierCoeff3D (wave3 m) k = 0 := by
      linear_combination -h1
    refine (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (by simp [Real.pi_ne_zero]) (sub_ne_zero.2 ?_))
    exact_mod_cast hj

/-- The Fourier coefficients of a rapidly converging series are its modes. -/
theorem fourierCoeff3D_evalScalar3 {a : ScalarMode3} (ha : RapidScalar3 a) (k : Freq3) :
    fourierCoeff3D (evalScalar3 a) k = a k := by
  let e : ℝ × (ℝ × ℝ) → ℂ := fun z => Complex.exp (-2 * Real.pi * Complex.I *
    ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ)))
  have he : Continuous e := by fun_prop
  have hen : ∀ z, ‖e z‖ = 1 := fun z => by
    have : e z = Complex.exp (((-2 * Real.pi * (k 0 * z.1 + k 1 * z.2.1 + k 2 * z.2.2) : ℝ) : ℂ) * Complex.I) := by
      simp only [e]
      congr 1
      push_cast
      ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  let G : Freq3 → ℝ × (ℝ × ℝ) → ℂ := fun m z => a m * (e z * wave3 m (pt3 z))
  have hG : ∀ m, Integrable (G m) unitMeas3 := fun m =>
    integrable_cube_Ioc (continuous_const.mul (he.mul ((wave_contDiff m).continuous.comp continuous_pt3)))
  have hn : ∀ m z, ‖G m z‖ = ‖a m‖ := fun m z => by simp only [G, norm_mul, hen, norm_wave3, mul_one]
  have h := hasSum_integral_of_summable_integral_norm hG (by
    simp only [hn, integral_const, smul_eq_mul]
    exact ha.summable_coeff.norm.mul_left _)
  have h1 : ∫ z, ∑' m, G m z ∂unitMeas3 = fourierCoeff3D (evalScalar3 a) k := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    change _ = e z * ∑' m, a m * wave3 m (pt3 z)
    rw [← tsum_mul_left]
    exact tsum_congr fun m => by simp only [G]; ring
  have h2 : ∀ m, ∫ z, G m z ∂unitMeas3 = if m = k then a k else 0 := fun m => by
    have : ∫ z, G m z ∂unitMeas3 = a m * fourierCoeff3D (wave3 m) k := integral_const_mul _ _
    rw [this, coeff_wave]
    by_cases hm : m = k
    · simp [hm]
    · simp [hm, Ne.symm hm]
  rw [h1] at h
  simp only [h2] at h
  exact h.unique (hasSum_ite_eq k (a k))

/-- **V4.** Parseval `L²` identity for rapid-decay real 3D modes. -/
theorem parseval_mode3_L2 {w : Mode3} (hw : RapidDecay3 w) (hwR : IsRealMode3 w) :
    sobolevNormSq3 0 w = ∫ x in box 3, ‖evalMode3 w x‖ ^ 2 := by
  have hs := rapidScalar_of_rapidDecay hw
  have hc := fun i => (evalScalar3_contDiff (hs i)).continuous
  have hP : ∀ i, HasSum (fun k => ‖w k i‖ ^ 2) (∫ x in box 3, ‖evalScalar3 (fun k => w k i) x‖ ^ 2) := fun i => by
    have h := hasSum_sq_fourierCoeff3D (hc i) (evalScalar3_periodic _)
    simpa only [fourierCoeff3D_evalScalar3 (hs i)] using h
  have hn : ∀ x, ‖evalMode3 w x‖ ^ 2 = ‖evalScalar3 (fun k => w k 0) x‖ ^ 2 + ‖evalScalar3 (fun k => w k 1) x‖ ^ 2 +
      ‖evalScalar3 (fun k => w k 2) x‖ ^ 2 := fun x => by
    have h : ∀ i, ‖evalMode3 w x i‖ ^ 2 = ‖evalScalar3 (fun k => w k i) x‖ ^ 2 := fun i => by
      have h0 := evalScalar3_im_eq_zero (a := fun k => w k i) (fun k => hwR k i) x
      rw [evalMode3_apply, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply, h0]
      ring
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h, h, h]
  have hi : ∀ i, IntegrableOn (fun x => ‖evalScalar3 (fun k => w k i) x‖ ^ 2) (box 3) := fun i =>
    integrableOn_box ((hc i).norm.pow 2)
  have h01 : IntegrableOn (fun x => ‖evalScalar3 (fun k => w k 0) x‖ ^ 2 + ‖evalScalar3 (fun k => w k 1) x‖ ^ 2)
    (box 3) := (hi 0).add (hi 1)
  simp only [hn]
  rw [integral_add h01 (hi 2), integral_add (hi 0) (hi 1), ← (((hP 0).add (hP 1)).add (hP 2)).tsum_eq]
  exact tsum_congr fun k => by rw [Real.rpow_zero, one_mul, vecNormSq3]

end LeanBoard.Inviscid
