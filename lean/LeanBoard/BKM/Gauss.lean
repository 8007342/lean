import LeanBoard.BKM.Calculus

/-!
# Gaussian means of a function on `ℝⁿ`

The mean of `f` around `x` at the scale `r` is `∫ f(x + r z) dγ(z)` with the standard Gaussian measure `γ`. One
integration by parts moves a derivative from `f` to the density, where it costs a factor `z / r`. First part
of `K1` in `plan/bkm.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes
open scoped ContDiff

namespace LeanBoard.BKM

variable {n : ℕ}

/-! ### The measure -/

private noncomputable def bell (b : ℝ) (z : Space n) : ℝ := Real.exp (-b * ‖z‖ ^ 2)

private lemma bell_integral_pos {b : ℝ} (hb : 0 < b) : 0 < ∫ z : Space n, bell b z := by
  unfold bell
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have := Real.pi_pos
  positivity

private lemma bell_integrable {b : ℝ} (hb : 0 < b) : Integrable (bell b : Space n → ℝ) :=
  Integrable.of_integral_ne_zero (bell_integral_pos hb).ne'

/-- The density of the standard Gaussian measure. -/
private noncomputable def dens (z : Space n) : ℝ := (∫ y : Space n, bell (1 / 2) y)⁻¹ * bell (1 / 2) z

private lemma dens_pos (z : Space n) : 0 < dens z :=
  mul_pos (inv_pos.2 (bell_integral_pos (by norm_num))) (Real.exp_pos _)

private lemma dens_continuous : Continuous (dens : Space n → ℝ) := by
  unfold dens bell
  fun_prop

private lemma dens_integrable : Integrable (dens : Space n → ℝ) := (bell_integrable (by norm_num)).const_mul _

private lemma dens_integral : ∫ z : Space n, dens z = 1 := by
  unfold dens
  rw [integral_const_mul, inv_mul_cancel₀ (bell_integral_pos (by norm_num)).ne']

/-- The standard Gaussian measure on `ℝⁿ`. -/
noncomputable def gauss (n : ℕ) : Measure (Space n) := volume.withDensity fun z => ENNReal.ofReal (dens z)

instance : IsProbabilityMeasure (gauss n) := ⟨by
  rw [gauss, withDensity_apply _ .univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal dens_integrable (.of_forall fun z => (dens_pos z).le), dens_integral,
    ENNReal.ofReal_one]⟩

private lemma integrable_gauss {h : Space n → ℝ} : Integrable h (gauss n) ↔ Integrable fun z => dens z * h z := by
  rw [gauss, integrable_withDensity_iff_integrable_smul₀' (by have := dens_continuous (n := n); fun_prop)
    (.of_forall fun z => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (dens_pos _).le, smul_eq_mul]

private lemma integral_gauss (h : Space n → ℝ) : ∫ z, h z ∂(gauss n) = ∫ z, dens z * h z := by
  have hm : Measurable fun z : Space n => (dens z).toNNReal := dens_continuous.measurable.real_toNNReal
  refine (integral_withDensity_eq_integral_smul hm h).trans ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  change (((dens z).toNNReal : NNReal) : ℝ) * h z = _
  rw [Real.coe_toNNReal _ (dens_pos z).le]

lemma gauss_quad : Integrable (fun z : Space n => 1 + ‖z‖ ^ 2) (gauss n) := by
  rw [integrable_gauss]
  have hc := dens_continuous (n := n)
  refine ((bell_integrable (n := n) (b := 1 / 4) (by norm_num)).const_mul
    ((∫ y : Space n, bell (1 / 2) y)⁻¹ * 4)).mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (dens_pos z).le (by positivity)), dens, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (bell_integral_pos (by norm_num))).le
  have h1 : 1 + ‖z‖ ^ 2 ≤ 4 * Real.exp (1 / 4 * ‖z‖ ^ 2) := by
    have := Real.add_one_le_exp (1 / 4 * ‖z‖ ^ 2)
    linarith
  calc bell (1 / 2) z * (1 + ‖z‖ ^ 2) ≤ bell (1 / 2) z * (4 * Real.exp (1 / 4 * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 4 * (Real.exp (-(1 / 2) * ‖z‖ ^ 2) * Real.exp (1 / 4 * ‖z‖ ^ 2)) := by unfold bell; ring
    _ = 4 * bell (1 / 4) z := by
        rw [← Real.exp_add, bell]
        congr 2
        ring

lemma gauss_int {H : Space n → ℝ} (hc : Continuous H) {A : ℝ} (hA : ∀ z, |H z| ≤ A * (1 + ‖z‖ ^ 2)) :
    Integrable H (gauss n) :=
  (gauss_quad.const_mul A).mono' hc.aestronglyMeasurable (.of_forall hA)

lemma abs_coord_le (z : Space n) (l : Fin n) : |z l| ≤ ‖z‖ := PiLp.norm_apply_le z l

private lemma dens_deriv (z : Space n) (l : Fin n) : HasFDerivAt (dens : Space n → ℝ) (fderiv ℝ dens z) z ∧
    fderiv ℝ dens z (EuclideanSpace.single l 1) = -(z l * dens z) := by
  have h1 := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (∫ y : Space n, bell (1 / 2) y)⁻¹
  have h2 : HasFDerivAt (dens : Space n → ℝ) _ z := h1
  refine ⟨h2.differentiableAt.hasFDerivAt, ?_⟩
  rw [h2.fderiv]
  simp [dens, bell, EuclideanSpace.inner_single_right]
  ring

/-- `∫ zₗ H = ∫ ∂ₗH` for the Gaussian measure. -/
lemma stein {l : Fin n} {H : Space n → ℝ} (hH : Differentiable ℝ H) (hc : Continuous (D l H)) {A : ℝ}
    (hA : ∀ z, |H z| ≤ A * (1 + ‖z‖)) (hA' : ∀ z, |D l H z| ≤ A * (1 + ‖z‖)) :
    ∫ z, z l * H z ∂(gauss n) = ∫ z, D l H z ∂(gauss n) := by
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  have hHc := hH.continuous
  have q : ∀ z : Space n, 1 + ‖z‖ ≤ 2 * (1 + ‖z‖ ^ 2) := fun z => by nlinarith [sq_nonneg (‖z‖ - 1)]
  have i0 : Integrable H (gauss n) := gauss_int hHc (A := A * 2) fun z => (hA z).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (q z) hA0)
  have i1 : Integrable (D l H) (gauss n) := gauss_int hc (A := A * 2) fun z => (hA' z).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (q z) hA0)
  have i2 : Integrable (fun z => z l * H z) (gauss n) := by
    refine gauss_int (by fun_prop) (A := A * 2) fun z => ?_
    rw [abs_mul]
    refine (mul_le_mul (abs_coord_le z l) (hA z) (abs_nonneg _) (norm_nonneg _)).trans ?_
    have : ‖z‖ * (1 + ‖z‖) ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (‖z‖ - 1)]
    calc ‖z‖ * (A * (1 + ‖z‖)) = A * (‖z‖ * (1 + ‖z‖)) := by ring
      _ ≤ A * (2 * (1 + ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left this hA0
      _ = _ := by ring
  rw [integrable_gauss] at i0 i1 i2
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Space n))) (f := H)
    (g := dens) (v := EuclideanSpace.single l 1) (i1.congr (.of_forall fun z => mul_comm _ _))
    (i2.neg.congr (.of_forall fun z => by simp only [Pi.neg_apply, (dens_deriv z l).2]; ring))
    (i0.congr (.of_forall fun z => mul_comm _ _)) (fun z _ => hH z) fun z _ => (dens_deriv z l).1.differentiableAt
  rw [integral_gauss, integral_gauss]
  calc ∫ z, dens z * (z l * H z) = -∫ z, H z * fderiv ℝ dens z (EuclideanSpace.single l 1) := by
        rw [← integral_neg]
        exact integral_congr_ae (.of_forall fun z => by simp only [(dens_deriv z l).2]; ring)
    _ = ∫ z, fderiv ℝ H z (EuclideanSpace.single l 1) * dens z := by rw [key, neg_neg]
    _ = _ := integral_congr_ae (.of_forall fun z => mul_comm _ _)

private lemma D_coord (j l : Fin n) (z : Space n) : D l (fun z : Space n => z j) z = if j = l then 1 else 0 := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) j : Space n →L[ℝ] ℝ).hasFDerivAt (x := z)).fderiv
  refine (congrArg (fun A => A (EuclideanSpace.single l 1)) h : D l (fun z : Space n => z j) z = _).trans ?_
  simp [Pi.single_apply]

lemma gauss_coord_sq (l : Fin n) : Integrable (fun z : Space n => z l ^ 2) (gauss n) ∧ ∫ z, z l ^ 2 ∂(gauss n) = 1 := by
  refine ⟨gauss_int (by fun_prop) (A := 1) fun z => ?_, ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _), one_mul, ← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le z l) 2
    linarith
  · have e : D l (fun z : Space n => z l) = fun _ => 1 := funext fun z => by simp [D_coord]
    have h := stein (l := l) (H := fun z : Space n => z l) (A := 1) (by fun_prop) (by rw [e]; exact continuous_const)
      (fun z => by have := abs_coord_le z l; linarith) fun z => by rw [e]; simp
    rw [e] at h
    simpa [sq] using h

/-! ### Means -/

/-- The mean of `f` around `x` at the scale `r`. -/
noncomputable def mean (f : Space n → ℝ) (x : Space n) (r : ℝ) : ℝ := ∫ z, f (x + r • z) ∂(gauss n)

private lemma D_scaled {g : Space n → ℝ} (hg : ContDiff ℝ ∞ g) (x : Space n) (r : ℝ) (l : Fin n) (z : Space n) :
    D l (fun z => g (x + r • z)) z = r * D l g (x + r • z) := by
  have h1 : HasFDerivAt (fun z : Space n => x + r • z) (r • ContinuousLinearMap.id ℝ (Space n)) z :=
    ((hasFDerivAt_id z).const_smul r).const_add x
  have h := (HasFDerivAt.comp z (hg.differentiable (by simp) (x + r • z)).hasFDerivAt h1).fderiv
  refine (congrArg (fun A => A (EuclideanSpace.single l 1)) h : D l (fun z => g (x + r • z)) z = _).trans ?_
  simp [D]

/-- `∫ zₗ g(x + r z) = r ∫ (∂ₗg)(x + r z)`. -/
lemma mean_D {g : Space n → ℝ} (hg : ContDiff ℝ ∞ g) (l : Fin n) {A : ℝ} (hA : ∀ y, |g y| ≤ A)
    (hA' : ∀ y, |D l g y| ≤ A) (x : Space n) (r : ℝ) :
    ∫ z, z l * g (x + r • z) ∂(gauss n) = r * mean (D l g) x r := by
  have hA0 := (abs_nonneg _).trans (hA 0)
  have hgd := hg.differentiable (by simp)
  have hpc := (D_contDiff hg l).continuous
  have e : D l (fun z => g (x + r • z)) = fun z => r * D l g (x + r • z) := funext fun z => D_scaled hg x r l z
  rw [mean, ← integral_const_mul, stein (l := l) (H := fun z => g (x + r • z)) (A := A * (1 + |r|)) (by fun_prop)
    (by rw [e]; fun_prop) (fun z => ?_) fun z => ?_, e]
  · calc |g (x + r • z)| ≤ A := hA _
      _ ≤ A * (1 + |r|) := le_mul_of_one_le_right hA0 (by linarith [abs_nonneg r])
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg z])
  · rw [e, abs_mul]
    calc |r| * |D l g (x + r • z)| ≤ (1 + |r|) * A :=
          mul_le_mul (by linarith) (hA' _) (abs_nonneg _) (by positivity)
      _ = A * (1 + |r|) := mul_comm _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg z])

/-- `|∫ zⱼ g(x + r z)| ≤ max |g|`. -/
lemma abs_coord_mean_le {g : Space n → ℝ} {A : ℝ} (hA : ∀ y, |g y| ≤ A) (j : Fin n) (x : Space n) (r : ℝ) :
    |∫ z, z j * g (x + r • z) ∂(gauss n)| ≤ A := by
  have hA0 := (abs_nonneg _).trans (hA 0)
  have hb : ∀ z : Space n, ‖z j * g (x + r • z)‖ ≤ A * ((1 + z j ^ 2) / 2) := fun z => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    refine mul_le_mul (hA _) ?_ (abs_nonneg _) hA0
    nlinarith [sq_abs (z j), sq_nonneg (|z j| - 1)]
  obtain ⟨i1, i2⟩ := gauss_coord_sq j
  have h := norm_integral_le_of_norm_le (show Integrable (fun z : Space n => A * ((1 + z j ^ 2) / 2)) (gauss n) from
    (((integrable_const 1).add i1).div_const 2).const_mul A) (.of_forall hb)
  refine h.trans_eq ?_
  rw [integral_const_mul, integral_div, integral_add (integrable_const 1) i1, i2]
  simp

/-- `|r ∫ zⱼ (∂ₗw)(x + r z)| ≤ 2 max |w|`: the second integration by parts. -/
lemma abs_coord_mean_D_le {w : Space n → ℝ} (hw : ContDiff ℝ ∞ w) {W G : ℝ} (hW : ∀ y, |w y| ≤ W) (j l : Fin n)
    (hG : ∀ y, |D l w y| ≤ G) (x : Space n) (r : ℝ) : |r * ∫ z, z j * D l w (x + r • z) ∂(gauss n)| ≤ 2 * W := by
  have hW0 := (abs_nonneg _).trans (hW 0)
  have hG0 := (abs_nonneg _).trans (hG 0)
  have hwd := hw.differentiable (by simp)
  have hwc := hw.continuous
  have hpc := (D_contDiff hw l).continuous
  let e : ℝ := if j = l then 1 else 0
  have he : |e| ≤ 1 := by simp only [e]; split_ifs <;> simp
  have hD : D l (fun z : Space n => z j * w (x + r • z)) = fun z => e * w (x + r • z) + z j * (r * D l w (x + r • z)) :=
    funext fun z => by
      have h1 : DifferentiableAt ℝ (fun z : Space n => z j) z := by fun_prop
      have h2 : DifferentiableAt ℝ (fun z : Space n => w (x + r • z)) z := by fun_prop
      have h3 := congrArg (fun A => A (EuclideanSpace.single l 1)) (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
      refine (h3 : D l (fun z : Space n => z j * w (x + r • z)) z = _).trans ?_
      have h4 := D_coord j l z
      have h5 := D_scaled hw x r l z
      simp only [D] at h4 h5
      change z j * fderiv ℝ (fun z => w (x + r • z)) z (EuclideanSpace.single l 1) +
        w (x + r • z) * fderiv ℝ (fun z : Space n => z j) z (EuclideanSpace.single l 1) = _
      rw [h4, h5]
      simp only [e, D]
      ring
  have key := stein (l := l) (A := W + |r| * G) (H := fun z : Space n => z j * w (x + r • z)) (by fun_prop)
    (by rw [hD]; fun_prop)
    (fun z => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul ((hW _).trans (le_add_of_nonneg_right (by positivity)))
        ((abs_coord_le z j).trans (by linarith)) (abs_nonneg _) (by positivity))
    fun z => by
      rw [hD]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have a1 : |e| * |w (x + r • z)| ≤ W * (1 + ‖z‖) :=
        (mul_le_mul he (hW _) (abs_nonneg _) zero_le_one).trans (by nlinarith [norm_nonneg z])
      have a2 : |z j| * (|r| * |D l w (x + r • z)|) ≤ (1 + ‖z‖) * (|r| * G) :=
        mul_le_mul ((abs_coord_le z j).trans (by linarith)) (mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _))
          (by positivity) (by positivity)
      linarith
  have i1 : Integrable (fun z => e * w (x + r • z)) (gauss n) := gauss_int (by fun_prop) (A := W) fun z => by
    rw [abs_mul]
    refine (mul_le_mul he (hW _) (abs_nonneg _) zero_le_one).trans ?_
    nlinarith [sq_nonneg ‖z‖]
  have i2 : Integrable (fun z : Space n => z j * (r * D l w (x + r • z))) (gauss n) :=
    gauss_int (by fun_prop) (A := |r| * G) fun z => by
      rw [abs_mul, abs_mul, mul_comm]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)) ((abs_coord_le z j).trans ?_)
        (abs_nonneg _) (by positivity)
      nlinarith [sq_nonneg (‖z‖ - 1)]
  rw [hD, integral_add i1 i2] at key
  have e1 : ∫ z : Space n, z j * (r * D l w (x + r • z)) ∂(gauss n) = r * ∫ z, z j * D l w (x + r • z) ∂(gauss n) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  rw [e1] at key
  obtain ⟨il, ml⟩ := gauss_coord_sq l
  obtain ⟨ij, mj⟩ := gauss_coord_sq j
  have b1 : |∫ z : Space n, z l * (z j * w (x + r • z)) ∂(gauss n)| ≤ W := by
    have hb : ∀ z : Space n, ‖z l * (z j * w (x + r • z))‖ ≤ W * ((z l ^ 2 + z j ^ 2) / 2) := fun z => by
      rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_mul, mul_comm]
      refine mul_le_mul (hW _) ?_ (by positivity) hW0
      nlinarith [sq_abs (z j), sq_abs (z l), sq_nonneg (|z j| - |z l|)]
    refine (norm_integral_le_of_norm_le (show Integrable (fun z : Space n => W * ((z l ^ 2 + z j ^ 2) / 2)) (gauss n)
      from ((il.add ij).div_const 2).const_mul W) (.of_forall hb)).trans_eq ?_
    rw [integral_const_mul, integral_div, integral_add il ij, ml, mj]
    norm_num
  have b2 : |∫ z, e * w (x + r • z) ∂(gauss n)| ≤ W := by
    have hb : ∀ z : Space n, ‖e * w (x + r • z)‖ ≤ W := fun z => by
      rw [norm_mul]
      exact (mul_le_mul he (hW _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine (norm_integral_le_of_norm_le (integrable_const W) (.of_forall hb)).trans_eq ?_
    simp
  have e2 : r * ∫ z, z j * D l w (x + r • z) ∂(gauss n) =
      ∫ z : Space n, z l * (z j * w (x + r • z)) ∂(gauss n) - ∫ z, e * w (x + r • z) ∂(gauss n) := by linarith
  rw [e2]
  exact (abs_sub _ _).trans (by linarith)

/-- The mean changes with the scale by `∫ z · ∇f(x + r z)`. -/
lemma mean_hasDerivAt {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) {A : ℝ} (hA : ∀ y, |f y| ≤ A)
    (hA' : ∀ j y, |D j f y| ≤ A) (x : Space n) (r : ℝ) :
    HasDerivAt (mean f x) (∑ i, ∫ z, z i * D i f (x + r • z) ∂(gauss n)) r := by
  have hA0 := (abs_nonneg _).trans (hA 0)
  have hfc := hf.continuous
  have hp := fun j => (D_contDiff hf j).continuous
  have ij : ∀ j : Fin n, Integrable (fun z : Space n => z j * D j f (x + r • z)) (gauss n) := fun j => by
    have := hp j
    refine gauss_int (by fun_prop) (A := A) fun z => ?_
    rw [abs_mul, mul_comm]
    refine mul_le_mul (hA' j _) ((abs_coord_le z j).trans ?_) (abs_nonneg _) hA0
    nlinarith [sq_nonneg (‖z‖ - 1)]
  rw [← integral_finsetSum _ fun i _ => ij i]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (F := fun r z => f (x + r • z))
    (F' := fun r (z : Space n) => ∑ i, z i * D i f (x + r • z)) (bound := fun z => n * A * (1 + ‖z‖ ^ 2)) univ_mem
    (.of_forall fun r => (by fun_prop : Continuous fun z => f (x + r • z)).aestronglyMeasurable)
    (gauss_int (by fun_prop) (A := A) fun z => (hA _).trans ?_)
    (by fun_prop : Continuous fun z : Space n => ∑ i, z i * D i f (x + r • z)).aestronglyMeasurable
    (.of_forall fun z s _ => ?_) (gauss_quad.const_mul _) (.of_forall fun z s _ => ?_)).2
  · nlinarith [sq_nonneg ‖z‖]
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (b := ∑ _i : Fin n, A * (1 + ‖z‖ ^ 2)) (by simp [mul_assoc]))
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    refine mul_le_mul (hA' i _) ((abs_coord_le z i).trans ?_) (abs_nonneg _) hA0
    nlinarith [sq_nonneg (‖z‖ - 1)]
  · have h2 : HasDerivAt (fun s : ℝ => x + s • z) z s := by
      simpa using ((hasDerivAt_id s).smul_const z).const_add x
    refine ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2).congr_deriv ?_
    rw [fderiv_eq_sum]
    rfl

end LeanBoard.BKM
