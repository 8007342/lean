import Mathlib
import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

/-!
# The Poincaré–Wirtinger inequality on the unit box, with the sharp constant

For a periodic field `v` with one continuous derivative, in every dimension `n`,
`4 π² ∫ ‖v - m‖² ≤ ∑ i, ∫ ‖∂ᵢ v‖²`, where `m` is the mean of `v` over the unit box. The right side is the sum of the
squares of the partial derivatives, not the square of the operator norm of `fderiv ℝ v x`, which can be smaller.

Proof by Fourier series: a periodic function lives on Mathlib's torus `UnitAddTorus (Fin n)`, where Parseval's identity
holds. The derivative `∂ᵢ` multiplies the coefficient at `k` by `2πi kᵢ`, and `∑ kᵢ² ≥ 1` for `k ≠ 0`.
-/

open MeasureTheory Set ClayNavierStokes
open scoped ContDiff

namespace LeanBoard.Decay

variable {n : ℕ}

/-! ### From the box to the torus -/

-- The measure of `AddCircleMulti.lean`, where these instances are local too.
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The point of the torus under a point of space. -/
def toTorus (x : Space n) : UnitAddTorus (Fin n) := fun i => (x i : UnitAddCircle)

private lemma isOpenQuotientMap_toTorus : IsOpenQuotientMap (toTorus (n := n)) := by
  have h : IsOpenQuotientMap (Pi.map fun (_ : Fin n) (r : ℝ) => (r : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact h.comp (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isOpenQuotientMap

private lemma eq_of_toTorus_eq {α : Type*} {f : Space n → α} (hf : IsOnePeriodic f) {x y : Space n}
    (h : toTorus x = toTorus y) : f x = f y := by
  have h1 : ∀ i, ∃ m : ℤ, y i + m = x i := fun i => by
    have h2 : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun h i
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
    exact ⟨m, by simp at hm; linarith⟩
  choose m hm using h1
  rw [← hf.add_int m y]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply, hm]

/-- A continuous periodic function is a continuous function on the torus. -/
private lemma exists_torus {f : Space n → ℂ} (hc : Continuous f) (hf : IsOnePeriodic f) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x, F (toTorus x) = f x := by
  have hq := isOpenQuotientMap_toTorus (n := n)
  let F : UnitAddTorus (Fin n) → ℂ := fun z => f (Function.surjInv hq.surjective z)
  have hF : ∀ x, F (toTorus x) = f x := fun x => eq_of_toTorus_eq hf (Function.surjInv_eq hq.surjective _)
  refine ⟨⟨F, hq.continuous_comp_iff.1 ?_⟩, hF⟩
  rwa [show F ∘ toTorus = f from funext hF]

/-- The integral over the torus is the integral over the box. -/
private lemma integral_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : UnitAddTorus (Fin n) → E) :
    ∫ z, F z = ∫ x in box n, F (toTorus x) := by
  rw [UnitAddTorus.integral_preimage F 0, ← (PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have e1 : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      pi univ fun _ => Ioc (0 : ℝ) 1 := by ext; simp
  have e2 : WithLp.toLp 2 ⁻¹' box n = pi univ fun _ : Fin n => Ico (0 : ℝ) 1 := by ext; simp [box]
  rw [e1, e2]
  exact setIntegral_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm)

/-- The unit box has volume 1. -/
theorem volume_box : volume (box n) = 1 := by
  have e : WithLp.toLp 2 ⁻¹' box n = pi univ fun _ : Fin n => Ico (0 : ℝ) 1 := by ext; simp [box]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage measurableSet_box.nullMeasurableSet, e,
    volume_pi_pi]
  simp

theorem integral_box_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (c : E) :
    ∫ _ in box n, c = c := by
  simp [Measure.real, volume_box]

/-! ### Fourier coefficients -/

/-- The wave `exp (-2πi k·x)`. -/
private noncomputable def wave (k : Fin n → ℤ) (x : Space n) : ℂ :=
  Complex.exp (∑ i, (-(2 * Real.pi * Complex.I * k i)) * (x i : ℂ))

private lemma mFourier_toTorus (k : Fin n → ℤ) (x : Space n) : UnitAddTorus.mFourier (-k) (toTorus x) = wave k x := by
  rw [wave, Complex.exp_sum]
  change ∏ i, AddCircle.fourier ((-k) i) (x i : UnitAddCircle) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [AddCircle.fourier_coe_apply]
  congr 1
  simp

/-- The Fourier coefficient at `k`. -/
private noncomputable def coeff (f : Space n → ℂ) (k : Fin n → ℤ) : ℂ := ∫ x in box n, wave k x * f x

private lemma parseval {f : Space n → ℂ} (hc : Continuous f) (hf : IsOnePeriodic f) :
    HasSum (fun k => ‖coeff f k‖ ^ 2) (∫ x in box n, ‖f x‖ ^ 2) := by
  obtain ⟨F, hF⟩ := exists_torus hc hf
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 volume ℂ F)
  have h1 : ∫ z, ‖ContinuousMap.toLp 2 volume ℂ F z‖ ^ 2 = ∫ x in box n, ‖f x‖ ^ 2 := by
    rw [integral_congr_ae (g := fun z => ‖F z‖ ^ 2) (by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume F] with z hz
      rw [hz]), integral_torus]
    simp only [hF]
  have h2 : ∀ k, UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 volume ℂ F) k = coeff f k := fun k => by
    rw [UnitAddTorus.mFourierCoeff_toLp, UnitAddTorus.mFourierCoeff, integral_torus]
    simp only [hF, mFourier_toTorus, smul_eq_mul, coeff]
  simpa only [h1, h2] using h

private lemma wave_hasFDerivAt (k : Fin n → ℤ) (x : Space n) : HasFDerivAt (wave k)
    (wave k x • ∑ i, (-(2 * Real.pi * Complex.I * k i)) •
      Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)) x := by
  refine HasFDerivAt.cexp (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.const_mul ?_ _)
  exact (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)).hasFDerivAt

private lemma wave_contDiff (k : Fin n → ℤ) : ContDiff ℝ 1 (wave k) := by
  refine ContDiff.cexp (ContDiff.sum fun i _ => contDiff_const.mul ?_)
  exact (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)).contDiff

private lemma wave_periodic (k : Fin n → ℤ) : IsOnePeriodic (wave k) := fun x i => by
  rw [← mFourier_toTorus, ← mFourier_toTorus]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp [toTorus]
  · simp [toTorus, h]

/-- The integral of a derivative of a periodic function with complex values is 0. -/
private lemma integral_box_fderiv_complex {g : Space n → ℂ} (hg : ContDiff ℝ 1 g) (hp : IsOnePeriodic g) (i : Fin n) :
    ∫ x in box n, fderiv ℝ g x (EuclideanSpace.single i 1) = 0 := by
  have hi : IntegrableOn (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) (box n) :=
    integrableOn_box ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (∫ x in box n, fderiv ℝ g x (EuclideanSpace.single i 1)) = 0 := fun L => by
    rw [← L.integral_comp_comm hi, ← integral_box_fderiv (L.contDiff.comp hg)
      (fun x j => congrArg L (hp x j)) i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change _ = fderiv ℝ (L ∘ g) x _
    rw [(L.hasFDerivAt.comp x (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    rfl
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

private lemma coeff_deriv {f : Space n → ℂ} (hf : ContDiff ℝ 1 f) (hp : IsOnePeriodic f) (i : Fin n) (k : Fin n → ℤ) :
    coeff (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) k = 2 * Real.pi * Complex.I * k i * coeff f k := by
  have h := integral_box_fderiv_complex ((wave_contDiff k).mul hf)
    (fun x j => congrArg₂ (· * ·) (wave_periodic k x j) (hp x j)) i
  have e : ∀ x, fderiv ℝ (fun x => wave k x * f x) x (EuclideanSpace.single i 1) =
      wave k x * fderiv ℝ f x (EuclideanSpace.single i 1) - 2 * Real.pi * Complex.I * k i * (wave k x * f x) := by
    intro x
    have h3 : HasFDerivAt (fun x => wave k x * f x) _ x :=
      (wave_hasFDerivAt k x).mul (hf.differentiable one_ne_zero x).hasFDerivAt
    rw [h3.fderiv]
    simp [apply_ite]
    ring
  have h1 : IntegrableOn (fun x => wave k x * fderiv ℝ f x (EuclideanSpace.single i 1)) (box n) := integrableOn_box
    ((wave_contDiff k).continuous.mul ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have h2 : IntegrableOn (fun x => wave k x * f x) (box n) :=
    integrableOn_box ((wave_contDiff k).continuous.mul hf.continuous)
  change ∫ x in box n, fderiv ℝ (fun x => wave k x * f x) x (EuclideanSpace.single i 1) = 0 at h
  simp only [e] at h
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul] at h
  exact sub_eq_zero.1 h

/-! ### The inequality -/

/-- **Poincaré–Wirtinger** for a complex function with mean 0. -/
theorem poincare_complex {f : Space n → ℂ} (hf : ContDiff ℝ 1 f) (hp : IsOnePeriodic f) (h0 : ∫ x in box n, f x = 0) :
    4 * Real.pi ^ 2 * ∫ x in box n, ‖f x‖ ^ 2 ≤
      ∑ i, ∫ x in box n, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 := by
  have h1 := (parseval hf.continuous hp).mul_left (4 * Real.pi ^ 2)
  have h2 := hasSum_sum (s := Finset.univ) fun (i : Fin n) _ => parseval
    (f := fun x => fderiv ℝ f x (EuclideanSpace.single i 1))
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const) fun x j => by simp only [hp.fderiv x j]
  refine hasSum_le (fun k => ?_) h1 h2
  have e : ∀ i, ‖coeff (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) k‖ ^ 2 =
      4 * Real.pi ^ 2 * ‖coeff f k‖ ^ 2 * (k i : ℝ) ^ 2 := fun i => by
    rw [coeff_deriv hf hp]
    simp only [norm_mul, mul_pow, Complex.norm_I, Complex.norm_real, Complex.norm_intCast, Complex.norm_ofNat,
      Real.norm_eq_abs, sq_abs]
    ring
  simp only [e, ← Finset.mul_sum]
  by_cases hk : k = 0
  · have : coeff f k = 0 := by simpa [coeff, wave, hk] using h0
    simp [this]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
    refine le_mul_of_one_le_right (by positivity) (le_trans ?_
      (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)))
    have : 1 ≤ k j ^ 2 := by
      have := sq_pos_of_ne_zero (show k j ≠ 0 from hj)
      omega
    exact_mod_cast this

/-- **Poincaré–Wirtinger on the unit box, in every dimension, with the sharp constant `4 π²`.** -/
theorem poincare_box {v : Space n → Space n} (hv : ContDiff ℝ 1 v) (hp : IsOnePeriodic v) :
    4 * Real.pi ^ 2 * ∫ x in box n, ‖v x - ∫ y in box n, v y‖ ^ 2 ≤
      ∑ i, ∫ x in box n, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2 := by
  set m := ∫ y in box n, v y with hm
  -- the components, minus their means, as complex functions
  let f : Fin n → Space n → ℂ := fun j x => ((v x j - m j : ℝ) : ℂ)
  have hd : ∀ j x, HasFDerivAt (f j)
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj j : Space n →L[ℝ] ℝ)).comp (fderiv ℝ v x)) x := fun j x => by
    have h1 := (hv.differentiable one_ne_zero x).hasFDerivAt.sub_const m
    exact ((Complex.ofRealCLM.comp (EuclideanSpace.proj j : Space n →L[ℝ] ℝ)).hasFDerivAt).comp x h1
  have hf : ∀ j, ContDiff ℝ 1 (f j) := fun j =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j : Space n →L[ℝ] ℝ)).contDiff.comp (hv.sub contDiff_const)
  have h0 : ∀ j, ∫ x in box n, f j x = 0 := fun j => by
    have h1 := (EuclideanSpace.proj j : Space n →L[ℝ] ℝ).integral_comp_comm (integrableOn_box hv.continuous)
    have h2 : ∫ x in box n, v x j = m j := h1
    have h3 : IntegrableOn (fun x => v x j) (box n) := integrableOn_box (by fun_prop)
    rw [integral_complex_ofReal, integral_sub h3 (integrableOn_box continuous_const), integral_box_const, h2]
    simp
  have key := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => poincare_complex (hf j)
    (fun x i => by simp only [f, hp x i]) (h0 j)
  have e1 : ∀ x, ‖v x - m‖ ^ 2 = ∑ j, ‖f j x‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.norm_real]; rfl
  have e2 : ∀ i x, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2 =
      ∑ j, ‖fderiv ℝ (f j) x (EuclideanSpace.single i 1)‖ ^ 2 := fun i x => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hd j x).fderiv]
    exact congrArg (· ^ 2) (Complex.norm_real _).symm
  simp only [e1, e2]
  have hi : ∀ j ∈ Finset.univ, IntegrableOn (fun x => ‖f j x‖ ^ 2) (box n) := fun j _ =>
    integrableOn_box ((hf j).continuous.norm.pow 2)
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine key.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => ?_).symm
  exact integrableOn_box ((((hf j).continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2)

end LeanBoard.Decay
