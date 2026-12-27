import Mathlib
import LeanBoard.NS3D.FourierBridge
import LeanBoard.Proofs.PeriodicUniqueness.Basic

/-!
# X5: the `H¹` norm of the modes of a smooth periodic flow

Parseval over the unit box, for the components of the flow and for their partial derivatives. The proof of M8 gives the
modes as Fourier coefficients. Statement: `LeanBoard/Drafts/NSExtend.lean`; plan: `plan/ns-next.md`, Phase 2.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

open FourierBridge3 ClayNavierStokes

/-! Mathlib's Fourier series on `UnitAddTorus` use the Haar measure of total mass 1; these are its local instances. -/

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- An integral over the torus is the integral over the unit box. -/
private lemma integral_torus_eq_box {g : Space 3 → ℂ} (hper : IsOnePeriodic g) :
    ∫ t : UnitAddTorus (Fin 3), ‖liftTorus3 g t‖ ^ 2 = ∫ x in box 3, ‖g x‖ ^ 2 := by
  rw [UnitAddTorus.integral_preimage _ (fun _ => (0 : ℝ))]
  have h1 : ∀ x : Fin 3 → ℝ, liftTorus3 g (fun i => (x i : AddCircle (1 : ℝ))) = g (WithLp.toLp 2 x) := fun x => by
    rw [liftTorus3_mk hper]
    congr 1
    ext i
    fin_cases i <;> simp [pt3]
  simp only [h1]
  have hbox : box 3 = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (univ.pi fun _ => Ico (0 : ℝ) 1) := by
    ext x
    simp [box]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  refine setIntegral_congr_set ?_
  have e1 : {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} = univ.pi fun _ => Ioc (0 : ℝ) 1 := by
    ext x
    simp
  have e2 : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.symm ⁻¹' box 3 = univ.pi fun _ => Ico (0 : ℝ) 1 := by
    ext x
    simp [box]
  rw [e1, e2]
  exact (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))).trans
    Measure.univ_pi_Ico_ae_eq_Icc.symm

/-- **Parseval** for a smooth periodic function on `ℝ³`. -/
private lemma hasSum_sq_fourierCoeff3D {g : Space 3 → ℂ} (hg : Continuous g) (hper : IsOnePeriodic g) :
    HasSum (fun k => ‖fourierCoeff3D g k‖ ^ 2) (∫ x in box 3, ‖g x‖ ^ 2) := by
  let G : C(UnitAddTorus (Fin 3), ℂ) := ⟨liftTorus3 g, continuous_liftTorus3 hg hper⟩
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 volume ℂ G)
  have e : (∫ t, ‖(ContinuousMap.toLp 2 volume ℂ G) t‖ ^ 2) = ∫ t, ‖liftTorus3 g t‖ ^ 2 :=
    integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume G).mono fun t ht =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)
  rw [e, integral_torus_eq_box hper] at h
  refine h.congr_fun fun k => ?_
  rw [UnitAddTorus.mFourierCoeff_toLp]
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (mFourierCoeff_liftTorus3_eq hper k).symm

private lemma fourierCoeff3D_partialDeriv3 {g : Space 3 → ℂ} (hg : ContDiff ℝ ∞ g) (hper : IsOnePeriodic g)
    (j : Fin 3) (k : Freq3) :
    fourierCoeff3D (partialDeriv3 j g) k = (2 * Real.pi * Complex.I * (k j : ℂ)) * fourierCoeff3D g k := by
  fin_cases j
  exacts [fourierCoeff3D_partialDeriv3_0 hg hper k, fourierCoeff3D_partialDeriv3_1 hg hper k,
    fourierCoeff3D_partialDeriv3_2 hg hper k]

/-- `∑ (1 + |k|²) |ĝ(k)|² = ∫ |g|² + (2π)⁻² ∑_j ∫ |∂_j g|²`. -/
private lemma hasSum_H1 {g : Space 3 → ℂ} (hg : ContDiff ℝ ∞ g) (hper : IsOnePeriodic g) :
    HasSum (fun k => sobolevWeight3 k * ‖fourierCoeff3D g k‖ ^ 2)
      ((∫ x in box 3, ‖g x‖ ^ 2) + ((2 * Real.pi) ^ 2)⁻¹ * ∑ j, ∫ x in box 3, ‖partialDeriv3 j g x‖ ^ 2) := by
  have h := (hasSum_sq_fourierCoeff3D hg.continuous hper).add ((hasSum_sum (s := Finset.univ) fun j _ =>
    hasSum_sq_fourierCoeff3D (partialDeriv3_contDiff (j := j) hg).continuous
      (partialDeriv3_isOnePeriodic hper)).mul_left ((2 * Real.pi) ^ 2)⁻¹)
  refine h.congr_fun fun k => ?_
  have hn : ∀ j, ‖fourierCoeff3D (partialDeriv3 j g) k‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ((k j : ℝ) ^ 2 * ‖fourierCoeff3D g k‖ ^ 2) := fun j => by
    rw [fourierCoeff3D_partialDeriv3 hg hper, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    simp
    ring
  have hp : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [hn, ← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ hp, Fin.sum_univ_three]
  unfold sobolevWeight3 freqNormSq3
  ring

/-- The partial derivatives of the three components are at most three times the full gradient. -/
private lemma sum_partialDeriv3_le {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∑ j, ∑ i, ∫ x in box 3, ‖partialDeriv3 j (fun x => (u₀ x i : ℂ)) x‖ ^ 2 ≤
      3 * ∫ x in box 3, ‖fderiv ℝ u₀ x‖ ^ 2 := by
  let g : Fin 3 → Space 3 → ℂ := fun i x => (u₀ x i : ℂ)
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu₀.smooth)
  have hdi : ∀ i j, IntegrableOn (fun x => ‖partialDeriv3 j (g i) x‖ ^ 2) (box 3) := fun i j =>
    integrableOn_box ((partialDeriv3_contDiff (j := j) (hg i)).continuous.norm.pow 2)
  have hD : Continuous (fderiv ℝ u₀) := hu₀.smooth.continuous_fderiv (by simp)
  have hpd : ∀ i j x, partialDeriv3 j (g i) x = (fderiv ℝ u₀ x (EuclideanSpace.single j 1) i : ℂ) := fun i j x => by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).comp x
      (hu₀.smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
    exact congrArg (fun A => A (EuclideanSpace.single j 1)) h
  have a2 : ∀ j, ∑ i, ∫ x in box 3, ‖partialDeriv3 j (g i) x‖ ^ 2 ≤ ∫ x in box 3, ‖fderiv ℝ u₀ x‖ ^ 2 := fun j => by
    rw [← integral_finsetSum _ fun i _ => hdi i j]
    refine integral_mono (integrable_finsetSum _ fun i _ => hdi i j) (integrableOn_box (hD.norm.pow 2)) fun x => ?_
    have h5 : ‖fderiv ℝ u₀ x (EuclideanSpace.single j 1)‖ ≤ ‖fderiv ℝ u₀ x‖ := by
      simpa using (fderiv ℝ u₀ x).le_opNorm (EuclideanSpace.single j 1)
    calc _ = ‖fderiv ℝ u₀ x (EuclideanSpace.single j 1)‖ ^ 2 := by simp [hpd, EuclideanSpace.norm_sq_eq]
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum fun j _ => a2 j).trans_eq ?_
  simp

/-- **X5:** M8 with a bound: the `H¹` norm of the modes comes from the energy and the gradient of the flow. -/
theorem initial_data_to_modes3_H1 {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ m₀ : Mode3, RapidDecay3 m₀ ∧ IsRealMode3 m₀ ∧ IsDivFreeMode3 m₀ ∧ (∀ x, evalMode3 m₀ x = u₀ x) ∧
      sobolevNormSq3 1 m₀ ≤
        3 * ((∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) +
          ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) := by
  obtain ⟨m₀, hm, h1, h2, h3, h4⟩ := initial_data_to_modes3_coeff hu₀
  refine ⟨m₀, h1, h2, h3, h4, ?_⟩
  change _ ≤ 3 * ((∫ x in box 3, ‖u₀ x‖ ^ 2) + ∫ x in box 3, ‖fderiv ℝ u₀ x‖ ^ 2)
  let g : Fin 3 → Space 3 → ℂ := fun i x => (u₀ x i : ℂ)
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu₀.smooth)
  have hp : ∀ i, IsOnePeriodic (g i) := fun i x j => by simp [g, hu₀.isOnePeriodic x j]
  have hs := hasSum_sum (s := Finset.univ) fun i _ => hasSum_H1 (hg i) (hp i)
  have e : sobolevNormSq3 1 m₀ = ∑ i, ((∫ x in box 3, ‖g i x‖ ^ 2) +
      ((2 * Real.pi) ^ 2)⁻¹ * ∑ j, ∫ x in box 3, ‖partialDeriv3 j (g i) x‖ ^ 2) := by
    rw [← hs.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [Real.rpow_one, vecNormSq3, Fin.sum_univ_three, hm, hm, hm]
    ring
  have hgi : ∀ i, IntegrableOn (fun x => ‖g i x‖ ^ 2) (box 3) := fun i =>
    integrableOn_box ((hg i).continuous.norm.pow 2)
  have a1 : ∑ i, ∫ x in box 3, ‖g i x‖ ^ 2 = ∫ x in box 3, ‖u₀ x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => hgi i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [g, EuclideanSpace.norm_sq_eq]
  have b0 : 0 ≤ ∫ x in box 3, ‖u₀ x‖ ^ 2 := integral_nonneg fun x => by positivity
  have b1 : 0 ≤ ∫ x in box 3, ‖fderiv ℝ u₀ x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hpi : ((2 * Real.pi) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  rw [e, Finset.sum_add_distrib, a1, ← Finset.mul_sum, Finset.sum_comm]
  have a3 : ∑ j, ∑ i, ∫ x in box 3, ‖partialDeriv3 j (g i) x‖ ^ 2 ≤ 3 * ∫ x in box 3, ‖fderiv ℝ u₀ x‖ ^ 2 :=
    sum_partialDeriv3_le hu₀
  have a4 := mul_le_mul hpi a3 (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => by positivity) zero_le_one
  linarith

/-- The squared gradient of the modes comes from the gradient of the flow alone: the mean velocity plays no part. -/
theorem initial_data_to_modes3_grad {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ m₀ : Mode3, RapidDecay3 m₀ ∧ IsRealMode3 m₀ ∧ IsDivFreeMode3 m₀ ∧ (∀ x, evalMode3 m₀ x = u₀ x) ∧
      ∀ s : Finset Freq3, (2 * Real.pi) ^ 2 * ∑ k ∈ s, freqNormSq3 k * vecNormSq3 (m₀ k) ≤
        3 * ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2 := by
  obtain ⟨m₀, hm, h1, h2, h3, h4⟩ := initial_data_to_modes3_coeff hu₀
  refine ⟨m₀, h1, h2, h3, h4, fun s => ?_⟩
  change _ ≤ 3 * ∫ x in box 3, ‖fderiv ℝ u₀ x‖ ^ 2
  let g : Fin 3 → Space 3 → ℂ := fun i x => (u₀ x i : ℂ)
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu₀.smooth)
  have hp : ∀ i, IsOnePeriodic (g i) := fun i x j => by simp [g, hu₀.isOnePeriodic x j]
  have hs := hasSum_sum (s := Finset.univ) fun i _ =>
    (hasSum_H1 (hg i) (hp i)).sub (hasSum_sq_fourierCoeff3D (hg i).continuous (hp i))
  have e : ∀ k, ∑ i, (sobolevWeight3 k * ‖fourierCoeff3D (g i) k‖ ^ 2 - ‖fourierCoeff3D (g i) k‖ ^ 2) =
      freqNormSq3 k * vecNormSq3 (m₀ k) := fun k => by
    rw [vecNormSq3, Fin.sum_univ_three, hm, hm, hm, sobolevWeight3]
    ring
  simp only [e, add_sub_cancel_left] at hs
  have hle := sum_le_hasSum s (fun k _ => mul_nonneg (freqNormSq3_nonneg k) (vecNormSq3_nonneg _)) hs
  rw [← Finset.mul_sum, Finset.sum_comm] at hle
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  calc _ ≤ (2 * Real.pi) ^ 2 * (((2 * Real.pi) ^ 2)⁻¹ * ∑ j, ∑ i, ∫ x in box 3, ‖partialDeriv3 j (g i) x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle hpi.le
    _ = ∑ j, ∑ i, ∫ x in box 3, ‖partialDeriv3 j (g i) x‖ ^ 2 := mul_inv_cancel_left₀ hpi.ne' _
    _ ≤ _ := sum_partialDeriv3_le hu₀

end LeanBoard.NS3D
