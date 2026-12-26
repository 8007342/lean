import Mathlib
import LeanBoard.NS2D.GalerkinCancel

/-! L7: energy and enstrophy bounds that do not depend on N. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

lemma freqNormSq_nonneg (k : Freq) : 0 ≤ freqNormSq k := by
  unfold freqNormSq; positivity

lemma sobolevWeight_pos (k : Freq) : 0 < sobolevWeight k := by
  have := freqNormSq_nonneg k
  unfold sobolevWeight; linarith

lemma vecNormSq_nonneg (w : Fin 2 → ℂ) : 0 ≤ vecNormSq w := by
  unfold vecNormSq; positivity

/-- `d/dt |f|² = 2 Re ⟨f', f⟩`. -/
lemma hasDerivWithinAt_vecNormSq {f : ℝ → Fin 2 → ℂ} {f' : Fin 2 → ℂ} {S : Set ℝ} {t : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun τ => f τ i) (f' i) S t) :
    HasDerivWithinAt (fun τ => vecNormSq (f τ)) (2 * (vecInner f' (f t)).re) S t := by
  have h2 := (h 0).norm_sq.add (h 1).norm_sq
  refine h2.congr_deriv ?_
  simp only [Complex.inner, vecInner, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **Weighted energy identity.** For any weight `c`, the derivative of `∑_{k ∈ B_N} c(k) |u(k)|²` along a
Galerkin solution. -/
theorem galerkin_weighted_hasDerivWithinAt {N : ℕ} {nu : ℝ} {u₀ : Mode2} {u : ℝ → Mode2}
    (hsol : IsGalerkinSol N nu u₀ u) (c : Freq → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => ∑ k ∈ freqBox N, c k * vecNormSq (u τ k))
      (-(2 * nu * (2 * Real.pi) ^ 2) * ∑ k ∈ freqBox N, c k * freqNormSq k * vecNormSq (u t k) -
        2 * (∑ k ∈ freqBox N, (c k : ℂ) * vecInner (galerkinNonlin N (u t) (u t) k) (u t k)).re)
      (Ici 0) t := by
  have h := HasDerivWithinAt.fun_sum (u := freqBox N) fun k hk =>
    (hasDerivWithinAt_vecNormSq fun i => hsol.2.2 t ht k hk i).const_mul (c k)
  refine h.congr_deriv ?_
  rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : vecInner (fun i => (nu : ℂ) * laplacianMode (u t) k i - galerkinNonlin N (u t) (u t) k i) (u t k) =
      ((-(nu * (2 * Real.pi) ^ 2 * freqNormSq k * vecNormSq (u t k)) : ℝ) : ℂ) -
        vecInner (galerkinNonlin N (u t) (u t) k) (u t k) := by
    have h0 := Complex.mul_conj' (u t k 0)
    have h1 := Complex.mul_conj' (u t k 1)
    simp only [vecInner, laplacianMode, vecNormSq, Complex.star_def]
    push_cast
    linear_combination (-(nu : ℂ) * (2 * Real.pi) ^ 2 * freqNormSq k) * (h0 + h1)
  rw [e, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  ring

/-- The weighted energies of a Galerkin solution are continuous in time. -/
theorem galerkin_weighted_continuousOn {N : ℕ} {nu : ℝ} {u₀ : Mode2} {u : ℝ → Mode2}
    (hsol : IsGalerkinSol N nu u₀ u) (c : Freq → ℝ) :
    ContinuousOn (fun τ => ∑ k ∈ freqBox N, c k * vecNormSq (u τ k)) (Ici 0) :=
  fun _ ht => (galerkin_weighted_hasDerivWithinAt hsol c ht).continuousWithinAt

/-- For modes supported in the box the Sobolev norm is a finite sum. -/
theorem sobolevNormSq_eq_sum {N : ℕ} {u : Mode2} (hu : SupportedIn N u) (s : ℝ) :
    sobolevNormSq s u = ∑ k ∈ freqBox N, sobolevWeight k ^ s * vecNormSq (u k) :=
  tsum_eq_sum fun k hk => by simp [hu k hk, vecNormSq]

/-- `sobolevNormSq_eq_sum` with a natural power. -/
theorem sobolevNormSq_natCast_eq_sum {N : ℕ} {u : Mode2} (hu : SupportedIn N u) (m : ℕ) :
    sobolevNormSq (m : ℝ) u = ∑ k ∈ freqBox N, sobolevWeight k ^ m * vecNormSq (u k) := by
  simp only [sobolevNormSq_eq_sum hu, Real.rpow_natCast]

/-- Every Sobolev norm of a Galerkin solution is continuous in time. -/
theorem galerkin_sobolevNormSq_continuousOn {N : ℕ} {nu : ℝ} {u₀ : Mode2} {u : ℝ → Mode2}
    (hsol : IsGalerkinSol N nu u₀ u) (s : ℝ) :
    ContinuousOn (fun t => sobolevNormSq s (u t)) (Ici 0) :=
  (galerkin_weighted_continuousOn hsol fun k => sobolevWeight k ^ s).congr
    fun t ht => sobolevNormSq_eq_sum (hsol.1 t ht).1 s

/-- The Sobolev norms of a Galerkin solution start below those of the initial data. -/
theorem galerkin_sobolevNormSq_zero_le {N : ℕ} {nu : ℝ} {u₀ : Mode2} {u : ℝ → Mode2}
    (hsol : IsGalerkinSol N nu u₀ u) {s : ℝ} (hu₀ : MemH s u₀) :
    sobolevNormSq s (u 0) ≤ sobolevNormSq s u₀ := by
  rw [sobolevNormSq_eq_sum (hsol.1 0 le_rfl).1]
  have e : ∑ k ∈ freqBox N, sobolevWeight k ^ s * vecNormSq (u 0 k) =
      ∑ k ∈ freqBox N, sobolevWeight k ^ s * vecNormSq (u₀ k) :=
    Finset.sum_congr rfl fun k hk => by rw [hsol.2.1, truncBox, if_pos hk]
  rw [e]
  exact hu₀.sum_le_tsum _ fun k _ => mul_nonneg (Real.rpow_nonneg (sobolevWeight_pos k).le _) (vecNormSq_nonneg _)

/-- The `H¹` balance: the nonlinearity drops out. -/
theorem galerkin_H1_hasDerivWithinAt {N : ℕ} {nu : ℝ} {u₀ : Mode2} {u : ℝ → Mode2}
    (hsol : IsGalerkinSol N nu u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => sobolevNormSq 1 (u τ))
      (-(2 * nu * (2 * Real.pi) ^ 2) *
        ∑ k ∈ freqBox N, sobolevWeight k * freqNormSq k * vecNormSq (u t k)) (Ici 0) t := by
  have e : ∀ τ ∈ Ici (0 : ℝ), sobolevNormSq 1 (u τ) = ∑ k ∈ freqBox N, sobolevWeight k * vecNormSq (u τ k) :=
    fun τ hτ => by simp only [sobolevNormSq_eq_sum (hsol.1 τ hτ).1, Real.rpow_one]
  refine ((galerkin_weighted_hasDerivWithinAt hsol sobolevWeight ht).congr e (e t ht)).congr_deriv ?_
  obtain ⟨hS, hR, hD⟩ := hsol.1 t ht
  have h1 := galerkin_energy_cancel N hS hS hR hR hD hD
  have h2 := galerkin_enstrophy_cancel N hS hR hD
  have h3 : (∑ k ∈ freqBox N, (sobolevWeight k : ℂ) * vecInner (galerkinNonlin N (u t) (u t) k) (u t k)).re = 0 := by
    simp only [sobolevWeight, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul, Finset.sum_add_distrib]
    rw [Complex.add_re, h1, h2, add_zero]
  rw [h3, mul_zero, sub_zero]

/-- **L7:** Uniform-in-`N` energy (`H⁰`) and enstrophy (`H¹`, `L²_t H²_x`) bounds from `L5b` and `L5c`. -/
theorem galerkin_energy_enstrophy {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : MemH 1 u₀)
    {N : ℕ} {u : ℝ → Mode2} (hsol : IsGalerkinSol N nu u₀ u) (T : ℝ) (hT : 0 ≤ T) :
    (∀ t ∈ Icc 0 T, sobolevNormSq 1 (u t) ≤ sobolevNormSq 1 u₀) ∧
    (∫ t in Icc 0 T, sobolevNormSq 2 (u t)) ≤
      (1 + T) * sobolevNormSq 1 u₀ + sobolevNormSq 1 u₀ / (2 * nu) := by
  set D : ℝ → ℝ := fun t => ∑ k ∈ freqBox N, sobolevWeight k * freqNormSq k * vecNormSq (u t k) with hDdef
  have hD0 : ∀ t, 0 ≤ D t := fun t => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (sobolevWeight_pos k).le (freqNormSq_nonneg k)) (vecNormSq_nonneg _)
  have hder : ∀ t, 0 ≤ t → HasDerivWithinAt (fun τ => sobolevNormSq 1 (u τ))
      (-(2 * nu * (2 * Real.pi) ^ 2) * D t) (Ici 0) t := fun t ht => galerkin_H1_hasDerivWithinAt hsol ht
  have hEc := galerkin_sobolevNormSq_continuousOn hsol 1
  have hDc : ContinuousOn D (Ici 0) := galerkin_weighted_continuousOn hsol _
  have hanti : AntitoneOn (fun τ => sobolevNormSq 1 (u τ)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hEc
      (fun t ht => (hder t (interior_subset ht)).mono interior_subset)
      (fun t _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (hD0 t))
  have h0 := galerkin_sobolevNormSq_zero_le hsol hu₀
  have hle : ∀ t ∈ Icc 0 T, sobolevNormSq 1 (u t) ≤ sobolevNormSq 1 u₀ :=
    fun t ht => (hanti self_mem_Ici ht.1 ht.1).trans h0
  refine ⟨hle, ?_⟩
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hEi : IntervalIntegrable (fun τ => sobolevNormSq 1 (u τ)) volume 0 T :=
    (hEc.mono hsub).intervalIntegrable_of_Icc hT
  have hDi : IntervalIntegrable D volume 0 T := (hDc.mono hsub).intervalIntegrable_of_Icc hT
  have hsplit : ∀ t ∈ Icc 0 T, sobolevNormSq 2 (u t) = sobolevNormSq 1 (u t) + D t := fun t ht => by
    have h2 := sobolevNormSq_natCast_eq_sum (hsol.1 t ht.1).1 2
    have h1 := sobolevNormSq_natCast_eq_sum (hsol.1 t ht.1).1 1
    rw [Nat.cast_ofNat] at h2
    rw [Nat.cast_one] at h1
    rw [h2, h1, hDdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sobolevWeight]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hsplit, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_add hEi hDi]
  have hI1 : ∫ t in (0 : ℝ)..T, sobolevNormSq 1 (u t) ≤ T * sobolevNormSq 1 u₀ := by
    have := intervalIntegral.integral_mono_on hT hEi intervalIntegrable_const hle
    simpa using this
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (hEc.mono hsub)
    (fun t ht => (hder t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)) (hDi.const_mul _)
  rw [intervalIntegral.integral_const_mul] at hF
  have hnn : ∀ v : Mode2, 0 ≤ sobolevNormSq 1 v := fun v => tsum_nonneg fun k =>
    mul_nonneg (Real.rpow_nonneg (sobolevWeight_pos k).le _) (vecNormSq_nonneg _)
  have hJ : 0 ≤ ∫ t in (0 : ℝ)..T, D t := intervalIntegral.integral_nonneg hT fun t _ => hD0 t
  have hpi : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hI2 : ∫ t in (0 : ℝ)..T, D t ≤ sobolevNormSq 1 u₀ / (2 * nu) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hpi (mul_nonneg (mul_nonneg zero_le_two hnu.le) hJ)
    linarith [hnn (u T)]
  linarith [hnn u₀]

end LeanBoard.NS2D
