import Mathlib
import LeanBoard.NS3D.SobolevTorus
import LeanBoard.NS3D.GalerkinCancel

/-!
# M6: a local-in-time `H²` bound for the 3D Galerkin solutions that does not depend on `N`

With `Y = |u|²_{H²}`, `D = |u|²_{H³}` and `a = ν(2π)²`, the tame product bound at `r = 2` gives
`Y' + a D ≤ K (1 + Y)²`, where `K` depends only on `ν`. So `1 / (1 + Y)` falls at most at speed `K`, and
`1 + Y ≤ 2 (1 + Y₀)` up to the time `T = 1 / (2 K (1 + Y₀))`. The statement is that of
`LeanBoard/Drafts/NSNext.lean`; plan: `plan/ns-next.md`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

/-- `d/dt |f|² = 2 Re ⟨f', f⟩`. -/
lemma hasDerivWithinAt_vecNormSq3 {f : ℝ → Fin 3 → ℂ} {f' : Fin 3 → ℂ} {S : Set ℝ} {t : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun τ => f τ i) (f' i) S t) :
    HasDerivWithinAt (fun τ => vecNormSq3 (f τ)) (2 * (vecInner3 f' (f t)).re) S t := by
  have h2 := ((h 0).norm_sq.add (h 1).norm_sq).add (h 2).norm_sq
  refine h2.congr_deriv ?_
  simp only [Complex.inner, vecInner3, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **Weighted energy identity.** For any weight `c`, the derivative of `∑_{k ∈ B_N} c(k) |u(k)|²` along a
3D Galerkin solution. -/
theorem galerkin3_weighted_hasDerivWithinAt {N : ℕ} {nu : ℝ} {u₀ : Mode3} {u : ℝ → Mode3}
    (hsol : IsGalerkinSol3 N nu u₀ u) (c : Freq3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => ∑ k ∈ freqBox3 N, c k * vecNormSq3 (u τ k))
      (∑ k ∈ freqBox3 N, c k * (-(2 * (nu * (2 * Real.pi) ^ 2)) * (freqNormSq3 k * vecNormSq3 (u t k)) -
        2 * (vecInner3 (advectMode3 (u t) (u t) k) (u t k)).re))
      (Ici 0) t := by
  have h := HasDerivWithinAt.fun_sum (u := freqBox3 N) fun k hk =>
    (hasDerivWithinAt_vecNormSq3 fun i => hsol.2.2 t ht k hk i).const_mul (c k)
  refine h.congr_deriv (Finset.sum_congr rfl fun k hk => ?_)
  have e : vecInner3 (fun i => (nu : ℂ) * laplacianMode3 (u t) k i - galerkinNonlin3 N (u t) (u t) k i) (u t k) =
      ((-(nu * (2 * Real.pi) ^ 2 * freqNormSq3 k * vecNormSq3 (u t k)) : ℝ) : ℂ) -
        vecInner3 (galerkinNonlin3 N (u t) (u t) k) (u t k) := by
    have h0 := Complex.mul_conj' (u t k 0)
    have h1 := Complex.mul_conj' (u t k 1)
    have h2 := Complex.mul_conj' (u t k 2)
    simp only [vecInner3, laplacianMode3, vecNormSq3, Complex.star_def]
    push_cast
    linear_combination (-(nu : ℂ) * (2 * Real.pi) ^ 2 * freqNormSq3 k) * (h0 + h1 + h2)
  rw [e, vecInner3_galerkin _ _ (hsol.1 t ht).2.2 hk, Complex.sub_re, Complex.ofReal_re]
  ring

/-- Every Sobolev norm of a 3D Galerkin solution is continuous in time. -/
theorem galerkin3_sobolevNormSq3_continuousOn {N : ℕ} {nu : ℝ} {u₀ : Mode3} {u : ℝ → Mode3}
    (hsol : IsGalerkinSol3 N nu u₀ u) (s : ℝ) :
    ContinuousOn (fun t => sobolevNormSq3 s (u t)) (Ici 0) :=
  ContinuousOn.congr
    (fun _ ht => (galerkin3_weighted_hasDerivWithinAt hsol (fun k => sobolevWeight3 k ^ s) ht).continuousWithinAt)
    fun t ht => sobolevNormSq3_eq_sum (hsol.1 t ht).1 s

/-- The Sobolev norms of a 3D Galerkin solution start below those of the initial data. -/
theorem galerkin3_sobolevNormSq3_zero_le {N : ℕ} {nu : ℝ} {u₀ : Mode3} {u : ℝ → Mode3}
    (hsol : IsGalerkinSol3 N nu u₀ u) {s : ℝ} (hu₀ : MemH3 s u₀) :
    sobolevNormSq3 s (u 0) ≤ sobolevNormSq3 s u₀ := by
  rw [sobolevNormSq3_eq_sum (hsol.1 0 le_rfl).1]
  have e : ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ s * vecNormSq3 (u 0 k) =
      ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ s * vecNormSq3 (u₀ k) :=
    Finset.sum_congr rfl fun k hk => by rw [hsol.2.1, truncBox3, if_pos hk]
  rw [e]
  exact hu₀.sum_le_tsum _ fun k _ => sobolev_term3_nonneg s u₀ k

/-- Young's inequality for the Hermitian product, with a free parameter. -/
lemma neg_two_re_vecInner3_le {ε : ℝ} (hε : 0 < ε) (x y : Fin 3 → ℂ) :
    -(2 * (vecInner3 x y).re) ≤ ε * vecNormSq3 x + ε⁻¹ * vecNormSq3 y := by
  have h : ε * vecNormSq3 x + ε⁻¹ * vecNormSq3 y + 2 * (vecInner3 x y).re =
      ε * (((x 0).re + ε⁻¹ * (y 0).re) ^ 2 + ((x 0).im + ε⁻¹ * (y 0).im) ^ 2 +
        ((x 1).re + ε⁻¹ * (y 1).re) ^ 2 + ((x 1).im + ε⁻¹ * (y 1).im) ^ 2 +
        ((x 2).re + ε⁻¹ * (y 2).re) ^ 2 + ((x 2).im + ε⁻¹ * (y 2).im) ^ 2) := by
    simp only [vecNormSq3, vecInner3, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  have h2 : 0 ≤ ε * (((x 0).re + ε⁻¹ * (y 0).re) ^ 2 + ((x 0).im + ε⁻¹ * (y 0).im) ^ 2 +
        ((x 1).re + ε⁻¹ * (y 1).re) ^ 2 + ((x 1).im + ε⁻¹ * (y 1).im) ^ 2 +
        ((x 2).re + ε⁻¹ * (y 2).re) ^ 2 + ((x 2).im + ε⁻¹ * (y 2).im) ^ 2) := by positivity
  linarith

/-- **The Riccati inequality** `Y' + ν(2π)² D ≤ K (1 + Y)²`, with `K` independent of `N`. -/
private theorem exists_riccati {nu : ℝ} (hnu : 0 < nu) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (u₀ : Mode3) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u → ∀ t : ℝ, 0 ≤ t →
      ∃ Y' : ℝ, HasDerivWithinAt (fun τ => sobolevNormSq3 2 (u τ)) Y' (Ici 0) t ∧
        Y' ≤ K * (1 + sobolevNormSq3 2 (u t)) ^ 2 - nu * (2 * Real.pi) ^ 2 * sobolevNormSq3 3 (u t) := by
  obtain ⟨C, hC, hB⟩ := advectMode3_tame_bound 2 le_rfl
  simp only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] at hB
  set a : ℝ := nu * (2 * Real.pi) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  refine ⟨a + 2 * C / a, by positivity, fun N u₀ u hsol t ht => ?_⟩
  have hS := (hsol.1 t ht).1
  refine ⟨_, (galerkin3_weighted_hasDerivWithinAt hsol (fun k => sobolevWeight3 k ^ (2 : ℝ)) ht).congr
    (fun τ hτ => sobolevNormSq3_eq_sum (hsol.1 τ hτ).1 2) (sobolevNormSq3_eq_sum hS 2), ?_⟩
  obtain ⟨hBm, hBle⟩ := hB (u t) (u t) (memH3_of_supportedIn3 hS 3) (memH3_of_supportedIn3 hS 3)
  have hY := sobolevNormSq3_eq_sum hS 2
  have hD := sobolevNormSq3_eq_sum hS 3
  have hY0 := sobolevNormSq3_nonneg 2 (u t)
  have hD0 := sobolevNormSq3_nonneg 3 (u t)
  have hBs : ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ (2 : ℝ) * vecNormSq3 (advectMode3 (u t) (u t) k) ≤
      sobolevNormSq3 2 (advectMode3 (u t) (u t)) :=
    hBm.sum_le_tsum _ fun k _ => sobolev_term3_nonneg 2 _ k
  set Y := sobolevNormSq3 2 (u t)
  set D := sobolevNormSq3 3 (u t)
  set ε : ℝ := a / (2 * C * (1 + Y)) with hε_def
  have hε : 0 < ε := by positivity
  have hsum : ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ (2 : ℝ) * (-(2 * a) * (freqNormSq3 k * vecNormSq3 (u t k)) -
        2 * (vecInner3 (advectMode3 (u t) (u t) k) (u t k)).re) ≤
      -(2 * a) * (D - Y) + (ε * ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ (2 : ℝ) *
        vecNormSq3 (advectMode3 (u t) (u t) k) + ε⁻¹ * Y) := by
    rw [hY, hD, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hw := sobolevWeight3_pos k
    have h3 : sobolevWeight3 k ^ (3 : ℝ) = sobolevWeight3 k ^ (2 : ℝ) * (1 + freqNormSq3 k) := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add hw, Real.rpow_one, sobolevWeight3]
    have := mul_le_mul_of_nonneg_left (neg_two_re_vecInner3_le hε (advectMode3 (u t) (u t) k) (u t k))
      (Real.rpow_nonneg hw.le 2)
    rw [h3]
    linarith
  have h1 : ε * ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ (2 : ℝ) * vecNormSq3 (advectMode3 (u t) (u t) k) ≤ a * D := by
    calc _ ≤ ε * (C * (Y * D + Y * D)) := mul_le_mul_of_nonneg_left (hBs.trans hBle) hε.le
      _ = a * D * (Y / (1 + Y)) := by rw [hε_def]; field_simp; ring
      _ ≤ a * D * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = a * D := mul_one _
  have h2 : ε⁻¹ * Y ≤ 2 * C / a * (1 + Y) ^ 2 := by
    have e : ε⁻¹ = 2 * C / a * (1 + Y) := by rw [hε_def]; field_simp
    rw [e, sq, ← mul_assoc]
    gcongr
    linarith
  have h3 : 2 * a * Y ≤ a * (1 + Y) ^ 2 := by nlinarith [mul_nonneg ha.le (sq_nonneg Y)]
  linarith

/-- **M6:** Uniform-in-`N` local-in-time `H² ∩ L²_t H³` bound on `[0, T]` via the Riccati ODE barrier
`Y' + ν(2π)² D ≤ K (1 + Y)²`, on `T = 1 / (2 K (1 + Y₀))`. -/
theorem galerkin3_local_H2_bound {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode3} (hu₀ : MemH3 2 u₀) :
    ∃ T M : ℝ, 0 < T ∧ 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M := by
  obtain ⟨K, hK, hric⟩ := exists_riccati hnu
  have hY₀ := sobolevNormSq3_nonneg 2 u₀
  set Y₀ := sobolevNormSq3 2 u₀
  set a : ℝ := nu * (2 * Real.pi) ^ 2
  have ha : 0 < a := by positivity
  set T : ℝ := 1 / (2 * K * (1 + Y₀)) with hT_def
  have hT : 0 < T := by positivity
  refine ⟨T, 2 * (1 + Y₀) + (Y₀ + 2 * (1 + Y₀)) / a, hT, by positivity, fun N u hsol => ?_⟩
  choose! Y' hder hle using hric N u₀ u hsol
  have hYn : ∀ t, 0 ≤ sobolevNormSq3 2 (u t) := fun t => sobolevNormSq3_nonneg 2 _
  have hYc := galerkin3_sobolevNormSq3_continuousOn hsol 2
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  -- the barrier: `1 / (1 + Y) + K t` does not decrease
  have hZder : ∀ t, 0 ≤ t → HasDerivWithinAt (fun τ => (1 + sobolevNormSq3 2 (u τ))⁻¹ + K * τ)
      (-Y' t / (1 + sobolevNormSq3 2 (u t)) ^ 2 + K * 1) (Ici 0) t := fun t ht =>
    (((hder t ht).const_add 1).fun_inv (by linarith [hYn t])).add ((hasDerivWithinAt_id t _).const_mul K)
  have hmono : MonotoneOn (fun τ => (1 + sobolevNormSq3 2 (u τ))⁻¹ + K * τ) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun t ht => (hZder t ht).continuousWithinAt)
      (fun t ht => (hZder t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have hp : 0 < (1 + sobolevNormSq3 2 (u t)) ^ 2 := by have := hYn t; positivity
    have h1 : Y' t / (1 + sobolevNormSq3 2 (u t)) ^ 2 ≤ K := by
      rw [div_le_iff₀ hp]
      linarith [hle t (interior_subset ht), mul_nonneg ha.le (sobolevNormSq3_nonneg 3 (u t))]
    rw [neg_div]
    linarith
  have hbound : ∀ t ∈ Icc 0 T, 1 + sobolevNormSq3 2 (u t) ≤ 2 * (1 + Y₀) := fun t ht => by
    have h1 := hmono self_mem_Ici ht.1 ht.1
    have h2 : (1 + Y₀)⁻¹ ≤ (1 + sobolevNormSq3 2 (u 0))⁻¹ :=
      inv_anti₀ (by linarith [hYn 0]) (by linarith [galerkin3_sobolevNormSq3_zero_le hsol hu₀])
    have h3 : K * t ≤ K * T := mul_le_mul_of_nonneg_left ht.2 hK.le
    have h4 : K * T = (1 + Y₀)⁻¹ - (2 * (1 + Y₀))⁻¹ := by rw [hT_def]; field_simp; ring
    simp only [mul_zero, add_zero] at h1
    exact (inv_le_inv₀ (by positivity) (by linarith [hYn t])).1 (by linarith)
  have hrest : 0 ≤ (Y₀ + 2 * (1 + Y₀)) / a := by positivity
  refine ⟨fun t ht => by linarith [hbound t ht], ?_⟩
  -- integrate the Riccati inequality
  have hDi : IntervalIntegrable (fun t => sobolevNormSq3 3 (u t)) volume 0 T :=
    ((galerkin3_sobolevNormSq3_continuousOn hsol 3).mono hsub).intervalIntegrable_of_Icc hT.le
  have hφ : IntervalIntegrable (fun t => K * (2 * (1 + Y₀)) ^ 2 - a * sobolevNormSq3 3 (u t)) volume 0 T :=
    intervalIntegrable_const.sub (hDi.const_mul a)
  have hI := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT.le (hYc.mono hsub)
    (fun t ht => (hder t ht.1.le).mono fun x hx => ht.1.le.trans (le_of_lt hx))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 hφ) fun t ht => by
      have h1 := hle t ht.1.le
      have h2 : (1 + sobolevNormSq3 2 (u t)) ^ 2 ≤ (2 * (1 + Y₀)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hYn t]) (hbound t (Ioo_subset_Icc_self ht)) 2
      linarith [mul_le_mul_of_nonneg_left h2 hK.le]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hDi.const_mul a), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at hI
  have hKT : T * (K * (2 * (1 + Y₀)) ^ 2) = 2 * (1 + Y₀) := by rw [hT_def]; field_simp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
  have h5 : ∫ t in (0 : ℝ)..T, sobolevNormSq3 3 (u t) ≤ (Y₀ + 2 * (1 + Y₀)) / a := by
    rw [le_div_iff₀ ha]
    linarith [hYn T, galerkin3_sobolevNormSq3_zero_le hsol hu₀]
  linarith

end LeanBoard.NS3D
