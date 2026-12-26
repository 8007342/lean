import Mathlib
import LeanBoard.NS2D.AprioriH2

/-! L9: every H^m bound that does not depend on N.
Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- Modes with finite support lie in every Sobolev space. -/
theorem SupportedIn.memH {N : ℕ} {u : Mode2} (hu : SupportedIn N u) (s : ℝ) : MemH s u :=
  summable_of_ne_finset_zero (s := freqBox N) fun k hk => by simp [hu k hk, vecNormSq]

/-- The Sobolev norms increase with the exponent. -/
theorem sobolevNormSq_mono {s r : ℝ} (hsr : s ≤ r) {u : Mode2} (hu : MemH r u) :
    sobolevNormSq s u ≤ sobolevNormSq r u :=
  (MemH.mono hsr hu).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_sobolevWeight k) hsr) (vecNormSq_nonneg _)) hu

/-- Young's inequality for the inner product on `ℂ²`. -/
theorem neg_two_re_vecInner_le {e : ℝ} (he : 0 < e) (a b : Fin 2 → ℂ) :
    -(2 * (vecInner a b).re) ≤ e * vecNormSq a + e⁻¹ * vecNormSq b := by
  have q : ∀ x y : ℝ, -(2 * (x * y)) ≤ e * x ^ 2 + e⁻¹ * y ^ 2 := fun x y => by
    have h : e * x ^ 2 + e⁻¹ * y ^ 2 + 2 * (x * y) = e * (x + e⁻¹ * y) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ e * (x + e⁻¹ * y) ^ 2 := by positivity
    linarith
  have h1 := q (a 0).re (b 0).re
  have h2 := q (a 0).im (b 0).im
  have h3 := q (a 1).re (b 1).re
  have h4 := q (a 1).im (b 1).im
  simp only [vecInner, vecNormSq, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  linarith

/-- The Leray projection drops out against a divergence-free vector. -/
theorem vecInner_lerayAt_of_div (k : Freq) (x v : Fin 2 → ℂ) (hv : (k 0 : ℂ) * v 0 + (k 1 : ℂ) * v 1 = 0) :
    vecInner (lerayAt k x) v = vecInner x v := by
  by_cases hk : k = 0
  · simp [hk, lerayAt]
  · have hs : (k 0 : ℂ) * star (v 0) + (k 1 : ℂ) * star (v 1) = 0 := by
      simpa using congrArg star hv
    simp only [lerayAt, if_neg hk, vecInner]
    linear_combination (-(((k 0 : ℂ) * x 0 + (k 1 : ℂ) * x 1) / (freqNormSq k : ℂ))) * hs

/-- The nonlinear term of the `H^m` balance, by Young's inequality. -/
theorem galerkin_Hm_nonlin_le {N : ℕ} {u : Mode2} (hS : SupportedIn N u) (hD : IsDivFreeMode u) (m : ℕ)
    (hB : MemH (m : ℝ) (advectMode u u)) {e : ℝ} (he : 0 < e) :
    -(2 * (∑ k ∈ freqBox N, ((sobolevWeight k ^ m : ℝ) : ℂ) * vecInner (galerkinNonlin N u u k) (u k)).re) ≤
      e * sobolevNormSq (m : ℝ) (advectMode u u) + e⁻¹ * sobolevNormSq (m : ℝ) u := by
  have h1 : ∑ k ∈ freqBox N, sobolevWeight k ^ m * vecNormSq (advectMode u u k) ≤
      sobolevNormSq (m : ℝ) (advectMode u u) := by
    have := hB.sum_le_tsum (freqBox N) fun k _ => sobolev_term_nonneg (m : ℝ) (advectMode u u) k
    simpa only [Real.rpow_natCast, sobolevNormSq] using this
  have h2 : -(2 * (∑ k ∈ freqBox N,
      ((sobolevWeight k ^ m : ℝ) : ℂ) * vecInner (galerkinNonlin N u u k) (u k)).re) ≤
      e * ∑ k ∈ freqBox N, sobolevWeight k ^ m * vecNormSq (advectMode u u k) +
        e⁻¹ * ∑ k ∈ freqBox N, sobolevWeight k ^ m * vecNormSq (u k) := by
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have e1 : vecInner (galerkinNonlin N u u k) (u k) = vecInner (advectMode u u k) (u k) := by
      simp only [galerkinNonlin, truncBox, if_pos hk, lerayMode]
      exact vecInner_lerayAt_of_div k _ _ (hD k)
    rw [e1, Complex.re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left (neg_two_re_vecInner_le he (advectMode u u k) (u k))
      (pow_nonneg (sobolevWeight_pos k).le m)
    linarith
  rw [sobolevNormSq_natCast_eq_sum hS m]
  exact h2.trans (by gcongr)

/-- **The differential inequality** `y' + ν z ≤ (K + ν h) y` with `K` chosen before `N` and `u`. -/
theorem galerkin_Hm_differential {nu : ℝ} (hnu : 0 < nu) {m : ℕ} (hm : 2 ≤ m) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (u₀ : Mode2) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      ∀ t, 0 ≤ t → sobolevNormSq 2 (u t) ≤ A →
      ∃ d : ℝ, HasDerivWithinAt (fun τ => sobolevNormSq (m : ℝ) (u τ)) d (Ici 0) t ∧
        d + nu * sobolevNormSq ((m + 1 : ℕ) : ℝ) (u t) ≤
          (K + nu * sobolevNormSq 3 (u t)) * sobolevNormSq (m : ℝ) (u t) := by
  obtain ⟨C, hC, hB⟩ := advectMode_tame_bound m hm
  have hCA : 0 < C * (A + 1) := by positivity
  refine ⟨2 * nu + C * (A + 1) / nu, by positivity, fun N u₀ u hsol t ht hA2 => ?_⟩
  obtain ⟨hS, -, hD⟩ := hsol.1 t ht
  refine ⟨_, (galerkin_weighted_hasDerivWithinAt hsol (fun k => sobolevWeight k ^ m) ht).congr
    (fun τ hτ => sobolevNormSq_natCast_eq_sum (hsol.1 τ hτ).1 m) (sobolevNormSq_natCast_eq_sum hS m), ?_⟩
  obtain ⟨hB1, hB2⟩ := hB (u t) (u t) (hS.memH _) (hS.memH _)
  have he : 0 < nu / (C * (A + 1)) := by positivity
  have hN := galerkin_Hm_nonlin_le hS hD m hB1 he
  have hsplit : ∑ k ∈ freqBox N, sobolevWeight k ^ m * freqNormSq k * vecNormSq (u t k) =
      sobolevNormSq ((m + 1 : ℕ) : ℝ) (u t) - sobolevNormSq (m : ℝ) (u t) := by
    rw [sobolevNormSq_natCast_eq_sum hS, sobolevNormSq_natCast_eq_sum hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    simp only [sobolevWeight]
    ring
  have hzy : sobolevNormSq (m : ℝ) (u t) ≤ sobolevNormSq ((m + 1 : ℕ) : ℝ) (u t) :=
    sobolevNormSq_mono (by push_cast; linarith) (hS.memH _)
  rw [hsplit]
  rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hB2
  have hy := sobolevNormSq_nonneg (m : ℝ) (u t)
  have hz := sobolevNormSq_nonneg ((m + 1 : ℕ) : ℝ) (u t)
  have hh := sobolevNormSq_nonneg 3 (u t)
  generalize sobolevNormSq (m : ℝ) (u t) = y at *
  generalize sobolevNormSq ((m + 1 : ℕ) : ℝ) (u t) = z at *
  generalize sobolevNormSq 3 (u t) = h at *
  have hpi : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have h1 : 2 * nu * (z - y) ≤ 2 * nu * (2 * Real.pi) ^ 2 * (z - y) := by
    have : 0 ≤ 2 * nu * (z - y) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : nu / (C * (A + 1)) * sobolevNormSq (m : ℝ) (advectMode (u t) (u t)) ≤ nu * (z + y * h) := by
    calc _ ≤ nu / (C * (A + 1)) * (C * ((A + 1) * z + (A + 1) * (y * h))) := by
          refine mul_le_mul_of_nonneg_left (hB2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)) he.le
          have a1 : sobolevNormSq 2 (u t) * z ≤ (A + 1) * z := mul_le_mul_of_nonneg_right (by linarith) hz
          have a2 : 0 ≤ A * (y * h) := by positivity
          linarith
      _ = _ := by field_simp
  rw [inv_div] at hN
  linarith

/-- **Grönwall** with an integrable coefficient: from `y' + ν z ≤ g y` follow a bound of `y` and one of `∫ z`. -/
theorem gronwall_integral_bound {nu T Y G : ℝ} (hT : 0 ≤ T) {y z g : ℝ → ℝ}
    (hyc : ContinuousOn y (Ici 0)) (hzc : ContinuousOn z (Ici 0)) (hgc : ContinuousOn g (Ici 0))
    (hy : ∀ t, 0 ≤ y t) (hz : ∀ t, 0 ≤ z t) (hg : ∀ t, 0 ≤ g t) (hnu : 0 ≤ nu) (hY : y 0 ≤ Y)
    (hG : ∫ t in (0 : ℝ)..T, g t ≤ G)
    (hd : ∀ t ∈ Icc 0 T, ∃ d, HasDerivWithinAt y d (Ici 0) t ∧ d + nu * z t ≤ g t * y t) :
    (∀ t ∈ Icc 0 T, y t ≤ Y * Real.exp G) ∧
      nu * ∫ t in (0 : ℝ)..T, z t ≤ Y + Y * Real.exp G * G := by
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have ext : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → Continuous fun t => f (max t 0) := fun hf =>
    hf.comp_continuous (by fun_prop) fun t => le_max_right t 0
  have hder : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → ∀ t, 0 ≤ t →
      HasDerivAt (fun x => ∫ τ in (0 : ℝ)..x, f (max τ 0)) (f t) t := fun {f} hf t ht => by
    have := ((ext hf).integral_hasStrictDerivAt 0 t).hasDerivAt
    simpa only [max_eq_left ht] using this
  have hint : ∀ f : ℝ → ℝ, ∫ τ in (0 : ℝ)..T, f (max τ 0) = ∫ τ in (0 : ℝ)..T, f τ := fun f =>
    intervalIntegral.integral_congr fun τ hτ => by
      rw [uIcc_of_le hT] at hτ
      simp only [max_eq_left hτ.1]
  have hY0 : 0 ≤ Y := (hy 0).trans hY
  set I : ℝ → ℝ := fun x => ∫ τ in (0 : ℝ)..x, g (max τ 0) with hI
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hImono : MonotoneOn I (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht => (hder hgc t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hder hgc t (interior_subset ht).1).hasDerivWithinAt) (fun t _ => hg t)
  have hIT : I T ≤ G := by rw [hI]; simpa only [hint g] using hG
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  choose! d hd1 hd2 using hd
  have hanti : AntitoneOn (fun t => y t * Real.exp (-I t)) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => d t * Real.exp (-I t) + y t * (Real.exp (-I t) * -g t)) ?_ ?_ ?_
    · exact (hyc.mono hsub).mul fun t ht =>
        (hder hgc t ht.1).neg.exp.continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact ((hd1 t ht').mono (interior_subset.trans hsub)).mul (hder hgc t ht'.1).neg.exp.hasDerivWithinAt
    · intro t ht
      have h1 := hd2 t (interior_subset ht)
      have h2 : d t - g t * y t ≤ 0 := by linarith [mul_nonneg hnu (hz t)]
      have := mul_nonpos_of_nonpos_of_nonneg h2 (Real.exp_pos (-I t)).le
      linarith
  have hbd : ∀ t ∈ Icc 0 T, y t ≤ Y * Real.exp G := fun t ht => by
    have h1 : y t * Real.exp (-I t) ≤ y 0 * Real.exp (-I 0) := hanti h0T ht ht.1
    rw [hI0, neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)] at h1
    have h2 : I t ≤ G := (hImono ht hTT ht.2).trans hIT
    calc y t ≤ y 0 * Real.exp (I t) := h1
      _ ≤ Y * Real.exp G := by gcongr
  refine ⟨hbd, ?_⟩
  set P := Y * Real.exp G with hP
  have hP0 : 0 ≤ P := by positivity
  set J : ℝ → ℝ := fun x => ∫ τ in (0 : ℝ)..x, z (max τ 0) with hJ
  have hJ0 : J 0 = 0 := intervalIntegral.integral_same
  have hanti2 : AntitoneOn (fun t => y t + nu * J t - P * I t) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => d t + nu * z t - P * g t) ?_ ?_ ?_
    · exact ((hyc.mono hsub).add fun t ht =>
        ((hder hzc t ht.1).const_mul nu).continuousAt.continuousWithinAt).sub fun t ht =>
        ((hder hgc t ht.1).const_mul P).continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact (((hd1 t ht').mono (interior_subset.trans hsub)).add
        ((hder hzc t ht'.1).const_mul nu).hasDerivWithinAt).sub
        ((hder hgc t ht'.1).const_mul P).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have := mul_le_mul_of_nonneg_left (hbd t ht') (hg t)
      linarith [hd2 t ht']
  have h := hanti2 h0T hTT hT
  simp only [hI0, hJ0, mul_zero, add_zero, sub_zero] at h
  have hJT : J T = ∫ τ in (0 : ℝ)..T, z τ := hint z
  rw [← hJT]
  linarith [hy T, mul_le_mul_of_nonneg_left hIT hP0]

/-- The case `m ≥ 2` of L9. -/
theorem galerkin_Hm_bound_of_two_le {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : RapidDecay u₀)
    {m : ℕ} (hm : 2 ≤ m) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq (m : ℝ) (u t) ≤ M) ∧
      (∫ t in Icc 0 T, sobolevNormSq ((m + 1 : ℕ) : ℝ) (u t)) ≤ M := by
  obtain ⟨A, hA, hH2⟩ := galerkin_H2_bound hnu (by simpa using hu₀ 2) T hT
  obtain ⟨K, hK, hdiff⟩ := galerkin_Hm_differential hnu hm hA
  set Y := sobolevNormSq (m : ℝ) u₀ with hYdef
  have hY : 0 ≤ Y := sobolevNormSq_nonneg _ _
  set G := K * T + nu * A with hGdef
  have hG : 0 ≤ G := by positivity
  set P := Y * Real.exp G with hPdef
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ (Y + P * G) / nu := by positivity
  refine ⟨P + (Y + P * G) / nu, by positivity, fun N u hsol => ?_⟩
  obtain ⟨hb, hi⟩ := hH2 N u hsol
  have hc := galerkin_sobolevNormSq_continuousOn hsol
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hint : ∫ t in (0 : ℝ)..T, (K + nu * sobolevNormSq 3 (u t)) ≤ G := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((((hc 3).mono hsub).intervalIntegrable_of_Icc hT).const_mul nu), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      smul_eq_mul, sub_zero]
    linarith [mul_le_mul_of_nonneg_left hi hnu.le]
  obtain ⟨h1, h2⟩ := gronwall_integral_bound (Y := Y) (G := G) hT (hc m) (hc ((m + 1 : ℕ) : ℝ))
    (g := fun t => K + nu * sobolevNormSq 3 (u t)) (continuousOn_const.add ((hc 3).const_smul nu))
    (fun t => sobolevNormSq_nonneg _ _) (fun t => sobolevNormSq_nonneg _ _)
    (fun t => add_nonneg hK (mul_nonneg hnu.le (sobolevNormSq_nonneg _ _))) hnu.le
    (galerkin_sobolevNormSq_zero_le hsol (hu₀ m)) hint
    (fun t ht => hdiff N u₀ u hsol t ht.1 (hb t ht))
  refine ⟨fun t ht => (h1 t ht).trans (le_add_of_nonneg_right hQ), ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  refine le_trans ?_ (le_add_of_nonneg_left hP)
  rw [le_div_iff₀ hnu, mul_comm]
  exact h2

/-- **L9:** Uniform-in-`N` `L^∞_t H^m_x ∩ L²_t H^{m+1}_x` bound for every `m ≥ 2` by induction on `m`
(using L3c tame product, L8 base case, and linear Grönwall). -/
theorem galerkin_Hm_bound {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : RapidDecay u₀)
    (m : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq (m : ℝ) (u t) ≤ M) ∧
      (∫ t in Icc 0 T, sobolevNormSq ((m + 1 : ℕ) : ℝ) (u t)) ≤ M := by
  obtain ⟨M, hM, h⟩ := galerkin_Hm_bound_of_two_le hnu hu₀ (le_max_right m 2) T hT
  refine ⟨M, hM, fun N u hsol => ?_⟩
  obtain ⟨h1, h2⟩ := h N u hsol
  have hc := galerkin_sobolevNormSq_continuousOn hsol
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hle : m ≤ max m 2 := le_max_left m 2
  refine ⟨fun t ht => (sobolevNormSq_mono (by exact_mod_cast hle) ((hsol.1 t ht.1).1.memH _)).trans (h1 t ht),
    le_trans ?_ h2⟩
  exact setIntegral_mono_on (((hc _).mono hsub).integrableOn_Icc) (((hc _).mono hsub).integrableOn_Icc)
    measurableSet_Icc fun t ht =>
      sobolevNormSq_mono (by exact_mod_cast Nat.succ_le_succ hle) ((hsol.1 t ht.1).1.memH _)

end LeanBoard.NS2D
