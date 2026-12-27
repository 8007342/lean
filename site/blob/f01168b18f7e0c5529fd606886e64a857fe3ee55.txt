import Mathlib
import LeanBoard.NS3D.LocalH2

/-!
# X1: one existence time in `H²` for all starts with a bounded norm

`galerkin3_local_H2_bound` gives a time for each start. Here the time and the bound depend only on `ν` and on an upper
bound `R` of `|u₀|²_{H²}`. The comparison argument stands alone (`barrier_bound`) with a free power, so that
`LocalH1.lean` can use it again. Statements: `LeanBoard/Drafts/NSExtend.lean`; plan: `plan/ns-next.md`, Phase 2.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

/-- **The barrier.** If `y' + a z ≤ K (1 + y)^(n+1)` and `y 0 ≤ R`, then `1 + y ≤ 2 (1 + R)` as long as
`n K t ≤ (1 + R)^(-n) / 2`, and the integral of `z` up to that time is bounded as well. -/
theorem barrier_bound {n : ℕ} (hn : 1 ≤ n) {a K R T : ℝ} (ha : 0 < a) (hK : 0 < K) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hTn : n * K * T ≤ ((1 + R) ^ n)⁻¹ / 2) {y z : ℝ → ℝ} (hyc : ContinuousOn y (Ici 0))
    (hzc : ContinuousOn z (Ici 0)) (hy : ∀ t, 0 ≤ y t) (hz : ∀ t, 0 ≤ z t) (hy0 : y 0 ≤ R)
    (hd : ∀ t, 0 ≤ t → ∃ y' : ℝ, HasDerivWithinAt y y' (Ici 0) t ∧ y' ≤ K * (1 + y t) ^ (n + 1) - a * z t) :
    (∀ t ∈ Icc 0 T, 1 + y t ≤ 2 * (1 + R)) ∧
      (∫ t in Icc 0 T, z t) ≤ (R + T * (K * (2 * (1 + R)) ^ (n + 1))) / a := by
  choose! y' hder hle using hd
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hpos : ∀ t, 0 < 1 + y t := fun t => by linarith [hy t]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- `(1 + y)^(-n) + n K t` does not decrease
  have hZder : ∀ t, 0 ≤ t → HasDerivWithinAt (fun τ => ((1 + y τ) ^ (m + 1))⁻¹ + (m + 1 : ℕ) * K * τ)
      (-(((m + 1 : ℕ) : ℝ) * (1 + y t) ^ m * y' t) / ((1 + y t) ^ (m + 1)) ^ 2 + (m + 1 : ℕ) * K * 1) (Ici 0) t :=
    fun t ht => ((((hder t ht).const_add 1).fun_pow (m + 1)).fun_inv (pow_pos (hpos t) _).ne').add
      ((hasDerivWithinAt_id t _).const_mul _)
  have hmono : MonotoneOn (fun τ => ((1 + y τ) ^ (m + 1))⁻¹ + (m + 1 : ℕ) * K * τ) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun t ht => (hZder t ht).continuousWithinAt)
      (fun t ht => (hZder t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have hp := hpos t
    have h1 : ((m + 1 : ℕ) : ℝ) * (1 + y t) ^ m * y' t / ((1 + y t) ^ (m + 1)) ^ 2 ≤ (m + 1 : ℕ) * K := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : y' t ≤ K * (1 + y t) ^ (m + 1 + 1) := by
        linarith [hle t (interior_subset ht), mul_nonneg ha.le (hz t)]
      calc _ ≤ ((m + 1 : ℕ) : ℝ) * (1 + y t) ^ m * (K * (1 + y t) ^ (m + 1 + 1)) := by gcongr
        _ = _ := by ring
    rw [neg_div]
    linarith
  have hbound : ∀ t ∈ Icc 0 T, 1 + y t ≤ 2 * (1 + R) := fun t ht => by
    have hp := hpos t
    have h1 := hmono self_mem_Ici ht.1 ht.1
    simp only [mul_zero, add_zero] at h1
    have h2 : ((1 + R) ^ (m + 1))⁻¹ ≤ ((1 + y 0) ^ (m + 1))⁻¹ :=
      inv_anti₀ (pow_pos (hpos 0) _) (pow_le_pow_left₀ (hpos 0).le (by linarith) _)
    have h3 : ((m + 1 : ℕ) : ℝ) * K * t ≤ (m + 1 : ℕ) * K * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h4 : (2 * (1 + R) ^ (m + 1))⁻¹ ≤ ((1 + y t) ^ (m + 1))⁻¹ := by
      rw [mul_inv]
      linarith
    have h5 := (inv_le_inv₀ (by positivity) (by positivity)).1 h4
    refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (by positivity) (h5.trans ?_)
    rw [mul_pow]
    gcongr
    exact le_self_pow₀ one_le_two (Nat.succ_ne_zero m)
  refine ⟨hbound, ?_⟩
  have hzi : IntervalIntegrable z volume 0 T := (hzc.mono hsub).intervalIntegrable_of_Icc hT
  have hφ : IntervalIntegrable (fun t => K * (2 * (1 + R)) ^ (m + 1 + 1) - a * z t) volume 0 T :=
    intervalIntegrable_const.sub (hzi.const_mul a)
  have hI := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT (hyc.mono hsub)
    (fun t ht => (hder t ht.1.le).mono fun x hx => ht.1.le.trans (le_of_lt hx))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hφ) fun t ht => by
      have h1 := hle t ht.1.le
      have h2 : (1 + y t) ^ (m + 1 + 1) ≤ (2 * (1 + R)) ^ (m + 1 + 1) :=
        pow_le_pow_left₀ (hpos t).le (hbound t (Ioo_subset_Icc_self ht)) _
      linarith [mul_le_mul_of_nonneg_left h2 hK.le]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hzi.const_mul a), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at hI
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT, le_div_iff₀ ha]
  linarith [hy T]

/-- **X1:** M6 with one time and one bound for all starts with `|u₀|²_{H²} ≤ R`. -/
theorem galerkin3_local_H2_bound_uniform {nu : ℝ} (hnu : 0 < nu) (R : ℝ) :
    ∃ T M : ℝ, 0 < T ∧ 0 ≤ M ∧ ∀ u₀ : Mode3, MemH3 2 u₀ → sobolevNormSq3 2 u₀ ≤ R →
      ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
        (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M) ∧
        (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M := by
  obtain ⟨K, hK, hric⟩ := exists_riccati hnu
  have ha : 0 < nu * (2 * Real.pi) ^ 2 := by positivity
  have hS : 0 ≤ max R 0 := le_max_right _ _
  set S := max R 0
  set T : ℝ := ((1 + S) ^ 1)⁻¹ / 2 / K with hTdef
  have hT : 0 < T := by positivity
  set I : ℝ := (S + T * (K * (2 * (1 + S)) ^ (1 + 1))) / (nu * (2 * Real.pi) ^ 2)
  have hI : 0 ≤ I := by positivity
  refine ⟨T, 2 * (1 + S) + I, hT, by positivity, fun u₀ hu₀ hR N u hsol => ?_⟩
  obtain ⟨h1, h2⟩ := barrier_bound (n := 1) le_rfl ha hK hS hT.le
    (by rw [hTdef]; apply le_of_eq; push_cast; field_simp)
    (galerkin3_sobolevNormSq3_continuousOn hsol 2) (galerkin3_sobolevNormSq3_continuousOn hsol 3)
    (fun t => sobolevNormSq3_nonneg _ _) (fun t => sobolevNormSq3_nonneg _ _)
    ((galerkin3_sobolevNormSq3_zero_le hsol hu₀).trans (hR.trans (le_max_left _ _))) (hric N u₀ u hsol)
  exact ⟨fun t ht => by linarith [h1 t ht], h2.trans (by linarith)⟩

end LeanBoard.NS3D
