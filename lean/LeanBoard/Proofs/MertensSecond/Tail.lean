import Mathlib

open Finset MeasureTheory Real

namespace Mertens

/-- Summation by parts: if `∑ c k` up to `t` is `log t` up to `K`, then `∑ c k / log k` over `(a, b]` is
`log (log b) - log (log a)` up to `2 K / log a`. -/
theorem abs_sum_div_log_sub_le {c : ℕ → ℝ} {K : ℝ} (hK : ∀ t : ℝ, 1 ≤ t → |∑ k ∈ Icc 0 ⌊t⌋₊, c k - log t| ≤ K)
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log k)⁻¹ * c k - (log (log b) - log (log a))| ≤ 2 * K / log a := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := by linarith
  have la : 0 < log a := log_pos ha1
  have lb : 0 < log b := log_pos hb1
  have hlt : ∀ t ∈ Set.Icc a b, 0 < log t := fun t ht => log_pos (by linarith [ht.1])
  have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (log s)⁻¹) (-(t⁻¹ / log t ^ 2)) t := by
    intro t ht
    have h := (hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).inv (hlt t ht).ne'
    rwa [neg_div] at h
  have cont : ContinuousOn (fun t => t⁻¹ / log t ^ 2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_inv₀.mono fun t ht => ?_) ((continuousOn_log.mono fun t ht => ?_).pow 2)
      fun t ht => (pow_pos (hlt t ht) 2).ne'
    · exact (by linarith [ht.1] : t ≠ 0)
    · exact (by linarith [ht.1] : t ≠ 0)
  have iw : IntegrableOn (fun t => t⁻¹ / log t ^ 2) (Set.Icc a b) := cont.integrableOn_Icc
  have eqd : Set.EqOn (deriv fun s => (log s)⁻¹) (fun t => -(t⁻¹ / log t ^ 2)) (Set.Icc a b) :=
    fun t ht => (hd t ht).deriv
  have parts := sum_mul_eq_sub_sub_integral_mul c (f := fun s => (log s)⁻¹) (by linarith) hab
    (fun t ht => (hd t ht).differentiableAt) ((integrableOn_congr_fun eqd measurableSet_Icc).2 iw.neg)
  have iwS : IntegrableOn (fun t => t⁻¹ / log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc c (by linarith) iw).mono_set Set.Ioc_subset_Icc_self
  have cl : ContinuousOn (fun t => t⁻¹ / log t) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_inv₀.mono fun t ht => ?_) (continuousOn_log.mono fun t ht => ?_)
      fun t ht => (hlt t ht).ne'
    · exact (by linarith [ht.1] : t ≠ 0)
    · exact (by linarith [ht.1] : t ≠ 0)
  have il : IntegrableOn (fun t => t⁻¹ / log t) (Set.Ioc a b) :=
    cl.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have e1 : ∫ t in Set.Ioc a b, deriv (fun s => (log s)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc a b, t⁻¹ / log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [eqd (Set.Ioc_subset_Icc_self ht), neg_mul]
  have e2 : ∫ t in Set.Ioc a b, t⁻¹ / log t = log (log b) - log (log a) := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log ha1 hb1]
  have e3 : ∫ t in Set.Ioc a b, t⁻¹ / log t ^ 2 = (log a)⁻¹ - (log b)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log_sq ha1 hb1]
  have rest : |(∫ t in Set.Ioc a b, t⁻¹ / log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) - (log (log b) - log (log a))| ≤
      K * ((log a)⁻¹ - (log b)⁻¹) := by
    rw [← e2, ← integral_sub iwS il, ← e3, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((iw.mono_set Set.Ioc_subset_Icc_self).const_mul K) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_)
    have h0 := hlt t (Set.Ioc_subset_Icc_self ht)
    have t0 : 0 < t := by linarith [ht.1]
    have e : t⁻¹ / log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, c k - t⁻¹ / log t =
        t⁻¹ / log t ^ 2 * (∑ k ∈ Icc 0 ⌊t⌋₊, c k - log t) := by field_simp
    rw [e, norm_mul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK t (by linarith [ht.1])) (by positivity)
  have ra := abs_le.1 (hK a ha1.le)
  have rb := abs_le.1 (hK b hb1.le)
  have sa : (log a)⁻¹ * ∑ k ∈ Icc 0 ⌊a⌋₊, c k = 1 + (log a)⁻¹ * (∑ k ∈ Icc 0 ⌊a⌋₊, c k - log a) := by
    field_simp; ring
  have sb : (log b)⁻¹ * ∑ k ∈ Icc 0 ⌊b⌋₊, c k = 1 + (log b)⁻¹ * (∑ k ∈ Icc 0 ⌊b⌋₊, c k - log b) := by
    field_simp; ring
  have ia : 0 < (log a)⁻¹ := inv_pos.2 la
  have ib : 0 < (log b)⁻¹ := inv_pos.2 lb
  have a1 := mul_le_mul_of_nonneg_left ra.1 ia.le
  have a2 := mul_le_mul_of_nonneg_left ra.2 ia.le
  have b1 := mul_le_mul_of_nonneg_left rb.1 ib.le
  have b2 := mul_le_mul_of_nonneg_left rb.2 ib.le
  rw [parts, e1, sa, sb, div_eq_mul_inv]
  have r := abs_le.1 rest
  rw [abs_le]
  constructor <;> nlinarith [r.1, r.2]

end Mertens
