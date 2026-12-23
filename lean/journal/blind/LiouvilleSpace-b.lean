import Mathlib

open ContDiff
open scoped Laplacian

namespace LiouvilleSpace

open MeasureTheory Filter Topology

lemma sq_pos_part (s : ℝ) : HasDerivAt (fun s : ℝ => (max 0 s) ^ 2) (2 * max 0 s) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    simp [max_eq_left (le_of_lt (Set.mem_Iio.1 ht))]
  · subst h
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Tendsto (fun t : ℝ => max 0 t) (𝓝[≠] 0) (𝓝 (2 * max 0 0)) := by
      have : Continuous (fun t : ℝ => max 0 t) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h1.congr fun t => ?_
    rcases le_total t 0 with ht | ht
    · simp [max_eq_left ht]
    · rcases eq_or_lt_of_le ht with h0 | h0
      · simp [← h0]
      · simp only [zero_add, max_eq_right ht, max_self, smul_eq_mul]
        field_simp
        try ring
  · rw [max_eq_right h.le]
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [max_eq_right (le_of_lt (Set.mem_Ioi.1 ht))]

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The weight. -/
noncomputable def w (z : E) : ℝ := max 0 (1 - ‖z‖ ^ 2)

lemma w_cont : Continuous (w (n := n)) := by unfold w; fun_prop

lemma w_nonneg (z : E) : 0 ≤ w z := le_max_left _ _

lemma w_le (z : E) : w z ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg ‖z‖])

lemma w_zero {z : E} (h : 1 ≤ ‖z‖) : w z = 0 := max_eq_left (by nlinarith)

lemma w_supp : HasCompactSupport (w (n := n)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun z hz => w_zero (by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le)

lemma w_int_pos : 0 < ∫ z : E, w z :=
  w_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero w_supp w_nonneg (x := 0) (by simp [w])

lemma w2_deriv (z : E) :
    HasFDerivAt (fun z : E => w z ^ 2) ((-4 * w z) • innerSL ℝ z) z := by
  have h1 : HasFDerivAt (fun z : E => 1 - ‖z‖ ^ 2) (-(2 • innerSL ℝ z)) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
  have := (sq_pos_part (1 - ‖z‖ ^ 2)).comp_hasFDerivAt z h1
  refine this.congr_fderiv ?_
  ext v
  simp [w]
  ring

lemma parts {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, Δ f x = 0) (x : E) (r : ℝ) :
    ∫ z : E, fderiv ℝ f (x + r • z) z * w z = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hf1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd (z : E) : HasFDerivAt (fun z : E => x + r • z) (r • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul r).const_add x
  have hc1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by simp)
  have hw := w_cont (n := n)
  have hG (i : Fin n) (z : E) : HasFDerivAt (fun z : E => fderiv ℝ f (x + r • z) (b i))
      (r • (fderiv ℝ (fderiv ℝ f) (x + r • z)).flip (b i)) z := by
    have h := ((hf1.differentiable (by simp)) (x + r • z)).hasFDerivAt.comp z (hd z)
    have h' := h.clm_apply (hasFDerivAt_const (b i) z)
    refine h'.congr_fderiv ?_
    ext v
    simp
  have hs2 : HasCompactSupport (fun z : E => w z ^ 2) := by
    simp only [pow_two]
    exact (w_supp (n := n)).mul_left (f := w)
  have key (i : Fin n) : ∫ z : E, r * (fderiv ℝ (fderiv ℝ f) (x + r • z) (b i) (b i)) * w z ^ 2
      = ∫ z : E, 4 * (fderiv ℝ f (x + r • z) (b i) * (z i * w z)) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
      (f := fun z : E => fderiv ℝ f (x + r • z) (b i)) (g := fun z : E => w z ^ 2) (v := b i)
      ?_ ?_ ?_ (fun z _ => (hG i z).differentiableAt) (fun z _ => (w2_deriv z).differentiableAt)
    · simp only [(hG i _).fderiv, (w2_deriv _).fderiv] at h
      rw [← neg_inj, ← integral_neg (f := fun z : E => 4 * _)]
      convert h.symm using 1
      · simp
      · congr 1
        ext z
        simp [b, EuclideanSpace.inner_single_right]
        ring
    · simp only [(hG i _).fderiv]
      refine Continuous.integrable_of_hasCompactSupport ?_ hs2.mul_left
      change Continuous fun z : E =>
        r * (fderiv ℝ (fderiv ℝ f) (x + r • z) (b i) (b i)) * w z ^ 2
      fun_prop
    · simp only [(w2_deriv _).fderiv]
      change Integrable fun z : E => fderiv ℝ f (x + r • z) (b i) * (-4 * w z * inner ℝ z (b i))
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        w_supp.mul_left.mul_right.mul_left
    · refine Continuous.integrable_of_hasCompactSupport ?_ hs2.mul_left
      fun_prop
  have hI1 (i : Fin n) : Integrable (fun z : E =>
      r * (fderiv ℝ (fderiv ℝ f) (x + r • z) (b i) (b i)) * w z ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hs2.mul_left
  have hI2 (i : Fin n) : Integrable (fun z : E =>
      4 * (fderiv ℝ f (x + r • z) (b i) * (z i * w z))) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) w_supp.mul_left.mul_left.mul_left
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun i _ => key i
  rw [← integral_finsetSum _ fun i _ => hI1 i, ← integral_finsetSum _ fun i _ => hI2 i] at hsum
  have e1 (z : E) : ∑ i, r * (fderiv ℝ (fderiv ℝ f) (x + r • z) (b i) (b i)) * w z ^ 2 = 0 := by
    have := hΔ (x + r • z)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b] at this
    simp only [iteratedFDeriv_two_apply] at this
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp at this
    simp [this]
  have e2 (z : E) : ∑ i, 4 * (fderiv ℝ f (x + r • z) (b i) * (z i * w z))
      = 4 * (fderiv ℝ f (x + r • z) z * w z) := by
    have hz : ∑ i, z i • b i = z := by simpa [b] using b.sum_repr z
    have hz' := congrArg (fderiv ℝ f (x + r • z)) hz
    rw [map_sum] at hz'
    rw [← hz', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  simp only [e1, e2, integral_zero, integral_const_mul] at hsum
  linarith

lemma mean {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, Δ f x = 0) (x : E) (r : ℝ) :
    ∫ z : E, f (x + r • z) * w z = f x * ∫ z : E, w z := by
  have hc : Continuous f := hf.continuous
  have hc1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hw := w_cont (n := n)
  have hD (r : ℝ) : HasDerivAt (fun r : ℝ => ∫ z : E, f (x + r • z) * w z) 0 r := by
    rw [← parts hf hΔ x r]
    obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
      (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn
      (f := fun p : ℝ × E => fderiv ℝ f (x + p.1 • p.2) p.2) (by fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
      (F := fun s z => f (x + s • z) * w z) (F' := fun s z => fderiv ℝ f (x + s • z) z * w z)
      (bound := fun z => C * w z)
      (Metric.ball_mem_nhds r one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact .of_forall fun s => (by fun_prop : Continuous _).aestronglyMeasurable
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) w_supp.mul_left
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
    · refine .of_forall fun z s hs => ?_
      rw [norm_mul, Real.norm_of_nonneg (w_nonneg z)]
      by_cases hz : ‖z‖ ≤ 1
      · exact mul_le_mul_of_nonneg_right
          (hC (s, z) ⟨Metric.ball_subset_closedBall hs, by simpa using hz⟩) (w_nonneg z)
      · simp [w_zero (not_le.1 hz).le]
    · exact (w_cont.integrable_of_hasCompactSupport w_supp).const_mul C
    · refine .of_forall fun z s _ => ?_
      have h1 : HasDerivAt (fun s : ℝ => x + s • z) z s := by
        simpa using ((hasDerivAt_id s).smul_const z).const_add x
      exact (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1).mul_const _
  have := is_const_of_deriv_eq_zero (fun r => (hD r).differentiableAt) (fun r => (hD r).deriv) r 0
  simpa [integral_const_mul] using this

/-- A smooth function on `n`-dimensional space whose Laplacian is 0 everywhere, and which is bounded, is constant. -/
theorem liouville_space {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, Δ f x = 0)
    (hb : ∃ M, ∀ x, |f x| ≤ M) : ∀ x y, f x = f y := by
  intro x y
  obtain ⟨M, hM⟩ := hb
  have hc : Continuous f := hf.continuous
  have hw := w_cont (n := n)
  set v := x - y
  let e : ℕ → EuclideanSpace ℝ (Fin n) := fun k => ((k : ℝ) + 1)⁻¹ • v
  have hwi := (w_cont (n := n)).integrable_of_hasCompactSupport (μ := volume) w_supp
  have hlim : Tendsto (fun k => ∫ z, M * |w z - w (z + e k)|) atTop (𝓝 0) := by
    have he : Tendsto e atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
      simpa [e] using this
    have := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun k z => M * |w z - w (z + e k)|) (f := fun _ => (0 : ℝ))
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + ‖v‖)).indicator fun _ => |M|)
      (fun k => (by fun_prop : Continuous _).aestronglyMeasurable)
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne))
      (fun k => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · simpa using this
    · by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + ‖v‖)
      · rw [Set.indicator_of_mem hz, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [w_nonneg z, w_le z, w_nonneg (z + e k), w_le (z + e k)]
      · rw [Set.indicator_of_notMem hz]
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        have h1 : ‖e k‖ ≤ ‖v‖ := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))
        have h2 : ‖z‖ ≤ ‖z + e k‖ + ‖e k‖ := by simpa using norm_sub_le (z + e k) (e k)
        rw [w_zero (by linarith [norm_nonneg v]), w_zero (z := z + e k) (by linarith)]
        simp
    · have h1 : Tendsto (fun k => w (z + e k)) atTop (𝓝 (w z)) := by
        simpa [Function.comp_def] using (hw.tendsto (z + 0)).comp (he.const_add z)
      simpa using ((h1.const_sub (w z)).abs).const_mul M
  have hle (k : ℕ) : |f x - f y| * ∫ z : EuclideanSpace ℝ (Fin n), w z
      ≤ ∫ z, M * |w z - w (z + e k)| := by
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1 := mean hf hΔ x ((k : ℝ) + 1)
    have h2 := mean hf hΔ y ((k : ℝ) + 1)
    rw [← integral_add_right_eq_self _ (e k)] at h2
    have h3 (z : EuclideanSpace ℝ (Fin n)) : y + ((k : ℝ) + 1) • (z + e k)
        = x + ((k : ℝ) + 1) • z := by
      simp only [e, smul_add, smul_inv_smul₀ hk, v]
      abel
    simp only [h3] at h2
    have i1 : Integrable (fun z => f (x + ((k : ℝ) + 1) • z) * w z) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) w_supp.mul_left
    have s2 : HasCompactSupport (fun z => w (z + e k)) :=
      w_supp.comp_homeomorph (Homeomorph.addRight (e k))
    have i2 : Integrable (fun z => f (x + ((k : ℝ) + 1) • z) * w (z + e k)) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) s2.mul_left
    rw [← abs_of_pos (w_int_pos (n := n)), ← abs_mul, sub_mul, ← h1, ← h2, ← integral_sub i1 i2]
    refine norm_integral_le_of_norm_le
      (f := fun z => f (x + ((k : ℝ) + 1) • z) * w z - f (x + ((k : ℝ) + 1) • z) * w (z + e k))
      (g := fun z => M * |w z - w (z + e k)|) (((hwi.sub
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) s2)).abs).const_mul M)
      (.of_forall fun z => ?_)
    change ‖f (x + ((k : ℝ) + 1) • z) * w z - f (x + ((k : ℝ) + 1) • z) * w (z + e k)‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have h0 := ge_of_tendsto' hlim hle
  have h1 : |f x - f y| ≤ 0 := by
    by_contra h
    exact absurd h0 (not_le.2 (mul_pos (not_le.1 h) w_int_pos))
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

end LiouvilleSpace
