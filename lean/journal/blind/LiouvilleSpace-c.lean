import Mathlib

open ContDiff
open scoped Laplacian

namespace LiouvilleSpace

open MeasureTheory Metric Filter Topology

lemma hasDerivAt_max_sq (s : ℝ) : HasDerivAt (fun t : ℝ => (max t 0) ^ 2) (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have : (fun t : ℝ => (max t 0) ^ 2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      simp [max_eq_right (le_of_lt (by simpa using ht))]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [hasDerivAt_iff_isLittleO]
    simp only [max_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rcases le_total t 0 with h | h <;> simp [h]
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
  · have : (fun t : ℝ => (max t 0) ^ 2) =ᶠ[𝓝 s] fun t => t ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [max_eq_left (le_of_lt (by simpa using ht))]
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_pow 2 s).congr_of_eventuallyEq this

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The weight. -/
noncomputable def φ (y : EuclideanSpace ℝ (Fin n)) : ℝ := max (1 - ‖y‖ ^ 2) 0
/-- Its potential: the gradient of `ψ` at `y` is `φ y • y`. -/
noncomputable def ψ (y : EuclideanSpace ℝ (Fin n)) : ℝ := -(1 / 4) * (max (1 - ‖y‖ ^ 2) 0) ^ 2

lemma φ_cont : Continuous (φ (n := n)) := by unfold φ; fun_prop

lemma φ_zero {y : E} (h : y ∉ closedBall (0 : E) 1) : φ y = 0 := by
  have h : 1 < ‖y‖ := by simpa using h
  exact max_eq_right (by nlinarith)

lemma φ_nonneg (y : E) : 0 ≤ φ y := le_max_right _ _
lemma φ_le (y : E) : φ y ≤ 1 := max_le (by nlinarith [sq_nonneg ‖y‖]) zero_le_one

lemma φ_supp : HasCompactSupport (φ (n := n)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun _ h => φ_zero h

lemma ψ_supp : HasCompactSupport (ψ (n := n)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun y h => by
    have := φ_zero h
    unfold φ at this
    simp [ψ, this]

lemma ψ_deriv (y : E) : HasFDerivAt ψ (φ y • innerSL ℝ y) y := by
  have h1 : HasFDerivAt (fun y : E => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1
  have h2 := ((hasDerivAt_max_sq (1 - ‖y‖ ^ 2)).comp_hasFDerivAt y h1).const_mul (-(1 / 4))
  refine h2.congr_fderiv ?_
  ext v
  simp [φ]
  ring

lemma φ_int_pos : 0 < ∫ y : E, φ y := by
  refine φ_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero φ_supp φ_nonneg (x := 0) ?_
  simp [φ]

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}

lemma flux_zero (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, Δ f x = 0) (x : E) (R : ℝ) :
    ∫ y : E, fderiv ℝ f (x + R • y) y * φ y = 0 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  have hG (i : Fin n) (y : E) : HasFDerivAt (fun y : E => fderiv ℝ f (x + R • y) (e i))
      (R • (fderiv ℝ (fderiv ℝ f) (x + R • y)).flip (e i)) y := by
    have h1 : HasFDerivAt (fun y : E => x + R • y) (R • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id y).const_smul R).const_add x
    have h2 := ((hf1.differentiable one_ne_zero (x + R • y)).hasFDerivAt.comp y h1).clm_apply
      (hasFDerivAt_const (e i) y)
    refine h2.congr_fderiv ?_
    ext v
    simp
  have hψc : Continuous (ψ (n := n)) := by unfold ψ; fun_prop
  have hφc := φ_cont (n := n)
  have hfc := hf1.continuous
  have hc1 (i : Fin n) : Continuous fun y : E => fderiv ℝ f (x + R • y) (e i) := by fun_prop
  have hc2 (i : Fin n) : Continuous fun y : E =>
      fderiv ℝ (fderiv ℝ f) (x + R • y) (e i) (e i) := by fun_prop
  have hI1 (i : Fin n) : Integrable fun y : E =>
      fderiv ℝ f (x + R • y) (e i) * (φ y * inner ℝ y (e i)) :=
    ((hc1 i).mul (by fun_prop)).integrable_of_hasCompactSupport
      ((φ_supp.mul_right).mul_left)
  have hI2 (i : Fin n) : Integrable fun y : E =>
      R * fderiv ℝ (fderiv ℝ f) (x + R • y) (e i) (e i) * ψ y :=
    ((continuous_const.mul (hc2 i)).mul hψc).integrable_of_hasCompactSupport ψ_supp.mul_left
  have hibp (i : Fin n) : ∫ y : E, fderiv ℝ f (x + R • y) (e i) * (φ y * inner ℝ y (e i)) =
      -∫ y : E, R * fderiv ℝ (fderiv ℝ f) (x + R • y) (e i) (e i) * ψ y := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
      (f := fun y : E => fderiv ℝ f (x + R • y) (e i)) (g := ψ) (v := e i)
      (by simpa [(hG i _).fderiv] using hI2 i)
      (by simpa [(ψ_deriv _).fderiv] using hI1 i)
      (((hc1 i).mul hψc).integrable_of_hasCompactSupport ψ_supp.mul_left)
      (fun y _ => (hG i y).differentiableAt) (fun y _ => (ψ_deriv y).differentiableAt)
    simpa [(hG i _).fderiv, (ψ_deriv _).fderiv] using this
  calc ∫ y : E, fderiv ℝ f (x + R • y) y * φ y
      = ∫ y : E, ∑ i, fderiv ℝ f (x + R • y) (e i) * (φ y * inner ℝ y (e i)) := by
        congr 1; ext y
        conv_lhs => rw [← e.sum_repr y]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, e.repr_apply_apply, real_inner_comm, smul_eq_mul, e.sum_repr]
        ring
    _ = -∫ y : E, ∑ i, R * fderiv ℝ (fderiv ℝ f) (x + R • y) (e i) (e i) * ψ y := by
        rw [integral_finsetSum _ fun i _ => hI1 i, integral_finsetSum _ fun i _ => hI2 i,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => hibp i
    _ = 0 := by
        rw [neg_eq_zero]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        have := hΔ (x + R • y)
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e] at this
        simp only [iteratedFDeriv_two_apply] at this
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        simp at this
        simp [this]

lemma mean_deriv (hf : ContDiff ℝ ∞ f) (x : E) (R : ℝ) :
    HasDerivAt (fun R : ℝ => ∫ y : E, f (x + R • y) * φ y)
      (∫ y : E, fderiv ℝ f (x + R • y) y * φ y) R := by
  have hf1 : Continuous (fderiv ℝ f) := (hf.continuous_fderiv (by simp))
  have hfc := hf.continuous
  have hφc := φ_cont (n := n)
  have hc : Continuous fun p : ℝ × E => fderiv ℝ f (x + p.1 • p.2) p.2 * φ p.2 := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall R 1).prod
    (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := fun (R : ℝ) (y : E) => f (x + R • y) * φ y)
    (F' := fun (R : ℝ) (y : E) => fderiv ℝ f (x + R • y) y * φ y)
    (bound := (closedBall (0 : E) 1).indicator fun _ => C)
    (closedBall_mem_nhds R one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun R => (by fun_prop : Continuous _).aestronglyMeasurable
  · exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport φ_supp.mul_left
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · refine Eventually.of_forall fun y r hr => ?_
    by_cases hy : y ∈ closedBall (0 : E) 1
    · rw [Set.indicator_of_mem hy]
      exact hC (r, y) ⟨hr, hy⟩
    · simp [Set.indicator_of_notMem hy, φ_zero hy]
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  · refine Eventually.of_forall fun y r _ => ?_
    have h1 : HasDerivAt (fun r : ℝ => x + r • y) y r := by
      simpa using ((hasDerivAt_id r).smul_const y).const_add x
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h1).mul_const _

lemma mean_eq (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, Δ f x = 0) (x : E) (R : ℝ) :
    ∫ y : E, f (x + R • y) * φ y = f x * ∫ y : E, φ y := by
  have h (R : ℝ) := flux_zero hf hΔ x R ▸ mean_deriv hf x R
  have := is_const_of_deriv_eq_zero (fun R => (h R).differentiableAt) (fun R => (h R).deriv) R 0
  simpa [integral_const_mul] using this

lemma shift_tendsto : Tendsto (fun h : E => ∫ y : E, |φ (y + h) - φ y|) (𝓝 0) (𝓝 0) := by
  have hφc := φ_cont (n := n)
  have : ContinuousAt (fun h : E => ∫ y : E, |φ (y + h) - φ y|) 0 := by
    refine continuousAt_of_dominated (bound := (closedBall (0 : E) 2).indicator fun _ => 1)
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun h => (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds (0 : E) one_pos] with h hh
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ closedBall (0 : E) 2
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_abs, abs_le]
        constructor <;> linarith [φ_nonneg y, φ_nonneg (y + h), φ_le y, φ_le (y + h)]
      · have hy' : 2 < ‖y‖ := by simpa using hy
        have hh' : ‖h‖ ≤ 1 := by simpa using hh
        have h3 : ‖y‖ ≤ ‖y + h‖ + ‖h‖ := by simpa using norm_sub_le (y + h) h
        rw [φ_zero (y := y) (by simp; linarith), φ_zero (y := y + h) (by simp; linarith)]
        simp [Set.indicator_of_notMem hy]
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
    · exact Eventually.of_forall fun y => (by fun_prop : Continuous _).continuousAt
  simpa [ContinuousAt] using this

/-- A smooth function on `n`-dimensional space whose Laplacian is 0 everywhere, and which is bounded, is constant. -/
theorem liouville_space {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, Δ f x = 0)
    (hb : ∃ M, ∀ x, |f x| ≤ M) : ∀ x y, f x = f y := by
  obtain ⟨M, hM⟩ := hb
  intro x x'
  have hφc := φ_cont (n := n)
  have hfc := hf.continuous
  set c := ∫ y : EuclideanSpace ℝ (Fin n), φ y with hc
  have hcpos : 0 < c := φ_int_pos
  have key (k : ℕ) : |f x * c - f x' * c| ≤
      M * ∫ y, |φ (y + ((k : ℝ) + 1)⁻¹ • (x' - x)) - φ y| := by
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    set h := ((k : ℝ) + 1)⁻¹ • (x' - x) with hh
    have hs : HasCompactSupport fun y => φ (y + h) := φ_supp.comp_homeomorph (Homeomorph.addRight h)
    have e1 : f x * c = ∫ y, f (x' + ((k : ℝ) + 1) • y) * φ (y + h) := by
      rw [← mean_eq hf hΔ x ((k : ℝ) + 1), ← integral_add_right_eq_self _ h]
      congr 1; ext y
      rw [smul_add, hh, smul_inv_smul₀ hk]
      congr 2; abel
    rw [e1, ← mean_eq hf hΔ x' ((k : ℝ) + 1), ← integral_sub, ← integral_const_mul,
      ← Real.norm_eq_abs]
    · refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun y => ?_)
      · refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).const_mul M
        exact (hs.sub φ_supp).norm
      · rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport hs.mul_left
    · exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport φ_supp.mul_left
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ • (x' - x)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (x' - x)
  have h0 : |f x * c - f x' * c| ≤ M * 0 :=
    ge_of_tendsto' ((shift_tendsto.comp hlim).const_mul M) key
  rw [mul_zero] at h0
  exact mul_right_cancel₀ hcpos.ne' (sub_eq_zero.1 (abs_nonpos_iff.1 h0))

end LiouvilleSpace
