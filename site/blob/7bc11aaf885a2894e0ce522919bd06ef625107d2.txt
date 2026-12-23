import Mathlib

open ContDiff
open scoped Laplacian

namespace LiouvilleSpace

open MeasureTheory Filter Topology

/-- The weight `max 0 (1 - |y|²)`. -/
noncomputable def phi {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ := max 0 (1 - ‖y‖ ^ 2)

/-- A potential of the weight: its gradient at `y` is `-phi y • y`. -/
noncomputable def psi {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ := (max 0 (1 - ‖y‖ ^ 2)) ^ 2 / 4

lemma phi_cont {n : ℕ} : Continuous (phi (n := n)) := by unfold phi; fun_prop

lemma psi_cont {n : ℕ} : Continuous (psi (n := n)) := by unfold psi; fun_prop

lemma phi_zero {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (h : 1 ≤ ‖y‖) : phi y = 0 := by
  unfold phi; exact max_eq_left (by nlinarith)

lemma psi_zero {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (h : 1 ≤ ‖y‖) : psi y = 0 := by
  unfold psi; rw [max_eq_left (by nlinarith)]; simp

lemma phi_nonneg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ phi y := le_max_left _ _

lemma phi_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : phi y ≤ 1 :=
  max_le zero_le_one (by nlinarith [sq_nonneg ‖y‖])

lemma phi_supp {n : ℕ} : HasCompactSupport (phi (n := n)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => phi_zero (by
    simp at hy; exact hy.le)

lemma psi_supp {n : ℕ} : HasCompactSupport (psi (n := n)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => psi_zero (by
    simp at hy; exact hy.le)

lemma sq_max (t : ℝ) : HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [max_eq_left (le_of_lt hs)]; simp
  · subst h
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have h2 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h => h := by
      simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)).trans_isLittleO h2
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  · rw [max_eq_right h.le]
    have := hasDerivAt_pow 2 t
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [max_eq_right (le_of_lt hs)]

lemma psi_deriv {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt psi (-(phi y) • innerSL ℝ y) y := by
  have h1 := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1)
  have h2 := ((sq_max (1 - ‖y‖ ^ 2)).comp_hasFDerivAt y h1).mul_const (1 / 4)
  have h3 : (psi : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun y => ((fun t : ℝ => (max 0 t) ^ 2) ∘ fun y => 1 - ‖y‖ ^ 2) y * (1 / 4) := by
    ext y; simp [psi]; ring
  rw [h3]
  refine h2.congr_fderiv ?_
  ext v
  simp [phi]
  ring

set_option maxHeartbeats 1000000 in
lemma parts {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hΔ : ∀ x, Δ f x = 0) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∫ y, fderiv ℝ f (x + r • y) y * phi y = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_infty.1 hf 2).fderiv_right (by norm_num)
  have c1 : Continuous (fderiv ℝ f) := hf1.continuous
  have c2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  have hG : ∀ i y, HasFDerivAt (fun y => fderiv ℝ f (x + r • y) (b i))
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp
        ((fderiv ℝ (fderiv ℝ f) (x + r • y)).comp
          (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y := by
    intro i y
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => x + r • y)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
      ((hasFDerivAt_id y).const_smul r).const_add x
    have h2 := (hf1.differentiable (by norm_num) (x + r • y)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp y (h2.comp y h1)
  have a1 : ∀ i, Continuous fun y => fderiv ℝ f (x + r • y) (b i) := fun i => by fun_prop
  have a2 : ∀ i, Continuous fun y => r * (fderiv ℝ (fderiv ℝ f) (x + r • y) (b i) (b i)) :=
    fun i => by fun_prop
  have a3 : ∀ i, Continuous fun y : EuclideanSpace ℝ (Fin n) => phi y * y i :=
    fun i => phi_cont.mul (by fun_prop)
  have a4 : ∀ i, HasCompactSupport fun y : EuclideanSpace ℝ (Fin n) => phi y * y i :=
    fun i => phi_supp.mul_right (f' := fun y => y i)
  have i1 : ∀ i, Integrable fun y => fderiv ℝ f (x + r • y) (b i) * psi y := fun i =>
    ((a1 i).mul psi_cont).integrable_of_hasCompactSupport (psi_supp.mul_left)
  have i2 : ∀ i, Integrable fun y =>
      r * (fderiv ℝ (fderiv ℝ f) (x + r • y) (b i) (b i)) * psi y := fun i =>
    ((a2 i).mul psi_cont).integrable_of_hasCompactSupport (psi_supp.mul_left)
  have i3 : ∀ i, Integrable fun y => fderiv ℝ f (x + r • y) (b i) * (phi y * y i) := fun i =>
    ((a1 i).mul (a3 i)).integrable_of_hasCompactSupport ((a4 i).mul_left)
  have key : ∀ i, ∫ y, fderiv ℝ f (x + r • y) (b i) * (phi y * y i) =
      ∫ y, r * (fderiv ℝ (fderiv ℝ f) (x + r • y) (b i) (b i)) * psi y := by
    intro i
    have e1 : ∀ y, fderiv ℝ psi y (b i) = -(phi y * y i) := by
      intro y
      rw [(psi_deriv y).fderiv]
      simp [b, EuclideanSpace.inner_single_right]
    have e2 : ∀ y, fderiv ℝ (fun y => fderiv ℝ f (x + r • y) (b i)) y (b i) =
        r * (fderiv ℝ (fderiv ℝ f) (x + r • y) (b i) (b i)) := by
      intro y
      rw [(hG i y).fderiv]
      simp
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (𝕜 := ℝ)
      (f := fun y => fderiv ℝ f (x + r • y) (b i)) (g := psi) (v := b i) ?_ ?_ ?_
      (fun y _ => (hG i y).differentiableAt) (fun y _ => (psi_deriv y).differentiableAt)
    · simp only [e1, e2, mul_neg, integral_neg, neg_inj] at this
      exact this
    · simp only [e2]
      exact i2 i
    · simp only [e1, mul_neg]
      exact (i3 i).neg
    · exact i1 i
  have hs : ∀ y : EuclideanSpace ℝ (Fin n), fderiv ℝ f (x + r • y) y * phi y =
      ∑ i, fderiv ℝ f (x + r • y) (b i) * (phi y * y i) := by
    intro y
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum, Finset.sum_mul]
    simp only [b.sum_repr y]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b]
    ring
  simp only [hs]
  rw [integral_finsetSum]
  · simp only [key]
    rw [← integral_finsetSum]
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      have := hΔ (x + r • y)
      rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b) _] at this
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      simp [this]
    · intro i _
      exact i2 i
  · intro i _
    exact i3 i

lemma mean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hΔ : ∀ x, Δ f x = 0) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∫ y, f (x + r • y) * phi y = f x * ∫ y : EuclideanSpace ℝ (Fin n), phi y := by
  have cf := hf.continuous
  have c1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have cp := phi_cont (n := n)
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ∫ y, f (x + r • y) * phi y) 0 r := by
    intro r
    have cF : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ f (x + p.1 • p.2) p.2 * phi p.2 := by fun_prop
    obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).exists_bound_of_continuousOn
      cF.continuousOn
    rw [← parts hf hΔ x r]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (r : ℝ) y => f (x + r • y) * phi y)
      (F' := fun (r : ℝ) y => fderiv ℝ f (x + r • y) y * phi y)
      (bound := (Metric.closedBall 0 1).indicator fun _ => C)
      (Metric.closedBall_mem_nhds r one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun r => by
        apply Continuous.aestronglyMeasurable; fun_prop
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) phi_supp.mul_left
    · apply Continuous.aestronglyMeasurable; fun_prop
    · refine Eventually.of_forall fun y s hs => ?_
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
      · rw [Set.indicator_of_mem hy]
        exact hC (s, y) ⟨hs, hy⟩
      · rw [Set.indicator_of_notMem hy, phi_zero (by simp at hy; exact hy.le)]
        simp
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    · refine Eventually.of_forall fun y s _ => ?_
      have h1 : HasDerivAt (fun s : ℝ => x + s • y) y s := by
        simpa using ((hasDerivAt_id s).smul_const y).const_add x
      exact ((hf.differentiable (by simp) (x + s • y)).hasFDerivAt.comp_hasDerivAt s h1).mul_const _
  have := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) r 0
  simp only [zero_smul, add_zero] at this
  rw [this, integral_const_mul]

lemma eq_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hΔ : ∀ x, Δ f x = 0) (hb : ∃ M, ∀ x, |f x| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    f x = f 0 := by
  obtain ⟨M, hM⟩ := hb
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have cf := hf.continuous
  have cp := phi_cont (n := n)
  have hpos : 0 < ∫ y : EuclideanSpace ℝ (Fin n), phi y :=
    cp.integral_pos_of_hasCompactSupport_nonneg_nonzero phi_supp phi_nonneg (x := 0)
      (by simp [phi])
  let R : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hR : ∀ k, 0 < R k := fun k => by positivity
  have hRi : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 0) := by
    simpa [R] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hI : ∀ k, ∫ y, f (R k • y) * (phi (y - (R k)⁻¹ • x) - phi y) =
      (f x - f 0) * ∫ y : EuclideanSpace ℝ (Fin n), phi y := by
    intro k
    have h1 := mean hf hΔ x (R k)
    have h2 := mean hf hΔ 0 (R k)
    rw [← integral_sub_right_eq_self _ ((R k)⁻¹ • x)] at h1
    have h3 : ∀ y, x + R k • (y - (R k)⁻¹ • x) = R k • y := by
      intro y
      rw [smul_sub, smul_inv_smul₀ (hR k).ne']; abel
    simp only [h3] at h1
    simp only [zero_add] at h2
    simp only [mul_sub]
    rw [integral_sub, h1, h2, sub_mul]
    · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      exact (phi_supp.comp_homeomorph (Homeomorph.subRight ((R k)⁻¹ • x))).mul_left
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) phi_supp.mul_left
  have hT : Tendsto (fun k => ∫ y, f (R k • y) * (phi (y - (R k)⁻¹ • x) - phi y)) atTop
      (𝓝 (∫ _y : EuclideanSpace ℝ (Fin n), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      ((Metric.closedBall 0 (1 + ‖x‖)).indicator fun _ => M) ?_ ?_ ?_ ?_
    · intro k; apply Continuous.aestronglyMeasurable; fun_prop
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    · refine fun k => Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + ‖x‖)
      · rw [Set.indicator_of_mem hy, norm_mul]
        have : ‖phi (y - (R k)⁻¹ • x) - phi y‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [phi_nonneg y, phi_le y, phi_nonneg (y - (R k)⁻¹ • x),
            phi_le (y - (R k)⁻¹ • x)]
        calc _ ≤ M * 1 := mul_le_mul (hM _) this (norm_nonneg _) hM0
          _ = M := mul_one M
      · rw [Set.indicator_of_notMem hy]
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        have hx : ‖(R k)⁻¹ • x‖ ≤ ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hR k).le)]
          exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp [R]))
        rw [phi_zero (y := y) (by linarith [norm_nonneg x]),
          phi_zero (by linarith [norm_sub_norm_le y ((R k)⁻¹ • x)])]
        simp
    · refine Eventually.of_forall fun y => ?_
      have h1 : Tendsto (fun k => phi (y - (R k)⁻¹ • x) - phi y) atTop (𝓝 0) := by
        have : Continuous fun t : ℝ => phi (y - t • x) - phi y := by fun_prop
        simpa [Function.comp_def] using (this.tendsto 0).comp hRi
      refine squeeze_zero_norm (a := fun k => M * ‖phi (y - (R k)⁻¹ • x) - phi y‖) (fun k => ?_)
        (by simpa using h1.norm.const_mul M)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  simp only [hI, integral_zero] at hT
  have := tendsto_nhds_unique tendsto_const_nhds hT
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hpos.ne'

/-- A smooth function on `n`-dimensional space whose Laplacian is 0 everywhere, and which is bounded, is constant. -/
theorem liouville_space {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, Δ f x = 0)
    (hb : ∃ M, ∀ x, |f x| ≤ M) : ∀ x y, f x = f y := by
  intro x y
  rw [eq_zero hf hΔ hb x, eq_zero hf hΔ hb y]

end LiouvilleSpace
