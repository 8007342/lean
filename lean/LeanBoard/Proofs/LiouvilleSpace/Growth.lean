import LeanBoard.Proofs.LiouvilleSpace.Caccioppoli
import LeanBoard.Proofs.LiouvilleSpace.Cutoff

open ContDiff MeasureTheory Metric Filter Topology

namespace LiouvilleSpace

variable {n : ℕ}

/-- The integral of `g ^ 2` over the ball of radius `R` is at most a constant times `R ^ a`. -/
def Growth (a : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∫ x in closedBall 0 R, g x ^ 2 ≤ C * R ^ a

theorem integrableOn_sq {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) (R : ℝ) :
    IntegrableOn (fun x => g x ^ 2) (closedBall 0 R) :=
  (hg.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- Each derivative of a harmonic function grows more slowly, by two powers of `R`. -/
theorem Growth.pd {a : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Harm g) (h : Growth a g) (j : Fin n) :
    Growth (a - 2) (pd j g) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨L, hL0, hL⟩ := exists_cutoff n
  refine ⟨4 * L * (C * 2 ^ a), fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨φ, hφ, hc, h1, h2, h3⟩ := hL R hR
  have cg := hg.smooth.continuous
  have cpg : ∀ i, Continuous (LiouvilleSpace.pd i g) := fun i => (contDiff_pd hg.smooth i).continuous
  have cφ := hφ.continuous
  have iA : Integrable fun x => φ x ^ 2 * ∑ i, LiouvilleSpace.pd i g x ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    have : HasCompactSupport fun x => φ x ^ 2 := hc.comp_left (g := fun y => y ^ 2) (by simp)
    exact this.mul_right
  calc ∫ x in closedBall 0 R, LiouvilleSpace.pd j g x ^ 2
      ≤ ∫ x in closedBall 0 R, φ x ^ 2 * ∑ i, LiouvilleSpace.pd i g x ^ 2 := by
        refine setIntegral_mono_on (integrableOn_sq (cpg j) R) iA.integrableOn measurableSet_closedBall fun x hx => ?_
        rw [h1 x hx, one_pow, one_mul]
        exact Finset.single_le_sum (f := fun i => LiouvilleSpace.pd i g x ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∫ x, φ x ^ 2 * ∑ i, LiouvilleSpace.pd i g x ^ 2 :=
        setIntegral_le_integral iA (.of_forall fun x => by positivity)
    _ ≤ 4 * ∫ x, g x ^ 2 * ∑ i, LiouvilleSpace.pd i φ x ^ 2 := caccioppoli hg hφ hc
    _ = 4 * ∫ x in closedBall 0 (2 * R), g x ^ 2 * ∑ i, LiouvilleSpace.pd i φ x ^ 2 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [h3 x hx, mul_zero]]
    _ ≤ 4 * ∫ x in closedBall 0 (2 * R), g x ^ 2 * (L / R ^ 2) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ ((integrableOn_sq cg _).mul_const _)
          measurableSet_closedBall fun x _ => mul_le_mul_of_nonneg_left (h2 x) (sq_nonneg _)) (by norm_num)
        have cpφ : ∀ i, Continuous (LiouvilleSpace.pd i φ) := fun i => (contDiff_pd hφ i).continuous
        exact (by fun_prop : Continuous fun x => g x ^ 2 * ∑ i, LiouvilleSpace.pd i φ x ^ 2).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)
    _ = 4 * ((∫ x in closedBall 0 (2 * R), g x ^ 2) * (L / R ^ 2)) := by rw [integral_mul_const]
    _ ≤ 4 * (C * (2 * R) ^ a * (L / R ^ 2)) := by
        gcongr
        exact hC (2 * R) (by linarith)
    _ = 4 * L * (C * 2 ^ a) * R ^ (a - 2) := by
        rw [Real.mul_rpow (by norm_num) hR0.le, Real.rpow_sub hR0, Real.rpow_two]
        ring

/-- A continuous function whose growth has a negative exponent is 0. -/
theorem Growth.eq_zero_of_neg {a : ℝ} (ha : a < 0) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (h : Growth a g) : ∀ x, g x = 0 := by
  obtain ⟨C, hC⟩ := h
  have hlim : Tendsto (fun R : ℝ => C * R ^ a) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (neg_pos.2 ha)).const_mul C
    simpa using this
  intro x
  let r := ‖x‖ + 1
  have hr : 1 ≤ r := by simp only [r]; linarith [norm_nonneg x]
  have hle : ∫ y in closedBall 0 r, g y ^ 2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop r] with R hR
    refine le_trans ?_ (hC R (hr.trans hR))
    exact setIntegral_mono_set (integrableOn_sq hg R) (.of_forall fun y => sq_nonneg _)
      (.of_forall fun y hy => closedBall_subset_closedBall hR hy)
  have h0 : ∫ y in closedBall 0 r, g y ^ 2 = 0 := le_antisymm hle (integral_nonneg fun y => sq_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun y => sq_nonneg _) (integrableOn_sq hg r)).1 h0
  have hball : (fun y => g y ^ 2) =ᵐ[volume.restrict (ball 0 r)] 0 :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hae
  have := Measure.eqOn_open_of_ae_eq hball isOpen_ball (hg.pow 2).continuousOn continuousOn_const
    (mem_ball_zero_iff.2 (by simp only [r]; linarith) : x ∈ ball 0 r)
  simpa using this

/-- A constant whose growth is slower than the volume is 0. -/
theorem Growth.const_eq_zero {a : ℝ} (ha : a < n) {c : ℝ} (h : Growth a fun _ : EuclideanSpace ℝ (Fin n) => c) :
    c = 0 := by
  obtain ⟨C, hC⟩ := h
  let v := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hlim : Tendsto (fun R : ℝ => C * R ^ (a - n)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < n - a)).const_mul C
    simpa using this
  have hle : v * c ^ 2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : 0 < R := by linarith
    have h1 := hC R hR
    rw [setIntegral_const, smul_eq_mul, Measure.real, Measure.addHaar_closedBall _ _ hR0.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin] at h1
    rw [Real.rpow_sub hR0, Real.rpow_natCast, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc v * c ^ 2 * R ^ n = R ^ n * v * c ^ 2 := by ring
      _ ≤ C * R ^ a := h1
  have : c ^ 2 ≤ 0 := by
    by_contra hlt
    exact absurd hle (not_le.2 (mul_pos hv (not_le.1 hlt)))
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg c))

/-- If all partial derivatives are 0, the function is constant. -/
theorem eq_const_of_pd {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (h : ∀ i x, pd i g x = 0) (x y) :
    g x = g y := by
  refine is_const_of_fderiv_eq_zero (hg.differentiable (by simp)) (fun z => ?_) x y
  ext v
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, show fderiv ℝ g z (EuclideanSpace.single i 1) = 0 from h i z, smul_zero]

/-- A harmonic function that grows more slowly than the volume is 0. -/
theorem Harm.eq_zero_of_growth (m : ℕ) : ∀ {a : ℝ}, a < n → a < 2 * m → ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, Harm g →
    Growth a g → ∀ x, g x = 0 := by
  induction m with
  | zero => intro a _ ha g hg h; exact h.eq_zero_of_neg (by simpa using ha) hg.smooth.continuous
  | succ m ih =>
    intro a han ham g hg h x
    have hpd : ∀ i y, LiouvilleSpace.pd i g y = 0 := fun i =>
      ih (by linarith) (by push_cast at ham; linarith) (hg.pd i) (h.pd hg i)
    have hconst : g = fun _ => g x := funext fun y => eq_const_of_pd hg.smooth hpd y x
    rw [hconst] at h
    exact h.const_eq_zero han

end LiouvilleSpace
