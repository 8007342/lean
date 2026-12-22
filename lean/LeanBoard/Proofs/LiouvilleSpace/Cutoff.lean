import LeanBoard.Proofs.LiouvilleSpace.Basic

open ContDiff Metric

namespace LiouvilleSpace

variable {n : ℕ}

/-- A cut-off for each radius `R`: 1 in the ball of radius `R`, 0 outside twice that ball, with gradient at most a
constant over `R`. -/
theorem exists_cutoff (n : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 1 ≤ R → ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x ∈ closedBall 0 R, φ x = 1) ∧
    (∀ x, ∑ i, pd i φ x ^ 2 ≤ L / R ^ 2) ∧ ∀ x ∉ closedBall 0 (2 * R), ∑ i, pd i φ x ^ 2 = 0 := by
  let Φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hΦ : ContDiff ℝ ∞ Φ := Φ.contDiff
  have cont : Continuous fun x => ∑ i, pd i Φ x ^ 2 :=
    continuous_finsetSum _ fun i _ => ((contDiff_pd hΦ i).continuous).pow 2
  have comp : HasCompactSupport fun x => ∑ i, pd i Φ x ^ 2 :=
    (Φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => ∑ i, A (EuclideanSpace.single i 1) ^ 2) (by simp)
  obtain ⟨L, hL⟩ := cont.bounded_above_of_compact_support comp
  refine ⟨L, (norm_nonneg _).trans (hL 0), fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Φ (R⁻¹ • x)
  have hpd : ∀ i x, pd i φ x = R⁻¹ * pd i Φ (R⁻¹ • x) := by
    intro i x
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => R⁻¹ • x)
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := (hasFDerivAt_id x).const_smul R⁻¹
    have h2 := ((hΦ.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt).comp x h1
    change fderiv ℝ (Φ ∘ fun x => R⁻¹ • x) x _ = _
    rw [h2.fderiv]
    simp [pd]
  have hs : ∀ x, ∑ i, pd i φ x ^ 2 = (∑ i, pd i Φ (R⁻¹ • x) ^ 2) / R ^ 2 := by
    intro x
    simp only [hpd, mul_pow, ← Finset.mul_sum]
    field_simp
  refine ⟨φ, hΦ.comp (contDiff_const_smul _), ?_, fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · exact Φ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR0.ne'))
  · refine Φ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0]
    simpa [Φ] using hx
  · rw [hs]
    gcongr
    exact (le_abs_self _).trans (hL _)
  · rw [mem_closedBall_zero_iff, not_le] at hx
    rw [hs]
    have hy : 2 ≤ dist (R⁻¹ • x) 0 := by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, le_inv_mul_iff₀ hR0]
      linarith
    have hmin : IsLocalMin Φ (R⁻¹ • x) := by
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Φ.zero_of_le_dist hy]
      exact Φ.nonneg
    have : ∀ i, pd i Φ (R⁻¹ • x) = 0 := fun i => by rw [pd, hmin.fderiv_eq_zero]; rfl
    simp [this]

end LiouvilleSpace
