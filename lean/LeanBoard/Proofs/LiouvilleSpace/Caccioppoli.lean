import LeanBoard.Proofs.LiouvilleSpace.Basic

open ContDiff MeasureTheory

namespace LiouvilleSpace

variable {n : ℕ}

/-- Caccioppoli's inequality: inside a cut-off, the gradient of a harmonic function is controlled by the function. -/
theorem caccioppoli {g φ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Harm g) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, φ x ^ 2 * ∑ i, pd i g x ^ 2 ≤ 4 * ∫ x, g x ^ 2 * ∑ i, pd i φ x ^ 2 := by
  let F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x => φ x ^ 2 * (g x * pd i g x)
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i => (hφ.pow 2).mul (hg.smooth.mul (contDiff_pd hg.smooth i))
  have hcF : ∀ i, HasCompactSupport (F i) := fun i => by
    have : HasCompactSupport fun x => φ x ^ 2 := hc.comp_left (g := fun y => y ^ 2) (by simp)
    exact this.mul_right
  have hdF : ∀ i x, pd i (F i) x =
      2 * φ x * pd i φ x * (g x * pd i g x) + φ x ^ 2 * (pd i g x ^ 2 + g x * pd i (pd i g) x) := by
    intro i x
    have h1 := (hφ.differentiable (by simp) x).hasFDerivAt
    have h2 := (hg.smooth.differentiable (by simp) x).hasFDerivAt
    have h3 := ((contDiff_pd hg.smooth i).differentiable (by simp) x).hasFDerivAt
    have h := (h1.pow 2).mul (h2.mul h3)
    change fderiv ℝ (fun x => φ x ^ 2 * (g x * pd i g x)) x _ = _
    rw [HasFDerivAt.fderiv (f := fun x => φ x ^ 2 * (g x * pd i g x)) h]
    simp [pd]
    ring
  have hsum : ∫ x, ∑ i, pd i (F i) x = 0 := by
    rw [integral_finsetSum _ fun i _ => (contDiff_pd (hF i) i).continuous.integrable_of_hasCompactSupport
      ((hcF i).fderiv_apply ℝ _)]
    exact Finset.sum_eq_zero fun i _ => integral_pd_eq_zero (hF i) (hcF i) i
  have cφ := hφ.continuous
  have cg := hg.smooth.continuous
  have cpg : ∀ i, Continuous (pd i g) := fun i => (contDiff_pd hg.smooth i).continuous
  have cpφ : ∀ i, Continuous (pd i φ) := fun i => (contDiff_pd hφ i).continuous
  have iA : Integrable fun x => φ x ^ 2 * ∑ i, pd i g x ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    have : HasCompactSupport fun x => φ x ^ 2 := hc.comp_left (g := fun y => y ^ 2) (by simp)
    exact this.mul_right
  have iB : Integrable fun x => g x ^ 2 * ∑ i, pd i φ x ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    have : HasCompactSupport fun x => ∑ i, pd i φ x ^ 2 := by
      have h := (hc.fderiv ℝ).comp_left
        (g := fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => ∑ i, A (EuclideanSpace.single i 1) ^ 2) (by simp)
      exact h
    exact this.mul_left
  have iS : Integrable fun x => ∑ i, pd i (F i) x := integrable_finsetSum _ fun i _ =>
    (contDiff_pd (hF i) i).continuous.integrable_of_hasCompactSupport ((hcF i).fderiv_apply ℝ _)
  have point : ∀ x, 1 / 2 * (φ x ^ 2 * ∑ i, pd i g x ^ 2) - 2 * (g x ^ 2 * ∑ i, pd i φ x ^ 2) ≤ ∑ i, pd i (F i) x := by
    intro x
    have h0 : ∑ i, φ x ^ 2 * (g x * pd i (pd i g) x) = 0 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hg.sum_eq_zero, mul_zero, mul_zero]
    calc _ = ∑ i, (1 / 2 * (φ x ^ 2 * pd i g x ^ 2) - 2 * (g x ^ 2 * pd i φ x ^ 2)) := by
          simp only [Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ i, (2 * φ x * pd i φ x * (g x * pd i g x) + φ x ^ 2 * pd i g x ^ 2) :=
          Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (φ x * pd i g x + 2 * (g x * pd i φ x))]
      _ = ∑ i, pd i (F i) x := by
          rw [← add_zero (∑ i, (2 * φ x * pd i φ x * (g x * pd i g x) + φ x ^ 2 * pd i g x ^ 2)), ← h0,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [hdF]; ring
  have h := integral_mono ((iA.const_mul (1 / 2)).sub (iB.const_mul 2)) iS point
  have e : ∫ x, (1 / 2 * (φ x ^ 2 * ∑ i, pd i g x ^ 2) - 2 * (g x ^ 2 * ∑ i, pd i φ x ^ 2)) =
      1 / 2 * (∫ x, φ x ^ 2 * ∑ i, pd i g x ^ 2) - 2 * ∫ x, g x ^ 2 * ∑ i, pd i φ x ^ 2 := by
    rw [integral_sub (iA.const_mul _) (iB.const_mul _), integral_const_mul, integral_const_mul]
  have h' : 1 / 2 * (∫ x, φ x ^ 2 * ∑ i, pd i g x ^ 2) - 2 * ∫ x, g x ^ 2 * ∑ i, pd i φ x ^ 2 ≤ 0 := by
    rw [← e, ← hsum]; exact h
  linarith

end LiouvilleSpace
