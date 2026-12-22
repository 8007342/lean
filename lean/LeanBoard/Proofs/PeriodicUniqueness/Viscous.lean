import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- Viscosity never adds energy. -/
theorem integral_box_viscous {v : Space n → Space n} (hv : ContDiff ℝ 2 v) (hvp : IsOnePeriodic v) :
    ∫ x in box n, inner ℝ (Δ v x) (v x) ≤ 0 := by
  let e : Fin n → Space n := fun i => EuclideanSpace.single i 1
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hDi : ∀ i, ContDiff ℝ 1 fun x => fderiv ℝ v x (e i) := fun i => hD.clm_apply contDiff_const
  let g : Fin n → Space n → ℝ := fun i x => inner ℝ (fderiv ℝ v x (e i)) (v x)
  have hg : ∀ i, ContDiff ℝ 1 (g i) := fun i => (hDi i).inner ℝ hv1
  have hgp : ∀ i, IsOnePeriodic (g i) := fun i x j => by simp only [g, hvp.fderiv x j, hvp x j]
  have hpt : ∀ x, inner ℝ (Δ v x) (v x) = ∑ i, (fderiv ℝ (g i) x (e i) - ‖fderiv ℝ v x (e i)‖ ^ 2) := by
    intro x
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun (Fin n) ℝ), sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : HasFDerivAt (fun x => fderiv ℝ v x (e i)) ((fderiv ℝ (fderiv ℝ v) x).flip (e i)) x := by
      simpa using (hD.differentiable one_ne_zero x).hasFDerivAt.clm_apply (hasFDerivAt_const (e i) x)
    rw [(h1.inner ℝ (hv1.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp [iteratedFDeriv_two_apply, fderivInnerCLM_apply, e]
  have hi1 : ∀ i, IntegrableOn (fun x => fderiv ℝ (g i) x (e i)) (box n) := fun i =>
    integrableOn_box (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hi2 : ∀ i, IntegrableOn (fun x => ‖fderiv ℝ v x (e i)‖ ^ 2) (box n) := fun i =>
    integrableOn_box ((hDi i).continuous.norm.pow 2)
  simp_rw [hpt]
  have hi3 : ∀ i, IntegrableOn (fun x => fderiv ℝ (g i) x (e i) - ‖fderiv ℝ v x (e i)‖ ^ 2) (box n) :=
    fun i => (hi1 i).sub (hi2 i)
  rw [integral_finsetSum _ fun i _ => hi3 i]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [integral_sub (hi1 i) (hi2 i), integral_box_fderiv (hg i) (hgp i) i, zero_sub, neg_nonpos]
  exact integral_nonneg fun x => by positivity

end ClayNavierStokes
