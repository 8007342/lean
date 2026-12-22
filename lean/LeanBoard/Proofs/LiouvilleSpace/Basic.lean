import Mathlib

open ContDiff MeasureTheory InnerProductSpace
open scoped Laplacian

namespace LiouvilleSpace

variable {n : ℕ}

/-- The partial derivative in direction `i`. -/
noncomputable def pd (i : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- Smooth, with Laplacian 0. -/
structure Harm (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  sum_eq_zero : ∀ x, ∑ i, pd i (pd i g) x = 0

theorem contDiff_pd {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin n) : ContDiff ℝ ∞ (pd i g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem pd_pd_eq {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin n) (x) :
    pd i (pd j g) x = fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h : DifferentiableAt ℝ (fderiv ℝ g) x := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h1 : HasFDerivAt (pd j g) ((fderiv ℝ (fderiv ℝ g) x).flip (EuclideanSpace.single j 1)) x := by
    have := h.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)
    simp only [ContinuousLinearMap.comp_zero, zero_add] at this
    exact this
  rw [pd, h1.fderiv]
  rfl

theorem pd_comm {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin n) :
    pd i (pd j g) = pd j (pd i g) := by
  funext x
  rw [pd_pd_eq hg, pd_pd_eq hg]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem laplacian_eq_sum {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (x) :
    Δ g x = ∑ i, pd i (pd i g) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_pd_eq hg]
  simp [iteratedFDeriv_two_apply]

/-- A partial derivative of a harmonic function is harmonic. -/
theorem Harm.pd {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Harm g) (j : Fin n) : Harm (pd j g) := by
  refine ⟨contDiff_pd hg.smooth j, fun x => ?_⟩
  have e : ∀ i, LiouvilleSpace.pd i (LiouvilleSpace.pd i (LiouvilleSpace.pd j g)) =
      LiouvilleSpace.pd j (LiouvilleSpace.pd i (LiouvilleSpace.pd i g)) := fun i => by
    rw [pd_comm hg.smooth i j, pd_comm (contDiff_pd hg.smooth i) i j]
  simp_rw [e]
  have hd : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (LiouvilleSpace.pd i (LiouvilleSpace.pd i g)) x := fun i _ =>
    (contDiff_pd (contDiff_pd hg.smooth i) i).differentiable (by simp) x
  have h0 : (fun y => ∑ i, LiouvilleSpace.pd i (LiouvilleSpace.pd i g) y) = fun _ => 0 := funext hg.sum_eq_zero
  have h1 := fderiv_fun_sum hd
  rw [h0] at h1
  have h2 := congrArg (fun A => A (EuclideanSpace.single j 1)) h1
  have h3 : (∑ i, fderiv ℝ (LiouvilleSpace.pd i (LiouvilleSpace.pd i g)) x) (EuclideanSpace.single j 1) =
      ∑ i, fderiv ℝ (LiouvilleSpace.pd i (LiouvilleSpace.pd i g)) x (EuclideanSpace.single j 1) := by simp
  rw [h3] at h2
  refine h2.symm.trans ?_
  simp

/-- The derivative of a function with compact support has integral 0. -/
theorem integral_pd_eq_zero {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (i : Fin n) : ∫ x, pd i F x = 0 := by
  have hd := hF.differentiable (by simp)
  have ci : Integrable (pd i F) :=
    (contDiff_pd hF i).continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) (g := F) (v := EuclideanSpace.single i 1)
    (by simp) (by simp only [one_mul]; exact ci) (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hd x)
  simpa [pd] using h

end LiouvilleSpace
