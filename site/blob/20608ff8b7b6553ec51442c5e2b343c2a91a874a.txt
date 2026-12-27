import LeanBoard.Defs.Vorticity
import LeanBoard.Proofs.PeriodicUniqueness.Basic

/-!
# Words for the plane without friction

Partial derivatives of functions on the plane, and the size of a flow that decides how long a local solution lasts.
Plan: `plan/euler-2d.md`.
-/

open Set MeasureTheory ClayNavierStokes
open scoped ContDiff

namespace LeanBoard.Euler2D

/-- The partial derivative of a function on the plane in the direction `j`. -/
noncomputable def pd (j : Fin 2) (f : Space 2 → ℝ) (x : Space 2) : ℝ := fderiv ℝ f x (EuclideanSpace.single j 1)

/-- `∂₀∂₀f + ∂₁∂₁f`. -/
noncomputable def lap (f : Space 2 → ℝ) (x : Space 2) : ℝ := pd 0 (pd 0 f) x + pd 1 (pd 1 f) x

/-- The size that decides how long a local solution lasts: energy, and the maximum of `∇Δu`. -/
def SizeLE (B : ℝ) (u : Space 2 → Space 2) : Prop :=
  (∫ x in box 2, ‖u x‖ ^ 2) ≤ B ∧ ∀ i j x, |pd j (lap fun y => u y i) x| ≤ B

variable {f g : Space 2 → ℝ}

theorem pd_contDiff (hf : ContDiff ℝ ∞ f) (j : Fin 2) : ContDiff ℝ ∞ (pd j f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem lap_contDiff (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  (pd_contDiff (pd_contDiff hf 0) 0).add (pd_contDiff (pd_contDiff hf 1) 1)

theorem pd_periodic (hf : IsOnePeriodic f) (j : Fin 2) : IsOnePeriodic (pd j f) := fun x i => by
  rw [pd, hf.fderiv x i, pd]

theorem lap_periodic (hf : IsOnePeriodic f) : IsOnePeriodic (lap f) := fun x i => by
  rw [lap, pd_periodic (pd_periodic hf 0) 0 x i, pd_periodic (pd_periodic hf 1) 1 x i, lap]

/-- The full derivative from the two partial ones. -/
theorem fderiv_apply_eq (f : Space 2 → ℝ) (x v : Space 2) : fderiv ℝ f x v = v 0 * pd 0 f x + v 1 * pd 1 f x := by
  have h : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul]
  rfl

/-- Partial derivatives commute. -/
theorem pd_comm (hf : ContDiff ℝ ∞ f) (i j : Fin 2) : pd i (pd j f) = pd j (pd i f) := by
  have key : ∀ (a b : Fin 2) x, pd a (pd b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := fun a b x => by
    have h := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single b (1 : ℝ) : Space 2) x)
    change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b 1)) x _ = _
    rw [h.fderiv]
    simp
  funext x
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem pd_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 2) :
    pd j (fun x => f x + g x) = fun x => pd j f x + pd j g x := by
  funext x
  simp only [pd]
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

/-- The Laplacian commutes with a partial derivative. -/
theorem lap_pd (hf : ContDiff ℝ ∞ f) (j : Fin 2) : lap (pd j f) = pd j (lap f) := by
  have h : pd j (lap f) = fun x => pd j (pd 0 (pd 0 f)) x + pd j (pd 1 (pd 1 f)) x :=
    pd_add (pd_contDiff (pd_contDiff hf 0) 0) (pd_contDiff (pd_contDiff hf 1) 1) j
  rw [h]
  funext x
  rw [lap, pd_comm hf 0 j, pd_comm hf 1 j, pd_comm (pd_contDiff hf 0) 0 j, pd_comm (pd_contDiff hf 1) 1 j]

/-- A continuous periodic function is bounded. -/
theorem exists_bound (hf : Continuous f) (hp : IsOnePeriodic f) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |f x| ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_cube (n := 2)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun x => ?_⟩
  obtain ⟨m, hm⟩ := exists_add_int_mem_box x
  rw [← hp.add_int m x]
  exact (hA _ (box_subset_cube hm)).trans (le_max_left _ _)

/-- A periodic function varies by at most twice a bound of its partial derivatives. -/
theorem osc_le (hf : ContDiff ℝ ∞ f) (hp : IsOnePeriodic f) {D : ℝ} (hD : ∀ j x, |pd j f x| ≤ D) (x y : Space 2) :
    |f y - f x| ≤ 2 * D := by
  obtain ⟨m, hm⟩ := exists_add_int_mem_box (y - x)
  set v := y - x + ∑ i, m i • EuclideanSpace.single i (1 : ℝ) with hv
  have hy : f y = f (x + v) := by
    rw [← hp.add_int m y, hv]
    congr 1
    abel
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 x)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, 
      HasDerivWithinAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + s • v) v) (Icc 0 1) s :=
    fun s _ => ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).smul_const v).const_add x |>.congr_deriv (by simp))).hasDerivWithinAt
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + s • v) v‖ ≤ 2 * D := fun s _ => by
    rw [fderiv_apply_eq, Real.norm_eq_abs]
    have h0 := hm 0
    have h1 := hm 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0.1, abs_of_nonneg h1.1]
    have a0 := mul_le_mul h0.2.le (hD 0 (x + s • v)) (abs_nonneg _) zero_le_one
    have a1 := mul_le_mul h1.2.le (hD 1 (x + s • v)) (abs_nonneg _) zero_le_one
    linarith
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [hy]
  simpa using h

end LeanBoard.Euler2D
