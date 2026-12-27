import LeanBoard.Defs.Curl
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

/-!
# Partial derivatives of functions on `ℝⁿ` with values in any space

Words for the criterion of Beale, Kato and Majda, and the rules that its proof needs. Plan: `plan/bkm.md`.
-/

open Set MeasureTheory ClayNavierStokes
open scoped ContDiff Laplacian

namespace LeanBoard.BKM

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial derivative in the direction `i`. -/
noncomputable def D (i : Fin n) (g : Space n → E) (x : Space n) : E := fderiv ℝ g x (EuclideanSpace.single i 1)

/-- `(a · ∇) g`. -/
noncomputable def adv (a : Space n → Space n) (g : Space n → E) (x : Space n) : E := fderiv ℝ g x (a x)

/-- The integral over one period of the squares of all third derivatives. -/
noncomputable def third (u : Space 3 → Space 3) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∫ x in box 3, ‖D i (D j (D k u)) x‖ ^ 2

variable {f g : Space n → E} {a : Space n → Space n}

theorem D_contDiff (hg : ContDiff ℝ ∞ g) (i : Fin n) : ContDiff ℝ ∞ (D i g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem D_periodic (hg : IsOnePeriodic g) (i : Fin n) : IsOnePeriodic (D i g) := fun x j => by
  rw [D, hg.fderiv x j, D]

theorem adv_contDiff (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (adv a g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply ha

private lemma D_fderiv (hg : ContDiff ℝ ∞ g) (i : Fin n) (x v : Space n) :
    fderiv ℝ (D i g) x v = fderiv ℝ (fderiv ℝ g) x v (EuclideanSpace.single i 1) := by
  have h := ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ) : Space n) x)
  change fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single i 1)) x _ = _
  rw [h.fderiv]
  simp

private lemma symm2 (hg : ContDiff ℝ ∞ g) (x v w : Space n) :
    fderiv ℝ (fderiv ℝ g) x v w = fderiv ℝ (fderiv ℝ g) x w v :=
  (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- Partial derivatives commute. -/
theorem D_comm (hg : ContDiff ℝ ∞ g) (i j : Fin n) : D i (D j g) = D j (D i g) := funext fun x => by
  rw [D, D_fderiv hg, symm2 hg, ← D_fderiv hg, D]

theorem D_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    D i (fun x => f x + g x) = fun x => D i f x + D i g x := funext fun x => by
  simp only [D]
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem D_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    D i (fun x => f x - g x) = fun x => D i f x - D i g x := funext fun x => by
  simp only [D]
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem D_neg (g : Space n → E) (i : Fin n) : D i (fun x => -g x) = fun x => -D i g x := funext fun x => by
  simp only [D]
  rw [fderiv_fun_neg]
  rfl

theorem D_smul (hg : ContDiff ℝ ∞ g) (c : ℝ) (i : Fin n) : D i (fun x => c • g x) = fun x => c • D i g x :=
  funext fun x => by
    simp only [D]
    rw [fderiv_fun_const_smul (hg.differentiable (by simp) x)]
    rfl

theorem D_sum {ι : Type*} (s : Finset ι) {g : ι → Space n → E} (hg : ∀ a, ContDiff ℝ ∞ (g a)) (i : Fin n) :
    D i (fun x => ∑ a ∈ s, g a x) = fun x => ∑ a ∈ s, D i (g a) x := funext fun x => by
  simp only [D]
  rw [fderiv_fun_sum fun a _ => (hg a).differentiable (by simp) x]
  simp

/-- A continuous linear map goes through a partial derivative. -/
theorem D_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hg : ContDiff ℝ ∞ g) (i : Fin n)
    (x : Space n) : D i (fun x => L (g x)) x = L (D i g x) := by
  have h := (L.hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun A => A (EuclideanSpace.single i 1)) h

theorem D_apply {m : ℕ} {u : Space n → Space m} (hu : ContDiff ℝ ∞ u) (i : Fin n) (b : Fin m) (x : Space n) :
    D i (fun x => u x b) x = D i u x b :=
  D_clm (EuclideanSpace.proj (𝕜 := ℝ) b) hu i x

/-- The product rule for `(a · ∇) g`. -/
theorem D_adv (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    D i (adv a g) = fun x => adv a (D i g) x + adv (D i a) g x := funext fun x => by
  have h := (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
    (ha.differentiable (by simp) x).hasFDerivAt).fderiv
  have h2 := congrArg (fun A => A (EuclideanSpace.single i 1)) h
  refine (h2 : D i (adv a g) x = _).trans ?_
  simp only [adv, D_fderiv hg, symm2 hg x (a x)]
  simp [D, add_comm]

/-- The derivative in the direction `v` from the partial ones. -/
theorem fderiv_eq_sum (g : Space n → E) (x v : Space n) : fderiv ℝ g x v = ∑ i, v i • D i g x := by
  have h : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h, map_sum]
  simp [D]

theorem norm_fderiv_apply_le (g : Space n → E) (x v : Space n) {S : ℝ} (hS : ∀ i, ‖D i g x‖ ≤ S) :
    ‖fderiv ℝ g x v‖ ≤ n * (‖v‖ * S) := by
  rw [fderiv_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (b := ∑ _i : Fin n, ‖v‖ * S) (by simp)
  rw [norm_smul]
  exact mul_le_mul (PiLp.norm_apply_le v i) (hS i) (norm_nonneg _) (norm_nonneg _)

theorem norm_D_le (g : Space n → E) (x : Space n) {M : ℝ} (hM : ‖fderiv ℝ g x‖ ≤ M) (i : Fin n) : ‖D i g x‖ ≤ M := by
  have h := (fderiv ℝ g x).le_of_opNorm_le hM (EuclideanSpace.single i 1)
  simpa [D] using h

/-- The Laplacian in coordinates. -/
theorem laplacian_eq (hg : ContDiff ℝ ∞ g) : Δ g = fun x => ∑ i, D i (D i g) x := by
  funext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D, D_fderiv hg]
  simp [iteratedFDeriv_two_apply]

theorem laplacian_contDiff (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (Δ g) := by
  rw [laplacian_eq hg]
  exact ContDiff.sum fun i _ => D_contDiff (D_contDiff hg i) i

theorem D_laplacian (hg : ContDiff ℝ ∞ g) (j : Fin n) : D j (Δ g) = Δ (D j g) := by
  rw [laplacian_eq hg, laplacian_eq (D_contDiff hg j), D_sum _ fun i => D_contDiff (D_contDiff hg i) i]
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_comm (D_contDiff hg i), D_comm hg j i]

theorem gradient_apply (q : Space n → ℝ) (x : Space n) (i : Fin n) : gradient q x i = D i q x := by
  have h : inner ℝ (gradient q x) (EuclideanSpace.single i 1) = fderiv ℝ q x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [D, ← h, EuclideanSpace.inner_single_right]
  simp

theorem gradient_contDiff {q : Space n → ℝ} (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (gradient q) :=
  (InnerProductSpace.toDual ℝ (Space n)).symm.contDiff.comp (hq.fderiv_right (m := ∞) (by simp))

theorem D_gradient {q : Space n → ℝ} (hq : ContDiff ℝ ∞ q) (j : Fin n) : D j (gradient q) = gradient (D j q) := by
  funext x
  ext i
  rw [← D_apply (gradient_contDiff hq), gradient_apply, funext fun x => gradient_apply q x i, D_comm hq]

theorem divergence_eq (u : Space n → Space n) (x : Space n) : divergence u x = ∑ i, D i u x i := divergence_eq_sum u x

theorem divergence_D {u : Space n → Space n} (hu : ContDiff ℝ ∞ u) (h0 : ∀ x, divergence u x = 0) (j : Fin n)
    (x : Space n) : divergence (D j u) x = 0 := by
  have hc : ∀ i, ContDiff ℝ ∞ fun x => D i u x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (D_contDiff hu i)
  have h1 : D j (fun x => ∑ i, D i u x i) x = 0 := by
    have : (fun x => ∑ i, D i u x i) = fun _ => 0 := funext fun x => (divergence_eq u x).symm.trans (h0 x)
    rw [this]
    simp [D]
  rw [D_sum _ hc] at h1
  rw [divergence_eq, ← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_apply (D_contDiff hu i), D_comm hu i j]

/-- A continuous periodic function is bounded. -/
theorem exists_bound (hg : Continuous g) (hp : IsOnePeriodic g) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖g x‖ ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_cube (n := n)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun x => ?_⟩
  obtain ⟨m, hm⟩ := exists_add_int_mem_box x
  rw [← hp.add_int m x]
  exact (hA _ (box_subset_cube hm)).trans (le_max_left _ _)

/-- A periodic function varies by at most `n` times a bound of its partial derivatives. -/
theorem osc_le {g : Space n → ℝ} (hg : ContDiff ℝ ∞ g) (hp : IsOnePeriodic g) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j x, |D j g x| ≤ B) (x y : Space n) : |g y - g x| ≤ n * B := by
  obtain ⟨m, hm⟩ := exists_add_int_mem_box (y - x)
  set v := y - x + ∑ i, m i • EuclideanSpace.single i (1 : ℝ) with hv
  have hy : g y = g (x + v) := by
    rw [← hp.add_int m y, hv]
    congr 1
    abel
  have hder : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => g (x + s • v)) (fderiv ℝ g (x + s • v) v) (Icc 0 1) s :=
    fun s _ => ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).smul_const v).const_add x |>.congr_deriv (by simp))).hasDerivWithinAt
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ g (x + s • v) v‖ ≤ n * B := fun s _ => by
    rw [fderiv_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (b := ∑ _i : Fin n, B) (by simp)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hm i).1]
    exact (mul_le_mul (hm i).2.le (hB i _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [hy]
  simpa using h

end LeanBoard.BKM
