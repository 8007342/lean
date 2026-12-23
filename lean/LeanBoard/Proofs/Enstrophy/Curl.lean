import LeanBoard.Defs.Vorticity
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

open ContDiff Set InnerProductSpace
open scoped Laplacian

namespace ClayNavierStokes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative in direction `j` of a function on the plane. -/
noncomputable def partialD (j : Fin 2) (g : Space 2 → F) (x : Space 2) : F :=
  fderiv ℝ g x (EuclideanSpace.single j 1)

theorem contDiff_partialD {m k : ℕ∞ω} {g : Space 2 → F} (hg : ContDiff ℝ k g) (h : m + 1 ≤ k) (j : Fin 2) :
    ContDiff ℝ m (partialD j g) :=
  (hg.fderiv_right h).clm_apply contDiff_const

/-- Second partial derivatives commute. -/
theorem partialD_comm {g : Space 2 → F} (hg : ContDiff ℝ 2 g) (i j : Fin 2) :
    partialD i (partialD j g) = partialD j (partialD i g) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have key : ∀ i j x, partialD i (partialD j g) x =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j x
    have h1 := (hD.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ) : Space 2) x)
    change fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single j 1)) x _ = _
    rw [h1.fderiv]
    simp
  funext x
  rw [key, key]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem partialD_add {f g : Space 2 → F} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (j : Fin 2) :
    partialD j (fun y => f y + g y) = fun y => partialD j f y + partialD j g y := by
  funext x
  simp [partialD, fderiv_fun_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]

theorem partialD_sub {f g : Space 2 → F} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (j : Fin 2) :
    partialD j (fun y => f y - g y) = fun y => partialD j f y - partialD j g y := by
  funext x
  simp [partialD, fderiv_fun_sub (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]

theorem partialD_mul {f g : Space 2 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (j : Fin 2) (x : Space 2) :
    partialD j (fun y => f y * g y) x = partialD j f x * g x + f x * partialD j g x := by
  simp [partialD, fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  ring

/-- A component of the derivative is the derivative of the component. -/
theorem fderiv_apply_comp {v : Space 2 → Space 2} (hv : ContDiff ℝ 1 v) (x w : Space 2) (i : Fin 2) :
    fderiv ℝ v x w i = fderiv ℝ (fun y => v y i) x w := by
  have := ((EuclideanSpace.proj i : Space 2 →L[ℝ] ℝ).hasFDerivAt.comp x
    (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv
  exact (congrArg (fun A => A w) this).symm

theorem vorticity_eq {v : Space 2 → Space 2} (hv : ContDiff ℝ 1 v) :
    vorticity v = fun x => partialD 0 (fun y => v y 1) x - partialD 1 (fun y => v y 0) x := by
  funext x
  simp only [vorticity, partialD, fderiv_apply_comp hv]

/-- The Laplacian in the plane in coordinates. -/
theorem laplacian_eq_partialD {g : Space 2 → F} (hg : ContDiff ℝ 2 g) :
    Δ g = fun x => partialD 0 (partialD 0 g) x + partialD 1 (partialD 1 g) x := by
  have hD : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  funext x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin 2) ℝ)]
  have key : ∀ i, partialD i (partialD i g) x =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    intro i
    have h1 := (hD.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ) : Space 2) x)
    change fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single i 1)) x _ = _
    rw [h1.fderiv]
    simp
  simp [iteratedFDeriv_two_apply, key]

theorem contDiff_laplacian {m k : ℕ∞ω} {g : Space 2 → F} (hg : ContDiff ℝ k g) (h : m + 1 + 1 ≤ k) :
    ContDiff ℝ m (Δ g) := by
  have h2 : (2 : ℕ∞ω) ≤ k := le_trans (by rw [add_assoc, one_add_one_eq_two]; exact le_add_self) h
  rw [laplacian_eq_partialD (hg.of_le h2)]
  exact (contDiff_partialD (contDiff_partialD hg h 0) le_rfl 0).add
    (contDiff_partialD (contDiff_partialD hg h 1) le_rfl 1)

/-- A gradient does not spin. -/
theorem vorticity_gradient {p : Space 2 → ℝ} (hp : ContDiff ℝ 2 p) (x : Space 2) :
    vorticity (gradient p) x = 0 := by
  have hD : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (gradient p) := (toDual ℝ (Space 2)).symm.contDiff.comp hD
  have hi : ∀ i, (fun y => gradient p y i) = partialD i p := by
    intro i
    funext y
    have h : inner ℝ (gradient p y) (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ p y (EuclideanSpace.single i 1) := by simp only [gradient, toDual_symm_apply]
    rw [EuclideanSpace.inner_single_right, one_mul] at h
    exact h
  rw [vorticity_eq hg]
  simp only [hi]
  rw [partialD_comm hp 0 1, sub_self]

/-- The vorticity of the Laplacian is the Laplacian of the vorticity. -/
theorem vorticity_laplacian {v : Space 2 → Space 2} (hv : ContDiff ℝ 3 v) (x : Space 2) :
    vorticity (Δ v) x = Δ (vorticity v) x := by
  have hc : ∀ i, ContDiff ℝ 3 fun y => v y i := fun i => by fun_prop
  have h1 : ∀ i j, ContDiff ℝ 2 (partialD j fun y => v y i) := fun i j =>
    contDiff_partialD (hc i) (by norm_num) j
  have h2 : ∀ i j k, ContDiff ℝ 1 (partialD k (partialD j fun y => v y i)) := fun i j k =>
    contDiff_partialD (h1 i j) (by norm_num) k
  have hL : ∀ i, (fun y => Δ v y i) = fun y => partialD 0 (partialD 0 fun y => v y i) y +
      partialD 1 (partialD 1 fun y => v y i) y := by
    intro i
    rw [← laplacian_eq_partialD ((hc i).of_le (by norm_num))]
    funext y
    exact ((hv.contDiffAt.of_le (by norm_num)).laplacian_CLM_comp_left
      (l := (EuclideanSpace.proj i : Space 2 →L[ℝ] ℝ))).symm
  have h12 : ∀ i j, ContDiff ℝ 1 (partialD j fun y => v y i) := fun i j => (h1 i j).of_le (by norm_num)
  rw [vorticity_eq (contDiff_laplacian hv (by norm_num)), vorticity_eq (hv.of_le (by norm_num)),
    laplacian_eq_partialD ((h1 1 0).sub (h1 0 1))]
  simp only [hL]
  rw [partialD_add (h2 _ _ _) (h2 _ _ _), partialD_add (h2 _ _ _) (h2 _ _ _),
    partialD_sub (h12 _ _) (h12 _ _), partialD_sub (h12 _ _) (h12 _ _),
    partialD_sub (h2 _ _ _) (h2 _ _ _), partialD_sub (h2 _ _ _) (h2 _ _ _),
    partialD_comm (h1 1 1) 0 1, partialD_comm ((hc 1).of_le (by norm_num)) 0 1,
    partialD_comm (h1 0 0) 1 0, partialD_comm ((hc 0).of_le (by norm_num)) 1 0]
  ring

/-- In the plane a divergence-free flow only carries its vorticity along; nothing stretches it. This fails in space. -/
theorem vorticity_transport {v : Space 2 → Space 2} (hv : ContDiff ℝ 2 v) (hdiv : ∀ x, divergence v x = 0)
    (x : Space 2) : vorticity (fun y => fderiv ℝ v y (v y)) x = fderiv ℝ (vorticity v) x (v x) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hc : ∀ i, ContDiff ℝ 2 fun y => v y i := fun i => by fun_prop
  have hc1 : ∀ i, ContDiff ℝ 1 fun y => v y i := fun i => by fun_prop
  have h1 : ∀ i j, ContDiff ℝ 1 (partialD j fun y => v y i) := fun i j =>
    contDiff_partialD (hc i) (by norm_num) j
  have two : ∀ (g : Space 2 → ℝ) y w, fderiv ℝ g y w = w 0 * partialD 0 g y + w 1 * partialD 1 g y := by
    intro g y w
    have hw : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [hw]
    simp [partialD]
  have hT : ContDiff ℝ 1 fun y => fderiv ℝ v y (v y) := (hv.fderiv_right (by norm_num)).clm_apply hv1
  have hd := hdiv x
  rw [divergence_eq_sum, Fin.sum_univ_two, fderiv_apply_comp hv1, fderiv_apply_comp hv1] at hd
  change partialD 0 (fun y => v y 0) x + partialD 1 (fun y => v y 1) x = 0 at hd
  rw [vorticity_eq hT, vorticity_eq hv1, two]
  simp only [fderiv_apply_comp hv1, two]
  rw [partialD_add ((hc1 0).mul (h1 1 0)) ((hc1 1).mul (h1 1 1)),
    partialD_add ((hc1 0).mul (h1 0 0)) ((hc1 1).mul (h1 0 1)),
    partialD_sub (h1 _ _) (h1 _ _), partialD_sub (h1 _ _) (h1 _ _)]
  simp only [partialD_mul (hc1 _) (h1 _ _)]
  rw [partialD_comm (hc 1) 0 1, partialD_comm (hc 0) 1 0]
  linear_combination (partialD 0 (fun y => v y 1) x - partialD 1 (fun y => v y 0) x) * hd

end ClayNavierStokes
