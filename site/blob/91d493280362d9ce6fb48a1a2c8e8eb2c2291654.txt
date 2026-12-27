import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.NS3D.TimeSet

/-!
# Row P: mirror symmetry stays, and nothing flows through the walls (`n : ℕ`, `ν ≥ 0`)

If a smooth 1-periodic unforced solution `(v, p)` on `[0, T]` (`ν ≥ 0`, `0 < T`) starts symmetric
under reflection across the hyperplane `x_k = 0` (`u₀ (mirror k x) = mirror k (u₀ x)`), then:

1. it stays mirror-symmetric for all `t ∈ [0, T]`, and
2. nothing flows through either mirror wall `x_k = 0` or `x_k = 1/2` (`v x t k = 0` there; particle
   paths are not formalized here).

Prior art: `chubbybrookloachh/navier-stokes-lean` (24 Nov 2026, `mirror_invariant`) proved the core
in Lean for 3D, `ν > 0`, and `x₃ = 0` only (see `research/lean/mirror-prior-art.md` on
`work/4159-msrc`). This proof covers every dimension `n : ℕ`, every coordinate direction `k : Fin n`,
viscosity `ν = 0` (Euler) as well as `ν > 0`, and both walls `x_k = 0` and `x_k = 1/2`.

The reflected pair `(x, t) ↦ (mirror k (v (mirror k x) t), p (mirror k x) t)` solves the exact same
equations from the same initial datum (`mirror_solution`), so `NSOn.unique` forces the two to agree.
-/

open Set InnerProductSpace ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Mirror

variable {n : ℕ}

/-- Reflection across the hyperplane `x_k = 0`. -/
noncomputable def mirror (k : Fin n) (x : Space n) : Space n :=
  x - (2 * x k) • EuclideanSpace.single k 1

@[simp] lemma mirror_apply_self (k : Fin n) (x : Space n) : mirror k x k = -x k := by
  simp [mirror]
  ring

@[simp] lemma mirror_apply_of_ne (k : Fin n) {i : Fin n} (h : i ≠ k) (x : Space n) :
    mirror k x i = x i := by
  simp [mirror, h]

lemma mirror_apply (k : Fin n) (x : Space n) (i : Fin n) :
    mirror k x i = if i = k then -x i else x i := by
  split_ifs with h
  · subst h; exact mirror_apply_self i x
  · exact mirror_apply_of_ne k h x

@[simp] lemma mirror_invol (k : Fin n) (x : Space n) : mirror k (mirror k x) = x := by
  ext i
  by_cases h : i = k
  · subst h; simp
  · simp [h]

/-- `mirror k` as a continuous linear map. -/
noncomputable def mirrorCLM (k : Fin n) : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.id ℝ (Space n) -
    (2 • (EuclideanSpace.proj k : Space n →L[ℝ] ℝ)).smulRight (EuclideanSpace.single k 1)

@[simp] lemma mirrorCLM_apply (k : Fin n) (x : Space n) : mirrorCLM k x = mirror k x := by
  ext i
  simp [mirrorCLM, mirror]

lemma mirror_eq_clm (k : Fin n) : mirror k = mirrorCLM k := funext fun x => (mirrorCLM_apply k x).symm

/-- `mirror k` as a linear isometry equivalence. -/
noncomputable def mirrorLIE (k : Fin n) : Space n ≃ₗᵢ[ℝ] Space n where
  toLinearMap := (mirrorCLM k).toLinearMap
  invFun := mirror k
  left_inv x := by change mirror k (mirrorCLM k x) = x; rw [mirrorCLM_apply, mirror_invol]
  right_inv x := by change mirrorCLM k (mirror k x) = x; rw [mirrorCLM_apply, mirror_invol]
  norm_map' x := by
    have hsq : ‖mirrorCLM k x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mirrorCLM_apply, mirror_apply]
      split_ifs <;> simp
    have h1 := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using h1

@[simp] lemma mirrorLIE_apply (k : Fin n) (x : Space n) : mirrorLIE k x = mirror k x :=
  mirrorCLM_apply k x

lemma mirror_single_self (k : Fin n) :
    mirror k (EuclideanSpace.single k 1) = -EuclideanSpace.single k 1 := by
  ext i
  by_cases h : i = k
  · subst h; simp
  · simp [h]

lemma mirror_single_of_ne (k : Fin n) {i : Fin n} (h : i ≠ k) :
    mirror k (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 := by
  ext j
  by_cases hj : j = k
  · subst hj; simp [h.symm]
  · simp [hj]

lemma mirror_add (k : Fin n) (x y : Space n) : mirror k (x + y) = mirror k x + mirror k y := by
  ext i; simp only [mirror_apply, PiLp.add_apply]; split_ifs <;> ring

lemma mirror_sub (k : Fin n) (x y : Space n) : mirror k (x - y) = mirror k x - mirror k y := by
  ext i; simp only [mirror_apply, PiLp.sub_apply]; split_ifs <;> ring

lemma mirror_neg (k : Fin n) (x : Space n) : mirror k (-x) = -mirror k x := by
  ext i; simp only [mirror_apply, PiLp.neg_apply]; split_ifs <;> ring

lemma isOnePeriodic_comp_mirror {α : Sort*} (k : Fin n) {f : Space n → α} (hf : IsOnePeriodic f) :
    IsOnePeriodic (fun x => f (mirror k x)) := by
  intro x i
  dsimp only
  by_cases h : i = k
  · subst h
    rw [mirror_add, mirror_single_self]
    have h1 := hf (mirror i x - EuclideanSpace.single i 1) i
    rw [sub_add_cancel] at h1
    simpa [sub_eq_add_neg] using h1.symm
  · rw [mirror_add, mirror_single_of_ne k h]
    exact hf (mirror k x) i

lemma mirror_contDiff (k : Fin n) : ContDiff ℝ ∞ (mirror k) := by
  rw [mirror_eq_clm k]
  exact (mirrorCLM k).contDiff

lemma fderiv_comp_mirror_vec (k : Fin n) {u : Space n → Space n} (hu : Differentiable ℝ u)
    (x : Space n) :
    fderiv ℝ (fun y => mirror k (u (mirror k y))) x =
      (mirrorCLM k).comp ((fderiv ℝ u (mirror k x)).comp (mirrorCLM k)) := by
  have h1 : HasFDerivAt (fun y => mirrorCLM k y) (mirrorCLM k) x := (mirrorCLM k).hasFDerivAt
  have h2 : HasFDerivAt u (fderiv ℝ u (mirror k x)) (mirrorCLM k x) := by
    rw [mirrorCLM_apply]; exact (hu (mirror k x)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => mirrorCLM k (u (mirrorCLM k y)))
      ((mirrorCLM k).comp ((fderiv ℝ u (mirror k x)).comp (mirrorCLM k))) x :=
    (mirrorCLM k).hasFDerivAt.comp x (h2.comp x h1)
  have heq : (fun y => mirror k (u (mirror k y))) = fun y => mirrorCLM k (u (mirrorCLM k y)) :=
    funext fun y => by simp
  rw [heq, h3.fderiv]

lemma gradient_comp_mirror (k : Fin n) {q : Space n → ℝ} (hq : Differentiable ℝ q) (x : Space n) :
    gradient (fun y => q (mirror k y)) x = mirror k (gradient q (mirror k x)) := by
  have hfd : HasFDerivAt (fun y => q (mirrorCLM k y)) ((fderiv ℝ q (mirror k x)).comp (mirrorCLM k)) x := by
    have hq' : HasFDerivAt q (fderiv ℝ q (mirror k x)) (mirrorCLM k x) := by
      rw [mirrorCLM_apply]; exact (hq (mirror k x)).hasFDerivAt
    exact hq'.comp x (mirrorCLM k).hasFDerivAt
  have heq : (fun y => q (mirror k y)) = fun y => q (mirrorCLM k y) := funext fun y => by simp
  refine ext_inner_right ℝ fun y => ?_
  rw [heq, gradient, hfd.fderiv, InnerProductSpace.toDual_symm_apply]
  have hy : y = mirrorLIE k (mirror k y) := by simp
  calc (fderiv ℝ q (mirror k x)) (mirrorCLM k y)
      = inner ℝ (gradient q (mirror k x)) (mirror k y) := by
          simp [gradient, InnerProductSpace.toDual_symm_apply]
    _ = inner ℝ (mirrorLIE k (gradient q (mirror k x))) (mirrorLIE k (mirror k y)) :=
          ((mirrorLIE k).inner_map_map _ _).symm
    _ = inner ℝ (mirror k (gradient q (mirror k x))) y := by simp [mirrorLIE_apply]

lemma laplacian_comp_mirror_vec (k : Fin n) {u : Space n → Space n} (hu : ContDiff ℝ 2 u) (x : Space n) :
    Δ (fun y => mirror k (u (mirror k y))) x = mirror k (Δ u (mirror k x)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 : Δ (fun y => mirror k (u (mirror k y))) x =
      ∑ i, iteratedFDeriv ℝ 2 (fun y => mirror k (u (mirror k y))) x ![b i, b i] :=
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x
  have h2 : Δ u (mirror k x) = ∑ i, iteratedFDeriv ℝ 2 u (mirror k x) ![b i, b i] :=
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) (mirror k x)
  rw [h1, h2]
  have hmap : mirror k (∑ i, iteratedFDeriv ℝ 2 u (mirror k x) ![b i, b i]) =
      ∑ i, mirror k (iteratedFDeriv ℝ 2 u (mirror k x) ![b i, b i]) := by
    simp only [← mirrorCLM_apply, map_sum]
  rw [hmap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hf1 : fderiv ℝ (fun y => mirror k (u (mirror k y))) =
      fun y => (mirrorCLM k).comp ((fderiv ℝ u (mirror k y)).comp (mirrorCLM k)) :=
    funext fun y => fderiv_comp_mirror_vec k (hu.differentiable (by norm_num)) y
  rw [hf1]
  have hD : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (mirror k x)) (mirrorCLM k x) := by
    rw [mirrorCLM_apply]
    exact ((hu.fderiv_right (by norm_num)).differentiable one_ne_zero (mirror k x)).hasFDerivAt
  let L : (Space n →L[ℝ] Space n) →L[ℝ] (Space n →L[ℝ] Space n) :=
    ((ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n)) (mirrorCLM k)).comp
      ((ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n)).flip (mirrorCLM k))
  have htot : HasFDerivAt (fun y => L (fderiv ℝ u (mirrorCLM k y)))
      (L.comp ((fderiv ℝ (fderiv ℝ u) (mirror k x)).comp (mirrorCLM k))) x :=
    L.hasFDerivAt.comp x (hD.comp x (mirrorCLM k).hasFDerivAt)
  have heq : (fun y => (mirrorCLM k).comp ((fderiv ℝ u (mirror k y)).comp (mirrorCLM k))) =
      fun y => L (fderiv ℝ u (mirrorCLM k y)) :=
    funext fun y => by simp [L]
  rw [heq, htot.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, mirrorCLM_apply, b, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases hik : i = k
  · subst hik
    simp [mirror_single_self]
  · rw [mirror_single_of_ne k hik]

lemma divergence_comp_mirror (k : Fin n) {u : Space n → Space n} (hu : Differentiable ℝ u)
    (x : Space n) :
    divergence (fun y => mirror k (u (mirror k y))) x = divergence u (mirror k x) := by
  rw [divergence_eq_sum, divergence_eq_sum, fderiv_comp_mirror_vec k hu x]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply, mirrorCLM_apply]
  by_cases hik : i = k
  · subst hik
    rw [mirror_single_self, map_neg, mirror_apply_self, PiLp.neg_apply, neg_neg]
  · rw [mirror_single_of_ne k hik, mirror_apply_of_ne k hik]

/-- Reflecting space and velocity across `x_k = 0` preserves smooth 1-periodic unforced solutions. -/
theorem mirror_solution (k : Fin n) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {nu : ℝ}
    {u₀ : Space n → Space n} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (hsol : PeriodicSolutionOn J nu u₀ v p) :
    PeriodicSolutionOn J nu
      (fun x => mirror k (u₀ (mirror k x)))
      (fun x t => mirror k (v (mirror k x) t))
      (fun x t => p (mirror k x) t) := by
  have hmaps : MapsTo (fun z : Space n × ℝ => (mirror k z.1, z.2)) (univ ×ˢ J) (univ ×ˢ J) :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  have hmp : ContDiff ℝ ∞ fun z : Space n × ℝ => (mirror k z.1, z.2) :=
    ((mirror_contDiff k).comp contDiff_fst).prodMk contDiff_snd
  have hslice_v : ∀ t ∈ J, ContDiff ℝ ∞ (v · t) := fun t ht =>
    contDiffOn_univ.1 fun x _ =>
      (hsol.velocity_smooth (x, t) ⟨mem_univ _, ht⟩).comp (t := univ ×ˢ J) x
        (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  have hslice_p : ∀ t ∈ J, ContDiff ℝ ∞ (p · t) := fun t ht =>
    contDiffOn_univ.1 fun x _ =>
      (hsol.pressure_smooth (x, t) ⟨mem_univ _, ht⟩).comp (t := univ ×ˢ J) x
        (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  refine ⟨fun x t ht => ?_, fun x t ht => ?_, fun x => by simp [hsol.initial_condition],
    (mirror_contDiff k).comp_contDiffOn (hsol.velocity_smooth.comp hmp.contDiffOn hmaps),
    hsol.pressure_smooth.comp hmp.contDiffOn hmaps,
    fun t ht x i => congrArg (mirror k) (isOnePeriodic_comp_mirror k (hsol.isOnePeriodic_velocity t ht) x i),
    fun t ht => isOnePeriodic_comp_mirror k (hsol.isOnePeriodic_pressure t ht)⟩
  · have sv := hslice_v t ht
    have sp := hslice_p t ht
    have hv_t : ContDiffOn ℝ ∞ (v (mirror k x) ·) J :=
      hsol.velocity_smooth.comp (t := univ ×ˢ J) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩
    have hdt : derivWithin (fun s => mirror k (v (mirror k x) s)) J t =
        mirror k (derivWithin (v (mirror k x) ·) J t) := by
      have heq : (fun s => mirror k (v (mirror k x) s)) = (mirrorCLM k) ∘ (v (mirror k x) ·) :=
        funext fun s => by simp
      have hd := (hv_t.differentiableOn (by simp) t ht).hasDerivWithinAt
      rw [heq, ((mirrorCLM k).hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin (hJ t ht),
        mirrorCLM_apply]
    rw [hdt, fderiv_comp_mirror_vec k (sv.differentiable (by simp)),
      laplacian_comp_mirror_vec k (sv.of_le (by simp)),
      gradient_comp_mirror k (sp.differentiable (by simp))]
    have h := congrArg (mirror k) (hsol.navier_stokes (mirror k x) t ht)
    have hfd_eq : ((mirrorCLM k).comp ((fderiv ℝ (v · t) (mirror k x)).comp (mirrorCLM k)))
        (mirror k (v (mirror k x) t)) = mirror k (fderiv ℝ (v · t) (mirror k x) (v (mirror k x) t)) := by
      simp [mirror_invol]
    rw [hfd_eq]
    have hm1 : mirror k (derivWithin (v (mirror k x) ·) J t +
        fderiv ℝ (v · t) (mirror k x) (v (mirror k x) t)) =
      mirror k (derivWithin (v (mirror k x) ·) J t) +
        mirror k (fderiv ℝ (v · t) (mirror k x) (v (mirror k x) t)) :=
      mirror_add k _ _
    have hm2 : mirror k (nu • Δ (v · t) (mirror k x) - gradient (p · t) (mirror k x)) =
        nu • mirror k (Δ (v · t) (mirror k x)) - mirror k (gradient (p · t) (mirror k x)) := by
      simp only [← mirrorCLM_apply, map_sub, map_smul]
    rwa [hm1, hm2] at h
  · rw [divergence_comp_mirror k ((hslice_v t ht).differentiable (by simp))]
    exact hsol.div_free (mirror k x) t ht

/-- **Row P: Mirror symmetry stays, and nothing flows through either wall.**
In every dimension `n : ℕ`, every coordinate direction `k : Fin n`, and for every `ν ≥ 0`
(including Euler `ν = 0`), a smooth 1-periodic unforced solution on `[0, T]` (`0 < T`) that starts
mirror-symmetric across `x_k = 0` keeps that symmetry throughout `[0, T]`, and nothing flows
through either mirror wall `x_k = 0` or `x_k = 1/2` (`v x t k = 0` there; particle paths are not
formalized here). Earlier Lean prior art (`chubbybrookloachh/navier-stokes-lean`, 24 Nov 2026,
`mirror_invariant`) covers 3D, `ν > 0`, and `x₃ = 0` only. -/
theorem mirror_symmetry_preserved (k : Fin n) {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ : Space n → Space n} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (hsol : PeriodicSolutionOn (Icc 0 T) nu u₀ v p)
    (hsym : ∀ x, u₀ (mirror k x) = mirror k (u₀ x)) :
    (∀ t ∈ Icc 0 T, ∀ x, v (mirror k x) t = mirror k (v x t)) ∧
    (∀ t ∈ Icc 0 T, ∀ x, x k = 0 ∨ x k = 1 / 2 → v x t k = 0) := by
  have h1 : NSOn nu (Icc 0 T) v p := fun t ht =>
    ⟨fun x => hsol.navier_stokes x t ht, fun x => hsol.div_free x t ht,
      fun x => hsol.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
      fun x => hsol.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
      hsol.isOnePeriodic_velocity t ht, hsol.isOnePeriodic_pressure t ht⟩
  have hmr := mirror_solution k (uniqueDiffOn_Icc hT) hsol
  have h2 : NSOn nu (Icc 0 T) (fun x t => mirror k (v (mirror k x) t)) (fun x t => p (mirror k x) t) :=
    fun t ht =>
      ⟨fun x => hmr.navier_stokes x t ht, fun x => hmr.div_free x t ht,
        fun x => hmr.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
        fun x => hmr.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
        hmr.isOnePeriodic_velocity t ht, hmr.isOnePeriodic_pressure t ht⟩
  have h0 : ∀ x, v x 0 = mirror k (v (mirror k x) 0) := fun x => by
    rw [hsol.initial_condition x, hsol.initial_condition (mirror k x), hsym x, mirror_invol]
  have heq : ∀ t ∈ Icc 0 T, ∀ x, v (mirror k x) t = mirror k (v x t) := fun t ht x => by
    have h := h1.unique hnu hT h2 h0 t ht x
    have hm := congrArg (mirror k) h
    simpa [mirror_invol] using hm.symm
  refine ⟨heq, fun t ht x hx => ?_⟩
  rcases hx with hx0 | hxhalf
  · have hfix : mirror k x = x := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [hx0]
      · simp [hik]
    have hsym_x := heq t ht x
    rw [hfix] at hsym_x
    have hk := congrArg (fun w : Space n => w k) hsym_x
    rw [mirror_apply_self] at hk
    linarith
  · have hshift : mirror k x + EuclideanSpace.single k 1 = x := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [hxhalf]; norm_num
      · simp [hik]
    have hper : v (mirror k x) t = v x t := by
      have hp := hsol.isOnePeriodic_velocity t ht (mirror k x) k
      dsimp only at hp
      rw [hshift] at hp
      exact hp.symm
    have hsym_x := heq t ht x
    rw [hper] at hsym_x
    have hk := congrArg (fun w : Space n => w k) hsym_x
    rw [mirror_apply_self] at hk
    linarith

end LeanBoard.Mirror
