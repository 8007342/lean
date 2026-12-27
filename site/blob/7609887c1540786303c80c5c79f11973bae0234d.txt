import LeanBoard.HeightIndep.Symmetry
import LeanBoard.HeightIndep.MaxPrinciple
import LeanBoard.NS2D.Global
import LeanBoard.Euler2D.Global

/-!
# `D2`: horizontal 2D reduction and vertical advection-diffusion (`ν ≥ 0`)

For a height-independent smooth periodic 3D flow `(v, p)` on `[0, S]` (`0 ≤ nu`):
1. The horizontal components `U (y, t) = (v₀(y₀, y₁, 0, t), v₁(y₀, y₁, 0, t))` and pressure
   `P (y, t) = p(y₀, y₁, 0, t)` solve the 2D periodic Navier–Stokes/Euler system `NSOn nu (Icc 0 S) U P`.
2. The vertical component `w (y, t) = v₂(y₀, y₁, 0, t)` solves the 2D linear advection-diffusion equation
   `∂ₜ w + (U · ∇₂) w = ν Δ₂ w` (since `D 2 (p · t) = 0` from `D1`).
3. By 2D global regularity (`NS2D.ns2d_global_regularity` for `nu > 0`; `Euler2D.plane_euler_global` for `nu = 0`)
   and 2D uniqueness (`NSOn.unique`), for every `T > 0` there exist constants `M_U ≥ 0` and `W_2D ≥ 0`
   depending only on `(nu, u₀, T)` (independent of `S ≤ T`) bounding `‖∇₂ U‖` and `|ω_2D(U)|` on `[0, S]`.

Plan: `plan/ns-after-bkm.md` (Section 6, Candidate (d)).
-/

open MeasureTheory Set Filter Topology InnerProductSpace ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.HeightIndep

/-! ### Linear projection `ℝ³ → ℝ²` and lift `ℝ² → ℝ³` -/

/-- Projection `(x₀, x₁, x₂) ↦ (x₀, x₁)` as a continuous linear map `Space 3 →L[ℝ] Space 2`. -/
noncomputable def proj2L : Space 3 →L[ℝ] Space 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- Lift `(y₀, y₁) ↦ (y₀, y₁, 0)` as a continuous linear map `Space 2 →L[ℝ] Space 3`. -/
noncomputable def lift2L : Space 2 →L[ℝ] Space 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 0, y 1, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- Horizontal 2D velocity `U(y, t) = (v₀(y₀, y₁, 0, t), v₁(y₀, y₁, 0, t))`. -/
noncomputable def horizVel (v : Space 3 → ℝ → Space 3) : Space 2 → ℝ → Space 2 :=
  fun y t => proj2L (v (lift2L y) t)

/-- Vertical velocity component `w(y, t) = v₂(y₀, y₁, 0, t)`. -/
noncomputable def vertVel (v : Space 3 → ℝ → Space 3) : Space 2 → ℝ → ℝ :=
  fun y t => v (lift2L y) t 2

/-- Restricted 2D pressure `P(y, t) = p(y₀, y₁, 0, t)`. -/
noncomputable def horizPres (p : Space 3 → ℝ → ℝ) : Space 2 → ℝ → ℝ :=
  fun y t => p (lift2L y) t

lemma proj2L_apply (x : Space 3) (i : Fin 2) : proj2L x i = x i.castSucc := by
  fin_cases i <;> rfl

lemma lift2L_apply_castSucc (y : Space 2) (i : Fin 2) : lift2L y i.castSucc = y i := by
  fin_cases i <;> rfl

lemma lift2L_apply_two (y : Space 2) : lift2L y 2 = 0 := rfl

lemma proj2L_lift2L (y : Space 2) : proj2L (lift2L y) = y := by
  ext i; fin_cases i <;> rfl

lemma lift2L_proj2L_add (x : Space 3) :
    lift2L (proj2L x) + x 2 • EuclideanSpace.single 2 (1 : ℝ) = x := by
  ext i; fin_cases i <;> simp [lift2L, proj2L]

lemma lift2L_single (i : Fin 2) :
    lift2L (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i.castSucc (1 : ℝ) := by
  ext k; fin_cases i <;> fin_cases k <;> simp [lift2L]

lemma proj2L_single_castSucc (i : Fin 2) :
    proj2L (EuclideanSpace.single i.castSucc (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
  ext k; fin_cases i <;> fin_cases k <;> simp [proj2L]

lemma proj2L_single_two : proj2L (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by
  ext k; fin_cases k <;> simp [proj2L]

lemma IsHeightIndep.eq_lift2L_proj2L {F : Type*} {f : Space 3 → F} (hhi : IsHeightIndep f) (x : Space 3) :
    f (lift2L (proj2L x)) = f x := by
  rw [← hhi (lift2L (proj2L x)) (x 2), lift2L_proj2L_add]

/-! ### Calculus reductions for height-independent fields -/

lemma fderiv_comp_lift2L {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space 3 → F} (hf : ContDiff ℝ ∞ f) (y w : Space 2) :
    fderiv ℝ (fun z => f (lift2L z)) y w = fderiv ℝ f (lift2L y) (lift2L w) := by
  have h := ((hf.differentiable (by simp) (lift2L y)).hasFDerivAt.comp y lift2L.hasFDerivAt).fderiv
  simpa [Function.comp_def] using congrArg (fun L => L w) h

lemma fderiv_heightIndep_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space 3 → F} (hf : ContDiff ℝ ∞ f) (hhi : IsHeightIndep f) (y : Space 2) (z : Space 3) :
    fderiv ℝ f (lift2L y) z = fderiv ℝ (fun w => f (lift2L w)) y (proj2L z) := by
  have hz : z = lift2L (proj2L z) + z 2 • EuclideanSpace.single 2 (1 : ℝ) := (lift2L_proj2L_add z).symm
  conv_lhs => rw [hz]
  rw [map_add, map_smul, show fderiv ℝ f (lift2L y) (EuclideanSpace.single 2 1) = 0 from
    D2_eq_zero_of_heightIndep hf hhi (lift2L y), smul_zero, add_zero]
  exact (fderiv_comp_lift2L hf y (proj2L z)).symm

lemma laplacian_comp_lift2L {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space 3 → F} (hf : ContDiff ℝ ∞ f) (hhi : IsHeightIndep f) (y : Space 2) :
    Δ f (lift2L y) = Δ (fun w => f (lift2L w)) y := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis (fun w => f (lift2L w)) (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  have hterm : ∀ i : Fin 2,
      iteratedFDeriv ℝ 2 f (lift2L y) ![EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc,
          EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc] =
        iteratedFDeriv ℝ 2 (fun w => f (lift2L w)) y ![EuclideanSpace.basisFun (Fin 2) ℝ i,
          EuclideanSpace.basisFun (Fin 2) ℝ i] := by
    intro i
    let ei : Space 2 := EuclideanSpace.single i 1
    let ei3 : Space 3 := EuclideanSpace.single i.castSucc 1
    have hei : lift2L ei = ei3 := lift2L_single i
    simp only [EuclideanSpace.basisFun_apply]
    change iteratedFDeriv ℝ 2 f (lift2L y) ![ei3, ei3] = iteratedFDeriv ℝ 2 (fun w => f (lift2L w)) y ![ei, ei]
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    have hf1 : ∀ w, fderiv ℝ (fun z => f (lift2L z)) w ei = fderiv ℝ f (lift2L w) ei3 := fun w => by
      rw [fderiv_comp_lift2L hf w ei, hei]
    have hclm1 := (((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) (lift2L y)).hasFDerivAt).clm_apply
      (hasFDerivAt_const ei3 (lift2L y))
    have hclm2 := ((((hf.comp lift2L.contDiff).fderiv_right (m := 1) (by simp)).differentiable (by simp) y).hasFDerivAt).clm_apply
      (hasFDerivAt_const ei y)
    have hcomp := (hclm1.comp y lift2L.hasFDerivAt).fderiv
    have heq_fn : (fun w => fderiv ℝ f (lift2L w) ei3) = fun w => fderiv ℝ (fun z => f (lift2L z)) w ei :=
      funext fun w => (hf1 w).symm
    have c1 : fderiv ℝ (fun w => fderiv ℝ f (lift2L w) ei3) y ei =
        fderiv ℝ (fderiv ℝ f) (lift2L y) ei3 ei3 := by
      have := congrArg (fun L => L ei) hcomp
      simpa [Function.comp_def, hei] using this
    have c2 : fderiv ℝ (fun w => fderiv ℝ (fun z => f (lift2L z)) w ei) y ei =
        fderiv ℝ (fderiv ℝ (fun z => f (lift2L z))) y ei ei := by
      simpa [Function.comp_def] using congrArg (fun L => L ei) hclm2.fderiv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← c1, heq_fn, c2]
  have h2zero : iteratedFDeriv ℝ 2 f (lift2L y) ![EuclideanSpace.basisFun (Fin 3) ℝ 2,
      EuclideanSpace.basisFun (Fin 3) ℝ 2] = 0 := by
    let e2 : Space 3 := EuclideanSpace.single 2 1
    simp only [EuclideanSpace.basisFun_apply]
    change iteratedFDeriv ℝ 2 f (lift2L y) ![e2, e2] = 0
    rw [iteratedFDeriv_two_apply]
    have hclm := (((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) (lift2L y)).hasFDerivAt).clm_apply
      (hasFDerivAt_const e2 (lift2L y))
    have hzero_fn : (fun z => fderiv ℝ f z e2) = fun _ => (0 : F) :=
      funext fun z => D2_eq_zero_of_heightIndep hf hhi z
    have c := congrArg (fun L => L e2) hclm.fderiv
    rw [hzero_fn] at c
    simp at c
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact c.symm
  rw [Fin.sum_univ_three, Fin.sum_univ_two]
  have h0 := hterm 0
  have h1 := hterm 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
  rw [h0, h1, h2zero, add_zero]

lemma clm_laplacian {n : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : Space n → F} (hf : ContDiff ℝ ∞ f) (y : Space n) :
    L (Δ f y) = Δ (fun w => L (f w)) y := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis (fun w => L (f w)) (EuclideanSpace.basisFun (Fin n) ℝ),
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let ei : Space n := EuclideanSpace.basisFun (Fin n) ℝ i
  change L (iteratedFDeriv ℝ 2 f y ![ei, ei]) = iteratedFDeriv ℝ 2 (fun w => L (f w)) y ![ei, ei]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hf1 : (fun w => fderiv ℝ (fun z => L (f z)) w ei) = fun w => L (fderiv ℝ f w ei) := funext fun w => by
    have h := (L.hasFDerivAt.comp w (hf.differentiable (by simp) w).hasFDerivAt).fderiv
    simpa [Function.comp_def] using congrArg (fun A => A ei) h
  have hclm1 := (((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) y).hasFDerivAt).clm_apply
    (hasFDerivAt_const ei y)
  have hclm2 := ((((L.contDiff.comp hf).fderiv_right (m := 1) (by simp)).differentiable (by simp) y).hasFDerivAt).clm_apply
    (hasFDerivAt_const ei y)
  have hcomp := (L.hasFDerivAt.comp y hclm1).fderiv
  have c1 : fderiv ℝ (fun w => L (fderiv ℝ f w ei)) y ei = L (fderiv ℝ (fderiv ℝ f) y ei ei) := by
    simpa [Function.comp_def] using congrArg (fun A => A ei) hcomp
  have c2 : fderiv ℝ (fun w => fderiv ℝ (fun z => L (f z)) w ei) y ei =
      fderiv ℝ (fderiv ℝ (fun z => L (f z))) y ei ei := by
    simpa [Function.comp_def] using congrArg (fun A => A ei) hclm2.fderiv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← c1, ← hf1, c2]

lemma divergence_comp_lift2L {f : Space 3 → Space 3} (hf : ContDiff ℝ ∞ f) (hhi : IsHeightIndep f) (y : Space 2) :
    divergence (fun w => proj2L (f (lift2L w))) y = divergence f (lift2L y) := by
  rw [divergence, divergence,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ),
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    ContinuousLinearMap.coe_coe]
  have hproj_f : ∀ i : Fin 2,
      fderiv ℝ (fun w => proj2L (f (lift2L w))) y (EuclideanSpace.single i 1) i =
        fderiv ℝ f (lift2L y) (EuclideanSpace.single i.castSucc 1) i.castSucc := fun i => by
    have h1 := (proj2L.hasFDerivAt.comp y ((hf.comp lift2L.contDiff).differentiable (by simp) y).hasFDerivAt).fderiv
    have h2 := congrArg (fun L => L (EuclideanSpace.single i 1) i) h1
    change fderiv ℝ (fun w => proj2L (f (lift2L w))) y (EuclideanSpace.single i 1) i = _ at h2
    simp only [ContinuousLinearMap.comp_apply, proj2L_apply, Function.comp_def] at h2
    rw [h2, fderiv_comp_lift2L hf y (EuclideanSpace.single i 1), lift2L_single]
  have h2zero : fderiv ℝ f (lift2L y) (EuclideanSpace.single 2 1) 2 = 0 := by
    rw [show fderiv ℝ f (lift2L y) (EuclideanSpace.single 2 1) = 0 from D2_eq_zero_of_heightIndep hf hhi (lift2L y)]
    rfl
  have h0 := hproj_f 0
  have h1 := hproj_f 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
  rw [h0, h1, h2zero, add_zero]

lemma gradient_comp_lift2L {q : Space 3 → ℝ} (hq : ContDiff ℝ ∞ q) (y : Space 2) :
    gradient (fun w => q (lift2L w)) y = proj2L (gradient q (lift2L y)) := by
  ext i
  rw [proj2L_apply, gradient_apply, gradient_apply]
  simp only [D]
  rw [fderiv_comp_lift2L hq y (EuclideanSpace.single i 1), lift2L_single]

/-! ### `D2a`: horizontal velocity solves 2D Navier–Stokes / Euler -/

/-- **D2a:** For a height-independent smooth periodic 3D solution `(v, p)` on `[0, S]` (`0 ≤ nu`),
the horizontal velocity `horizVel v` and restricted pressure `horizPres p` solve the 2D equations `NSOn nu (Icc 0 S)`. -/
theorem horizVel_nsOn {nu S : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (hv : NSOn nu (Icc 0 S) v p) (h0 : IsHeightIndep (v · 0)) :
    NSOn nu (Icc 0 S) (horizVel v) (horizPres p) := by
  have hhi_v := velocity_height_indep hnu hS hv h0
  have hJ : UniqueDiffOn ℝ (Icc (0 : ℝ) S) := uniqueDiffOn_Icc hS
  intro t ht
  have H := hv t ht
  have hsv : ContDiff ℝ ∞ (v · t) := contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
    (g := fun z : Space 3 × ℝ => v z.1 z.2) (f := fun w : Space 3 => (w, t)) x (H.vel x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  have hsp : ContDiff ℝ ∞ (p · t) := contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
    (g := fun z : Space 3 × ℝ => p z.1 z.2) (f := fun w : Space 3 => (w, t)) x (H.pre x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  have hlift_map : MapsTo (fun z : Space 2 × ℝ => ((lift2L z.1, z.2) : Space 3 × ℝ))
      (univ ×ˢ Icc 0 S) (univ ×ˢ Icc 0 S) := fun z hz => ⟨mem_univ _, hz.2⟩
  have hlift_smooth : ContDiff ℝ ∞ fun z : Space 2 × ℝ => ((lift2L z.1, z.2) : Space 3 × ℝ) :=
    (lift2L.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨fun y => ?_, fun y => ?_,
    fun y => proj2L.contDiff.contDiffWithinAt.comp (y, t)
      (ContDiffWithinAt.comp (g := fun z : Space 3 × ℝ => v z.1 z.2) (y, t) (H.vel (lift2L y))
        hlift_smooth.contDiffWithinAt hlift_map) (mapsTo_univ _ _),
    fun y => ContDiffWithinAt.comp (g := fun z : Space 3 × ℝ => p z.1 z.2) (y, t) (H.pre (lift2L y))
      hlift_smooth.contDiffWithinAt hlift_map,
    fun y i => by
      simp only [horizVel, map_add, lift2L_single]
      exact congrArg proj2L (H.per_v (lift2L y) i.castSucc),
    fun y i => by
      simp only [horizPres, map_add, lift2L_single]
      exact H.per_p (lift2L y) i.castSucc⟩
  · -- Momentum equation: apply `proj2L` to the 3D equation at `lift2L y`:
    have he := congrArg proj2L (H.eqn (lift2L y))
    have hv_time : DifferentiableWithinAt ℝ (v (lift2L y) ·) (Icc 0 S) t := by
      have h1 : ContDiffWithinAt ℝ ∞ (v (lift2L y) ·) (Icc 0 S) t :=
        ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S) (g := fun z : Space 3 × ℝ => v z.1 z.2)
          (f := fun s : ℝ => (lift2L y, s)) t (H.vel (lift2L y))
          (contDiff_const.prodMk contDiff_id).contDiffWithinAt fun s hs => ⟨mem_univ _, hs⟩
      exact h1.differentiableWithinAt (by simp)
    have hdt : derivWithin (horizVel v y ·) (Icc 0 S) t = proj2L (derivWithin (v (lift2L y) ·) (Icc 0 S) t) := by
      have h := (proj2L.hasFDerivAt.comp_hasDerivWithinAt t hv_time.hasDerivWithinAt).derivWithin (hJ t ht)
      simpa [horizVel, Function.comp_def] using h
    have hadv : fderiv ℝ (horizVel v · t) y (horizVel v y t) =
        proj2L (fderiv ℝ (v · t) (lift2L y) (v (lift2L y) t)) := by
      have h1 := (proj2L.hasFDerivAt.comp y ((hsv.comp lift2L.contDiff).differentiable (by simp) y).hasFDerivAt).fderiv
      have h2 := congrArg (fun L => L (horizVel v y t)) h1
      change fderiv ℝ (horizVel v · t) y (horizVel v y t) =
        proj2L (fderiv ℝ (fun w => v (lift2L w) t) y (proj2L (v (lift2L y) t))) at h2
      rw [h2, ← fderiv_heightIndep_eq hsv (hhi_v t ht) y (v (lift2L y) t)]
    have hlap : Δ (horizVel v · t) y = proj2L (Δ (v · t) (lift2L y)) := by
      have hvf : ContDiff ℝ ∞ (fun w => v (lift2L w) t) := hsv.comp lift2L.contDiff
      rw [laplacian_comp_lift2L hsv (hhi_v t ht) y, clm_laplacian proj2L hvf y]
      rfl
    have hgrad : gradient (horizPres p · t) y = proj2L (gradient (p · t) (lift2L y)) :=
      gradient_comp_lift2L hsp y
    rw [hdt, hadv, hlap, hgrad]
    simpa [map_add, map_sub, map_smul] using he
  · -- Divergence-free:
    change divergence (fun w => proj2L (v (lift2L w) t)) y = 0
    rw [divergence_comp_lift2L hsv (hhi_v t ht) y]
    exact H.div_free (lift2L y)

/-! ### `D2b`: vertical velocity satisfies 2D linear advection-diffusion -/

/-- **D2b:** For a height-independent smooth periodic 3D solution `(v, p)` on `[0, S]` (`0 ≤ nu`),
the vertical component `w = vertVel v` solves `∂ₜ w + (U · ∇₂) w = ν Δ₂ w` on `[0, S]`. -/
theorem vertVel_pde {nu S : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (hv : NSOn nu (Icc 0 S) v p) (h0 : IsHeightIndep (v · 0)) :
    ∀ t ∈ Icc 0 S, ∀ y : Space 2,
      derivWithin (vertVel v y ·) (Icc 0 S) t + fderiv ℝ (vertVel v · t) y (horizVel v y t) =
        nu * Δ (vertVel v · t) y := by
  have hhi_v := velocity_height_indep hnu hS hv h0
  have hJ : UniqueDiffOn ℝ (Icc (0 : ℝ) S) := uniqueDiffOn_Icc hS
  intro t ht y
  have H := hv t ht
  have hsv : ContDiff ℝ ∞ (v · t) := contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
    (g := fun z : Space 3 × ℝ => v z.1 z.2) (f := fun w : Space 3 => (w, t)) x (H.vel x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  let e2L : Space 3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have he := congrArg e2L (H.eqn (lift2L y))
  have hv_time : DifferentiableWithinAt ℝ (v (lift2L y) ·) (Icc 0 S) t := by
    have h1 : ContDiffWithinAt ℝ ∞ (v (lift2L y) ·) (Icc 0 S) t :=
      ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S) (g := fun z : Space 3 × ℝ => v z.1 z.2)
        (f := fun s : ℝ => (lift2L y, s)) t (H.vel (lift2L y))
        (contDiff_const.prodMk contDiff_id).contDiffWithinAt fun s hs => ⟨mem_univ _, hs⟩
    exact h1.differentiableWithinAt (by simp)
  have hdt : derivWithin (vertVel v y ·) (Icc 0 S) t = e2L (derivWithin (v (lift2L y) ·) (Icc 0 S) t) := by
    have h := (e2L.hasFDerivAt.comp_hasDerivWithinAt t hv_time.hasDerivWithinAt).derivWithin (hJ t ht)
    simpa [vertVel, e2L, Function.comp_def] using h
  have hadv : fderiv ℝ (vertVel v · t) y (horizVel v y t) =
      e2L (fderiv ℝ (v · t) (lift2L y) (v (lift2L y) t)) := by
    have h1 := (e2L.hasFDerivAt.comp y ((hsv.comp lift2L.contDiff).differentiable (by simp) y).hasFDerivAt).fderiv
    have h2 := congrArg (fun L => L (horizVel v y t)) h1
    change fderiv ℝ (vertVel v · t) y (horizVel v y t) =
      e2L (fderiv ℝ (fun w => v (lift2L w) t) y (proj2L (v (lift2L y) t))) at h2
    rw [h2, ← fderiv_heightIndep_eq hsv (hhi_v t ht) y (v (lift2L y) t)]
  have hlap : Δ (vertVel v · t) y = e2L (Δ (v · t) (lift2L y)) := by
    have hvf : ContDiff ℝ ∞ (fun w => v (lift2L w) t) := hsv.comp lift2L.contDiff
    rw [laplacian_comp_lift2L hsv (hhi_v t ht) y, clm_laplacian e2L hvf y]
    rfl
  have hgrad2 : e2L (gradient (p · t) (lift2L y)) = 0 := by
    change gradient (p · t) (lift2L y) 2 = 0
    rw [gradient_apply]
    exact D2_pressure_eq_zero hnu hS hv h0 ht (lift2L y)
  rw [hdt, hadv, hlap]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hgrad2, sub_zero] at he
  exact he

/-! ### `D2c`: `S`-independent bounds on `‖∇₂ U‖` and `|ω_2D(U)|` via 2D global existence + uniqueness -/

/-- The horizontal projection of a height-independent 3D initial velocity is a valid 2D initial velocity. -/
theorem horizVel_initial {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀)
    (hhi : IsHeightIndep u₀) :
    InitialVelocityConditionPeriodic (fun y : Space 2 => proj2L (u₀ (lift2L y))) := by
  refine ⟨⟨fun y => ?_, proj2L.contDiff.comp (hu₀.smooth.comp lift2L.contDiff)⟩, fun y i => ?_⟩
  · rw [divergence_comp_lift2L hu₀.smooth hhi y]
    exact hu₀.div_free (lift2L y)
  · simp only [map_add, lift2L_single]
    exact congrArg proj2L (hu₀.isOnePeriodic (lift2L y) i.castSucc)

/-- Convert a global periodic solution on `[0, ∞)` to `NSOn nu (Ici 0)`. -/
private lemma nsOn_of_global {n : ℕ} {nu : ℝ} {u₀ : Space n → Space n}
    {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) :
    NSOn nu (Ici 0) v p := fun t ht =>
  ⟨fun x => by simpa using h.navier_stokes x t ht,
   fun x => h.div_free x t ht,
   fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
   fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
   h.isOnePeriodic_velocity t ht,
   h.isOnePeriodic_pressure t ht⟩

/-- Any continuous spatially 1-periodic real function on `Space 2 × [0, T]` is bounded above. -/
private lemma exists_max_cont_periodic_2d {T : ℝ} (hT : 0 < T) {g : Space 2 × ℝ → ℝ}
    (hg : ContinuousOn g (univ ×ˢ Icc 0 T))
    (hper : ∀ t ∈ Icc 0 T, IsOnePeriodic (fun y => g (y, t))) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ y : Space 2, g (y, t) ≤ M := by
  have hcomp : IsCompact (cube 2 ×ˢ Icc (0 : ℝ) T) := (isCompact_cube (n := 2)).prod isCompact_Icc
  have hne : (cube 2 ×ˢ Icc (0 : ℝ) T).Nonempty :=
    ⟨((0 : Space 2), (0 : ℝ)), fun i => by simp, ⟨le_rfl, hT.le⟩⟩
  have hsub : cube 2 ×ˢ Icc (0 : ℝ) T ⊆ univ ×ˢ Icc (0 : ℝ) T := prod_mono (subset_univ _) subset_rfl
  obtain ⟨z₁, -, hmax₁⟩ := hcomp.exists_isMaxOn hne (hg.mono hsub)
  refine ⟨g z₁, fun t ht y => ?_⟩
  obtain ⟨m, hm⟩ := exists_add_int_mem_box y
  have h1 : g (y + ∑ i, m i • EuclideanSpace.single i (1 : ℝ), t) ≤ g z₁ :=
    isMaxOn_iff.1 hmax₁ _ (Set.mk_mem_prod (box_subset_cube hm) ht)
  rwa [(hper t ht).add_int m y] at h1

/-- Uniform bound on `‖fderiv ℝ (U · t) y‖` over `Space 2 × [0, T]` for any smooth periodic 2D flow. -/
private lemma exists_fderiv_bound_2d {T : ℝ} (hT : 0 < T) {U : Space 2 → ℝ → Space 2}
    (hU_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => U z.1 z.2) (univ ×ˢ Icc 0 T))
    (hU_per : ∀ t ∈ Icc 0 T, IsOnePeriodic (U · t)) :
    ∃ M_U : ℝ, 0 ≤ M_U ∧ ∀ t ∈ Icc 0 T, ∀ y : Space 2, ‖fderiv ℝ (U · t) y‖ ≤ M_U := by
  have hJ : UniqueDiffOn ℝ (Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have hU_dom : UniqueDiffOn ℝ ((univ : Set (Space 2)) ×ˢ Icc (0 : ℝ) T) := uniqueDiffOn_univ.prod hJ
  have hfd_eq : ∀ z : Space 2 × ℝ, z ∈ (univ : Set (Space 2)) ×ˢ Icc 0 T →
      fderiv ℝ (U · z.2) z.1 =
        (fderivWithin ℝ (fun w : Space 2 × ℝ => U w.1 w.2) (univ ×ˢ Icc 0 T) z).comp
          (ContinuousLinearMap.inl ℝ (Space 2) ℝ) := fun z hz => by
    have hline : HasFDerivWithinAt (fun y : Space 2 => ((y, z.2) : Space 2 × ℝ))
        (ContinuousLinearMap.inl ℝ (Space 2) ℝ) univ z.1 := (hasFDerivAt_prodMk_left z.1 z.2).hasFDerivWithinAt
    exact (hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.comp (t := univ ×ˢ Icc 0 T)
      (g := fun w : Space 2 × ℝ => U w.1 w.2) (f := fun y : Space 2 => (y, z.2)) z.1
      ((hU_smooth z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt hline
      fun y _ => ⟨mem_univ _, hz.2⟩)).fderiv
  have hfd_cont : ContinuousOn (fun z : Space 2 × ℝ => fderiv ℝ (U · z.2) z.1) (univ ×ˢ Icc 0 T) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ =>
        (fderivWithin ℝ (fun w : Space 2 × ℝ => U w.1 w.2) (univ ×ˢ Icc 0 T) z).comp
          (ContinuousLinearMap.inl ℝ (Space 2) ℝ)) (univ ×ˢ Icc 0 T) :=
      ((ContinuousLinearMap.compL ℝ (Space 2) (Space 2 × ℝ) (Space 2)).flip
        (ContinuousLinearMap.inl ℝ (Space 2) ℝ)).contDiff.comp_contDiffOn (hU_smooth.fderivWithin hU_dom (by simp))
    exact h1.continuousOn.congr hfd_eq
  obtain ⟨M, hM⟩ := exists_max_cont_periodic_2d hT hfd_cont.norm fun t ht y i =>
    congrArg norm ((hU_per t ht).fderiv y i)
  exact ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩ 0), hM⟩

/-- **D2c (`S`-independent horizontal bounds, `0 ≤ nu`).** Given `nu ≥ 0`, `T > 0`, and a smooth periodic
height-independent initial velocity `u₀`, there exist `M_U ≥ 0` and `W_2D ≥ 0` (independent of `S ≤ T`)
such that for every solution `(v, p)` on `[0, S]` (`0 < S ≤ T`) starting at `u₀`,
`‖fderiv ℝ (horizVel v · t) y‖ ≤ M_U` and `|D2 0 (horizVel v · t · 1) y - D2 1 (horizVel v · t · 0) y| ≤ W_2D`
for all `t ∈ [0, S]` and `y : Space 2`. -/
theorem horizVel_uniform_bounds {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) (hhi : IsHeightIndep u₀) :
    ∃ M_U W_2D : ℝ, 0 ≤ M_U ∧ 0 ≤ W_2D ∧
      ∀ (S : ℝ), 0 < S → S ≤ T →
        ∀ (v : Space 3 → ℝ → Space 3) (p : Space 3 → ℝ → ℝ),
          NSOn nu (Icc 0 S) v p → (∀ x, v x 0 = u₀ x) →
          (∀ t ∈ Icc 0 S, ∀ y : Space 2, ‖fderiv ℝ (horizVel v · t) y‖ ≤ M_U) ∧
          (∀ t ∈ Icc 0 S, ∀ y : Space 2,
            |D2 0 (fun z => horizVel v z t 1) y - D2 1 (fun z => horizVel v z t 0) y| ≤ W_2D) := by
  let u₀2 : Space 2 → Space 2 := fun y => proj2L (u₀ (lift2L y))
  have hu₀2 : InitialVelocityConditionPeriodic u₀2 := horizVel_initial hu₀ hhi
  obtain ⟨U_glob, P_glob, hglob⟩ : ∃ U P, NavierStokesExistenceAndSmoothnessPeriodic nu u₀2 0 U P := by
    rcases hnu.eq_or_lt with rfl | hnu_pos
    · exact Euler2D.plane_euler_global hu₀2
    · exact NS2D.ns2d_global_regularity hnu_pos hu₀2
  have hglob_on : NSOn nu (Ici 0) U_glob P_glob := nsOn_of_global hglob
  obtain ⟨M_U, hM_nn, hM_glob⟩ := exists_fderiv_bound_2d hT
    (hglob.velocity_smooth.mono (prod_mono subset_rfl Icc_subset_Ici_self))
    (fun t ht => hglob.isOnePeriodic_velocity t ht.1)
  -- `|ω_2D(U_glob)| ≤ 2 * M_U`, so we can take `W_2D = 2 * M_U`:
  refine ⟨M_U, 2 * M_U, hM_nn, by positivity, fun S hS hST v p hv hv0 => ?_⟩
  have hU_on : NSOn nu (Icc 0 S) (horizVel v) (horizPres p) :=
    horizVel_nsOn hnu hS hv (fun x h => by dsimp only; rw [hv0, hv0]; exact hhi x h)
  have hG_on : NSOn nu (Icc 0 S) U_glob P_glob :=
    hglob_on.mono (uniqueDiffOn_Icc hS) Icc_subset_Ici_self
  have hinit_eq : ∀ y : Space 2, horizVel v y 0 = U_glob y 0 := fun y => by
    simp only [horizVel, hv0, hglob.initial_condition, u₀2]
  have heq : ∀ t ∈ Icc 0 S, ∀ y : Space 2, horizVel v y t = U_glob y t :=
    hU_on.unique hnu hS hG_on hinit_eq
  have hfd_v : ∀ t ∈ Icc 0 S, ∀ y : Space 2, ‖fderiv ℝ (horizVel v · t) y‖ ≤ M_U := fun t ht y => by
    have hfn : (horizVel v · t) = (U_glob · t) := funext (heq t ht)
    rw [hfn]
    exact hM_glob t ⟨ht.1, ht.2.trans hST⟩ y
  refine ⟨hfd_v, fun t ht y => ?_⟩
  have hslice : ContDiff ℝ ∞ (horizVel v · t) := contDiffOn_univ.1 fun z _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
    (g := fun w : Space 2 × ℝ => horizVel v w.1 w.2) (f := fun w : Space 2 => (w, t)) z ((hU_on t ht).vel z)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  have hcomp_le : ∀ i j : Fin 2, |D2 i (fun z => horizVel v z t j) y| ≤ M_U := fun i j => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y
      (hslice.differentiable (by simp) y).hasFDerivAt).fderiv
    have h2 : D2 i (fun z => horizVel v z t j) y = fderiv ℝ (horizVel v · t) y (EuclideanSpace.single i 1) j := by
      simpa [D2, Function.comp_def] using congrArg (fun L => L (EuclideanSpace.single i 1)) h1
    rw [h2]
    calc |fderiv ℝ (horizVel v · t) y (EuclideanSpace.single i 1) j|
        ≤ ‖fderiv ℝ (horizVel v · t) y (EuclideanSpace.single i 1)‖ := by
            rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j
      _ ≤ ‖fderiv ℝ (horizVel v · t) y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (horizVel v · t) y‖ := by
            have he1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
              rw [EuclideanSpace.norm_eq]
              fin_cases i <;> simp
            rw [he1, mul_one]
      _ ≤ M_U := hfd_v t ht y
  calc |D2 0 (fun z => horizVel v z t 1) y - D2 1 (fun z => horizVel v z t 0) y|
      ≤ |D2 0 (fun z => horizVel v z t 1) y| + |D2 1 (fun z => horizVel v z t 0) y| := abs_sub _ _
    _ ≤ M_U + M_U := add_le_add (hcomp_le 0 1) (hcomp_le 1 0)
    _ = 2 * M_U := by ring

end LeanBoard.HeightIndep
