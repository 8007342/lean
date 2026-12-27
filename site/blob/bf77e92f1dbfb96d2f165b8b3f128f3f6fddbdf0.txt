import LeanBoard.NS3D.TimeSet

/-!
# `D3`: periodic parabolic/hyperbolic maximum principle on `𝕋² × [0, S]` (`ν ≥ 0`)

Proves two clean, self-contained results that work identically for `nu > 0` (parabolic) and `nu = 0` (pure transport):
1. `parabolic_max_principle_torus2`: if a smooth 1-periodic nonnegative function `F : Space 2 → ℝ → ℝ` on `[0, S]`
   satisfies `∂ₜ F + (U · ∇₂) F - ν Δ₂ F ≤ λ F` on `(0, S)` with `0 ≤ nu`, then `F x t ≤ exp (λ t) · B` on `[0, S]`
   whenever `F y 0 ≤ B`.
2. `vertical_grad_bound`: for any smooth 1-periodic scalar `w : Space 2 → ℝ → ℝ` solving the linear advection-diffusion
   equation `∂ₜ w + (U · ∇₂) w = ν Δ₂ w` (`0 ≤ nu`) with `‖∇₂ U‖ ≤ M`, its squared gradient satisfies
   `(∂₀ w)² + (∂₁ w)² ≤ exp (2 M t) · B` on `[0, S]` whenever `(∂₀ w₀)² + (∂₁ w₀)² ≤ B`.

Plan: `plan/ns-after-bkm.md` (Section 6, Candidate (d)).
-/

open MeasureTheory Set Filter Topology InnerProductSpace ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.HeightIndep

/-- Spatial partial derivative in direction `i : Fin 2` on `Space 2`. -/
noncomputable def D2 (i : Fin 2) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space 2 → F)
    (x : Space 2) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Second-derivative test at a global maximum of a smooth real function on `ℝ`: `f''(0) ≤ 0`. -/
private lemma second_deriv_nonpos_of_isMax {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hmax : ∀ s : ℝ, f s ≤ f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! hpos
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
  have hd0 : deriv f 0 = 0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax)
  have h_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < deriv f s := by
    have hlim := hasDerivAt_iff_tendsto_slope.1 (hf1.differentiable (by simp) 0).hasDerivAt
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun s hs => ne_of_gt hs
    have hgt : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < slope (deriv f) 0 s :=
      (hlim.mono_left (nhdsWithin_mono 0 hsub)).eventually (lt_mem_nhds hpos)
    filter_upwards [hgt, self_mem_nhdsWithin] with s hs hsp
    rw [slope_def_field, hd0, sub_zero, sub_zero, div_pos_iff_of_pos_right hsp] at hs
    exact hs
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.mem_nhdsWithin_iff.1 h_ev
  have hlt : f 0 < f (δ / 2) := by
    have hmono : StrictMonoOn f (Icc 0 (δ / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) hf.continuous.continuousOn fun s hs => by
        rw [interior_Icc] at hs
        refine hδ_pos ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
        linarith [hs.2]
    exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  linarith [hmax (δ / 2)]

/-- At a global spatial maximum `x₀` of a smooth `f : Space 2 → ℝ`, `Δ f x₀ ≤ 0`. -/
private lemma laplacian_nonpos_of_isMax {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) {x₀ : Space 2}
    (hmax : ∀ x : Space 2, f x ≤ f x₀) : Δ f x₀ ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  refine Finset.sum_nonpos fun i _ => ?_
  let e : Space 2 := EuclideanSpace.single i 1
  let γ : ℝ → Space 2 := fun s => x₀ + s • e
  let g : ℝ → ℝ := f ∘ γ
  have hγ_smooth : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg : ContDiff ℝ ∞ g := hf.comp hγ_smooth
  have hgmax : ∀ s : ℝ, g s ≤ g 0 := fun s => by
    change f (x₀ + s • e) ≤ f (x₀ + (0 : ℝ) • e)
    rw [zero_smul, add_zero]
    exact hmax (x₀ + s • e)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ e s := fun s => by
    have h := ((hasDerivAt_id s).smul_const e).const_add x₀
    rwa [one_smul] at h
  have h1 : deriv g = (fun y => fderiv ℝ f y e) ∘ γ := funext fun s =>
    ((hf.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).deriv
  have h2 : deriv (deriv g) 0 = iteratedFDeriv ℝ 2 f x₀ ![e, e] := by
    have hfd : HasFDerivAt (fun y => fderiv ℝ f y e) ((fderiv ℝ (fderiv ℝ f) x₀).flip e) (γ 0) := by
      have h0 : γ 0 = x₀ := by simp [γ]
      rw [h0]
      have hdif := ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) x₀).hasFDerivAt
      simpa using hdif.clm_apply (hasFDerivAt_const e x₀)
    have hcomp := hfd.comp_hasDerivAt 0 (hγ_deriv 0)
    rw [h1, hcomp.deriv, iteratedFDeriv_two_apply]
    rfl
  have hle := second_deriv_nonpos_of_isMax hg hgmax
  rw [h2] at hle
  simpa [e, EuclideanSpace.basisFun_apply] using hle

/-- If `g : ℝ → ℝ` achieves its maximum on `[0, R]` at `t₀ ∈ (0, R]` and is differentiable at `t₀`, then
`deriv g t₀ ≥ 0`. -/
private lemma deriv_nonneg_of_isMaxOn_Icc {R t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 R) {g : ℝ → ℝ}
    (hd : DifferentiableAt ℝ g t₀) (hmax : ∀ s ∈ Icc 0 R, g s ≤ g t₀) : 0 ≤ deriv g t₀ := by
  have hlim := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
  have hsub : Ico 0 t₀ ⊆ ({t₀} : Set ℝ)ᶜ := fun s hs => ne_of_lt hs.2
  have hnhds : Ico 0 t₀ ∈ nhdsWithin t₀ (Iio t₀) := Ico_mem_nhdsLT ht₀.1
  have hlim' : Tendsto (slope g t₀) (nhdsWithin t₀ (Iio t₀)) (𝓝 (deriv g t₀)) := by
    refine hlim.mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [hnhds] with s hs using hsub hs
  have hnonneg : ∀ᶠ s in nhdsWithin t₀ (Iio t₀), 0 ≤ slope g t₀ s := by
    filter_upwards [hnhds] with s hs
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.2 (hmax s ⟨hs.1, hs.2.le.trans ht₀.2⟩)) (sub_nonpos.2 hs.2.le)
  exact ge_of_tendsto hlim' hnonneg

private lemma laplacian_const_mul {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : Space 2) :
    Δ (fun y => c * f y) x = c * Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => c * f y) (EuclideanSpace.basisFun (Fin 2) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsm : (fun y => c * f y) = c • f := rfl
  rw [hsm, iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by simp))]
  rfl

private lemma parabolic_max_interior {nu S R lam ε : ℝ} (hnu : 0 ≤ nu) (hRS : R < S) (hε : 0 < ε)
    {F : Space 2 → ℝ → ℝ} {U : Space 2 → ℝ → Space 2}
    (hF_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => F z.1 z.2) (univ ×ˢ Icc 0 S))
    (hF_nonneg : ∀ t ∈ Icc 0 S, ∀ x, 0 ≤ F x t)
    (hPDE : ∀ t ∈ Ioo 0 S, ∀ x,
      deriv (F x ·) t + fderiv ℝ (F · t) x (U x t) - nu * Δ (F · t) x ≤ lam * F x t)
    {x₀ : Space 2} {t₀ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_R : t₀ ≤ R)
    (hmax_all : ∀ y : Space 2, ∀ s ∈ Icc 0 R,
      Real.exp (-((lam + ε) * s)) * F y s ≤ Real.exp (-((lam + ε) * t₀)) * F x₀ t₀) :
    F x₀ t₀ = 0 := by
  let μ : ℝ := lam + ε
  let φ : Space 2 → ℝ → ℝ := fun y s => Real.exp (-(μ * s)) * F y s
  have ht₀_open : t₀ ∈ Ioo 0 S := ⟨ht₀_pos, ht₀_R.trans_lt hRS⟩
  have ht₀_cc : t₀ ∈ Icc 0 S := Ioo_subset_Icc_self ht₀_open
  have hF_slice : ContDiff ℝ ∞ (F · t₀) :=
    contDiffOn_univ.1 (hF_smooth.comp (f := fun y : Space 2 => (y, t₀))
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨mem_univ _, ht₀_cc⟩)
  have hφ_slice : ContDiff ℝ ∞ (φ · t₀) := by
    simpa [φ, smul_eq_mul] using hF_slice.const_smul (Real.exp (-(μ * t₀)))
  have hmax_x : ∀ y : Space 2, φ y t₀ ≤ φ x₀ t₀ := fun y => hmax_all y t₀ ⟨ht₀_pos.le, ht₀_R⟩
  have hgrad0 : fderiv ℝ (φ · t₀) x₀ = 0 := IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hmax_x)
  have hlap0 : Δ (φ · t₀) x₀ ≤ 0 := laplacian_nonpos_of_isMax hφ_slice hmax_x
  have hF_time_at : ContDiffAt ℝ ∞ (F x₀ ·) t₀ := by
    have h1 : ContDiffOn ℝ ∞ (F x₀ ·) (Icc 0 S) :=
      hF_smooth.comp (f := fun s : ℝ => (x₀, s)) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩
    exact h1.contDiffAt (Icc_mem_nhds ht₀_open.1 ht₀_open.2)
  have hF_diff : DifferentiableAt ℝ (F x₀ ·) t₀ := hF_time_at.differentiableAt (by simp)
  have hexp_time : HasDerivAt (fun s : ℝ => Real.exp (-(μ * s))) (-μ * Real.exp (-(μ * t₀))) t₀ := by
    have h1 : HasDerivAt (fun s : ℝ => -(μ * s)) (-μ) t₀ := by
      have := ((hasDerivAt_id t₀).const_mul μ).neg
      rwa [mul_one] at this
    have h2 := h1.exp
    rwa [mul_comm] at h2
  have hφ_deriv : HasDerivAt (φ x₀ ·)
      (-μ * Real.exp (-(μ * t₀)) * F x₀ t₀ + Real.exp (-(μ * t₀)) * deriv (F x₀ ·) t₀) t₀ :=
    hexp_time.mul hF_diff.hasDerivAt
  have hdt_ge : 0 ≤ deriv (φ x₀ ·) t₀ :=
    deriv_nonneg_of_isMaxOn_Icc ⟨ht₀_pos, ht₀_R⟩ hφ_deriv.differentiableAt (hmax_all x₀)
  rw [hφ_deriv.deriv] at hdt_ge
  have hF_grad : fderiv ℝ (F · t₀) x₀ = 0 := by
    have h1 : fderiv ℝ (φ · t₀) x₀ = Real.exp (-(μ * t₀)) • fderiv ℝ (F · t₀) x₀ :=
      ((hF_slice.differentiable (by simp) x₀).hasFDerivAt.const_mul (Real.exp (-(μ * t₀)))).fderiv
    rw [hgrad0] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (Real.exp_pos _).ne'
  have hF_lap : Δ (F · t₀) x₀ ≤ 0 := by
    have h1 : Δ (φ · t₀) x₀ = Real.exp (-(μ * t₀)) * Δ (F · t₀) x₀ :=
      laplacian_const_mul hF_slice (Real.exp (-(μ * t₀))) x₀
    rw [h1] at hlap0
    exact nonpos_of_mul_nonpos_right hlap0 (Real.exp_pos _)
  have hpde := hPDE t₀ ht₀_open x₀
  simp [hF_grad] at hpde
  have hnu_lap : 0 ≤ -(nu * Δ (F · t₀) x₀) := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hnu hF_lap)
  have hdt_F : deriv (F x₀ ·) t₀ ≤ lam * F x₀ t₀ := by linarith
  have hexp_pos : 0 < Real.exp (-(μ * t₀)) := Real.exp_pos _
  have hle0 : 0 ≤ Real.exp (-(μ * t₀)) * (-ε * F x₀ t₀) := by
    have hstep : -μ * Real.exp (-(μ * t₀)) * F x₀ t₀ + Real.exp (-(μ * t₀)) * deriv (F x₀ ·) t₀
        ≤ Real.exp (-(μ * t₀)) * (-ε * F x₀ t₀) := by
      have := mul_le_mul_of_nonneg_left hdt_F hexp_pos.le
      simp only [μ] at this ⊢
      linarith
    linarith
  have hF_le0 : F x₀ t₀ ≤ 0 := by
    have h1 : 0 ≤ -ε * F x₀ t₀ := nonneg_of_mul_nonneg_right hle0 hexp_pos
    nlinarith
  exact le_antisymm hF_le0 (hF_nonneg t₀ ht₀_cc x₀)

private lemma exists_max_periodic_on_Icc {S R : ℝ} (hR : 0 < R) (hRS : R < S)
    {F : Space 2 → ℝ → ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hF_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => F z.1 z.2) (univ ×ˢ Icc 0 S))
    (hF_per : ∀ t ∈ Icc 0 S, IsOnePeriodic (F · t)) :
    ∃ x₀ : Space 2, ∃ t₀ ∈ Icc 0 R, ∀ y : Space 2, ∀ s ∈ Icc 0 R,
      w s * F y s ≤ w t₀ * F x₀ t₀ := by
  have hsub : cube 2 ×ˢ Icc (0 : ℝ) R ⊆ univ ×ˢ Icc (0 : ℝ) S :=
    prod_mono (subset_univ _) (Icc_subset_Icc_right hRS.le)
  have hφ_cont : ContinuousOn (fun z : Space 2 × ℝ => w z.2 * F z.1 z.2) (cube 2 ×ˢ Icc 0 R) :=
    (hw.comp continuous_snd).continuousOn.fun_mul (hF_smooth.continuousOn.mono hsub)
  have hne : (cube 2 ×ˢ Icc (0 : ℝ) R).Nonempty :=
    ⟨((0 : Space 2), (0 : ℝ)), fun i => by simp, ⟨le_rfl, hR.le⟩⟩
  have hcomp : IsCompact (cube 2 ×ˢ Icc (0 : ℝ) R) := (isCompact_cube (n := 2)).prod isCompact_Icc
  obtain ⟨⟨x₀, t₀⟩, hmem₀, hmax_cube⟩ := hcomp.exists_isMaxOn hne hφ_cont
  refine ⟨x₀, t₀, hmem₀.2, fun y s hs => ?_⟩
  obtain ⟨m, hm⟩ := exists_add_int_mem_box y
  have h1 : w s * F (y + ∑ i, m i • EuclideanSpace.single i (1 : ℝ)) s ≤ w t₀ * F x₀ t₀ :=
    isMaxOn_iff.1 hmax_cube _ (Set.mk_mem_prod (box_subset_cube hm) hs)
  rwa [(hF_per s ⟨hs.1, hs.2.trans hRS.le⟩).add_int m y] at h1

private lemma parabolic_max_eps {nu S R lam B ε : ℝ} (hnu : 0 ≤ nu) (hR : 0 < R) (hRS : R < S)
    (hB : 0 ≤ B) (hε : 0 < ε)
    {F : Space 2 → ℝ → ℝ} {U : Space 2 → ℝ → Space 2}
    (hF_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => F z.1 z.2) (univ ×ˢ Icc 0 S))
    (hF_per : ∀ t ∈ Icc 0 S, IsOnePeriodic (F · t))
    (hF_nonneg : ∀ t ∈ Icc 0 S, ∀ x, 0 ≤ F x t)
    (hF0 : ∀ x, F x 0 ≤ B)
    (hPDE : ∀ t ∈ Ioo 0 S, ∀ x,
      deriv (F x ·) t + fderiv ℝ (F · t) x (U x t) - nu * Δ (F · t) x ≤ lam * F x t)
    {t : ℝ} (ht : t ∈ Icc 0 R) (x : Space 2) :
    F x t ≤ Real.exp ((lam + ε) * t) * B := by
  have hw : Continuous fun s : ℝ => Real.exp (-((lam + ε) * s)) :=
    Real.continuous_exp.comp (continuous_neg.comp (Continuous.fun_mul continuous_const continuous_id))
  obtain ⟨x₀, t₀, ht₀, hmax_all⟩ := exists_max_periodic_on_Icc hR hRS hw hF_smooth hF_per
  have hφ_le_B : Real.exp (-((lam + ε) * t₀)) * F x₀ t₀ ≤ B := by
    rcases ht₀.1.eq_or_lt with h0 | ht₀_pos
    · rw [← h0]
      simpa using hF0 x₀
    · have hF_eq0 := parabolic_max_interior hnu hRS hε hF_smooth hF_nonneg hPDE ht₀_pos ht₀.2 hmax_all
      simp only [hF_eq0, mul_zero]
      exact hB
  have h1 := (hmax_all x t ht).trans hφ_le_B
  have h2 : F x t = Real.exp ((lam + ε) * t) * (Real.exp (-((lam + ε) * t)) * F x t) := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((lam + ε) * t)).le

/-- **D3a (Periodic maximum principle on `𝕋² × [0, S]`, `0 ≤ nu`).** If `F ≥ 0` is smooth and 1-periodic in space on
`[0, S]` and satisfies `∂ₜ F + (U · ∇₂) F - ν Δ₂ F ≤ λ F` on `(0, S)`, then `F x t ≤ exp (λ t) · B` on `[0, S]`
whenever `F y 0 ≤ B`. -/
theorem parabolic_max_principle_torus2 {nu S lam B : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) (hB : 0 ≤ B)
    {F : Space 2 → ℝ → ℝ} {U : Space 2 → ℝ → Space 2}
    (hF_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => F z.1 z.2) (univ ×ˢ Icc 0 S))
    (hF_per : ∀ t ∈ Icc 0 S, IsOnePeriodic (F · t))
    (hF_nonneg : ∀ t ∈ Icc 0 S, ∀ x, 0 ≤ F x t)
    (hF0 : ∀ x, F x 0 ≤ B)
    (hPDE : ∀ t ∈ Ioo 0 S, ∀ x,
      deriv (F x ·) t + fderiv ℝ (F · t) x (U x t) - nu * Δ (F · t) x ≤ lam * F x t) :
    ∀ t ∈ Icc 0 S, ∀ x, F x t ≤ Real.exp (lam * t) * B := by
  have h_open : ∀ R : ℝ, 0 < R → R < S → ∀ t ∈ Icc 0 R, ∀ x, F x t ≤ Real.exp (lam * t) * B := by
    intro R hR hRS t ht x
    have htend : Tendsto (fun ε : ℝ => Real.exp ((lam + ε) * t) * B) (nhdsWithin 0 (Ioi 0))
        (𝓝 (Real.exp (lam * t) * B)) := by
      have hcont : Continuous fun ε : ℝ => Real.exp ((lam + ε) * t) * B :=
        Continuous.fun_mul (Real.continuous_exp.comp (Continuous.fun_mul (Continuous.fun_add continuous_const continuous_id) continuous_const)) continuous_const
      have h0 : Real.exp ((lam + 0) * t) * B = Real.exp (lam * t) * B := by simp
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε =>
      parabolic_max_eps hnu hR hRS hB hε hF_smooth hF_per hF_nonneg hF0 hPDE ht x)
  -- Extend from `[0, S)` to `[0, S]` by continuity in `t`:
  intro t ht x
  rcases ht.2.eq_or_lt with rfl | htS
  · have hcF : ContinuousWithinAt (F x ·) (Icc 0 t) t :=
      (hF_smooth.continuousOn.comp (f := fun s : ℝ => (x, s)) (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨mem_univ _, hs⟩) t ⟨hS.le, le_rfl⟩
    have hcE : ContinuousWithinAt (fun s : ℝ => Real.exp (lam * s) * B) (Icc 0 t) t :=
      (Continuous.fun_mul (Real.continuous_exp.comp (Continuous.fun_mul continuous_const continuous_id)) continuous_const).continuousAt.continuousWithinAt
    have hnhds : Ioo 0 t ∈ nhdsWithin t (Iio t) := Ioo_mem_nhdsLT hS
    have hsub : nhdsWithin t (Iio t) ≤ nhdsWithin t (Icc 0 t) :=
      nhdsWithin_le_iff.2 (by filter_upwards [hnhds] with s hs using Ioo_subset_Icc_self hs)
    exact le_of_tendsto_of_tendsto (hcF.tendsto.mono_left hsub) (hcE.tendsto.mono_left hsub)
      (by filter_upwards [hnhds] with s hs using h_open s hs.1 hs.2 s ⟨hs.1.le, le_rfl⟩ x)
  · rcases ht.1.eq_or_lt with h0 | ht0
    · rw [← h0]; simpa using hF0 x
    · exact h_open t ht0 htS t ⟨ht0.le, le_rfl⟩ x

private lemma D2_laplacian_eq (j : Fin 2) {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space 2) :
    D2 j (Δ f) x = Δ (D2 j f) x := by
  let e : Space 2 := EuclideanSpace.single j 1
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis (D2 j f) (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  have hsum_d : D2 j (fun y => ∑ i : Fin 2, iteratedFDeriv ℝ 2 f y
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i]) x =
      ∑ i : Fin 2, D2 j (fun y => iteratedFDeriv ℝ 2 f y
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i]) x := by
    have hd := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun i _ =>
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space 2) ℝ
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i]).contDiff.comp
        (hf.iteratedFDeriv_right (m := ∞) (by simp))).differentiable (by simp) x).hasFDerivAt
    simpa [D2, e, Function.comp_def] using congrArg (fun L => L e) hd.fderiv
  rw [hsum_d]
  refine Finset.sum_congr rfl fun i _ => ?_
  let ei : Space 2 := EuclideanSpace.basisFun (Fin 2) ℝ i
  have hslice_g : ContDiff ℝ ∞ (D2 j f) :=
    (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  have hterm1 : (fun y => iteratedFDeriv ℝ 2 f y ![ei, ei]) =
      fun y => fderiv ℝ (fun z => fderiv ℝ f z ei) y ei := by
    funext y
    rw [iteratedFDeriv_two_apply]
    have hclm := (((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) y).hasFDerivAt).clm_apply
      (hasFDerivAt_const ei y)
    simpa using (congrArg (fun L => L ei) hclm.fderiv).symm
  have hterm2 : iteratedFDeriv ℝ 2 (D2 j f) x ![ei, ei] =
      fderiv ℝ (fun z => fderiv ℝ (D2 j f) z ei) x ei := by
    rw [iteratedFDeriv_two_apply]
    have hclm := (((hslice_g.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt).clm_apply
      (hasFDerivAt_const ei x)
    simpa using (congrArg (fun L => L ei) hclm.fderiv).symm
  have hcomm_pair : ∀ (g : Space 2 → ℝ), ContDiff ℝ ∞ g → ∀ y,
      fderiv ℝ (fun z => fderiv ℝ g z ei) y e = fderiv ℝ (fun z => fderiv ℝ g z e) y ei := fun g hg y => by
    have h1 := (((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp) y).hasFDerivAt).clm_apply
      (hasFDerivAt_const ei y)
    have h2 := (((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp) y).hasFDerivAt).clm_apply
      (hasFDerivAt_const e y)
    have hs := (hg.contDiffAt (x := y)).isSymmSndFDerivAt (by simp) e ei
    have c1 : fderiv ℝ (fun z => fderiv ℝ g z ei) y e = fderiv ℝ (fderiv ℝ g) y e ei := by
      simpa using congrArg (fun L => L e) h1.fderiv
    have c2 : fderiv ℝ (fun z => fderiv ℝ g z e) y ei = fderiv ℝ (fderiv ℝ g) y ei e := by
      simpa using congrArg (fun L => L ei) h2.fderiv
    rw [c1, c2, hs]
  rw [hterm1, hterm2, D2]
  have h1 := hcomm_pair (fun z => fderiv ℝ f z ei)
    ((ContinuousLinearMap.apply ℝ ℝ ei).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))) x
  rw [h1]
  have hinner : (fun z => fderiv ℝ (fun y => fderiv ℝ f y ei) z e) =
      fun z => fderiv ℝ (D2 j f) z ei := funext fun z => hcomm_pair f hf z
  rw [hinner]

private lemma laplacian_sq_eq {g : Space 2 → ℝ} (hg : ContDiff ℝ ∞ g) (x : Space 2) :
    Δ (fun y => g y ^ 2) x = 2 * g x * Δ g x + 2 * (D2 0 g x ^ 2 + D2 1 g x ^ 2) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => g y ^ 2) (EuclideanSpace.basisFun (Fin 2) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  have hterm : ∀ i : Fin 2,
      iteratedFDeriv ℝ 2 (fun y => g y ^ 2) x ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] =
        2 * g x * iteratedFDeriv ℝ 2 g x ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] +
          2 * D2 i g x ^ 2 := by
    intro i
    let ei : Space 2 := EuclideanSpace.single i 1
    have h1 : (fun y => fderiv ℝ (fun z => g z ^ 2) y ei) =
        fun y => (2 * g y) * fderiv ℝ g y ei := funext fun y => by
      have h := ((hg.differentiable (by simp) y).hasFDerivAt.pow 2).fderiv
      have h' := congrArg (fun L => L ei) h
      change fderiv ℝ (fun z => g z ^ 2) y ei = _ at h'
      simp at h'
      linarith
    have h2a : iteratedFDeriv ℝ 2 (fun y => g y ^ 2) x ![ei, ei] =
        fderiv ℝ (fun y => fderiv ℝ (fun z => g z ^ 2) y ei) x ei := by
      rw [iteratedFDeriv_two_apply]
      have hclm := (((hg.pow 2).fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const ei x)
      simpa using (congrArg (fun L => L ei) hclm.fderiv).symm
    have h2b : iteratedFDeriv ℝ 2 g x ![ei, ei] = fderiv ℝ (fun y => fderiv ℝ g y ei) x ei := by
      rw [iteratedFDeriv_two_apply]
      have hclm := ((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const ei x)
      simpa using (congrArg (fun L => L ei) hclm.fderiv).symm
    have hdg_smooth : ContDiff ℝ ∞ (fun y => fderiv ℝ g y ei) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).contDiff.comp (hg.fderiv_right (m := ∞) (by simp))
    have hprod := (((hg.differentiable (by simp) x).hasFDerivAt.const_mul 2).fun_mul
      (hdg_smooth.differentiable (by simp) x).hasFDerivAt).fderiv
    have hval := congrArg (fun L => L ei) hprod
    change fderiv ℝ (fun y => (2 * g y) * fderiv ℝ g y ei) x ei = _ at hval
    simp at hval
    simp only [EuclideanSpace.basisFun_apply]
    rw [h2a, h2b, h1, hval]
    simp only [D2, ei]
    ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hterm 0, hterm 1]
  ring

/-- **D3b (Gradient bound for linear 2D advection-diffusion, `0 ≤ nu`).** If `w` solves
`∂ₜ w + (U · ∇₂) w = ν Δ₂ w` on `𝕋² × [0, S]` with `‖∇₂ U‖ ≤ M` and `(∂₀ w₀)² + (∂₁ w₀)² ≤ B`, then
`(∂₀ w)² + (∂₁ w)² ≤ exp (2 M t) · B` on `[0, S]`. -/
theorem vertical_grad_bound {nu S M B : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) (hB : 0 ≤ B)
    {U : Space 2 → ℝ → Space 2} {w : Space 2 → ℝ → ℝ}
    (hU_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => U z.1 z.2) (univ ×ˢ Icc 0 S))
    (hw_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => w z.1 z.2) (univ ×ˢ Icc 0 S))
    (hw_per : ∀ t ∈ Icc 0 S, IsOnePeriodic (w · t))
    (hM : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (U · t) x‖ ≤ M)
    (hB0 : ∀ x, D2 0 (w · 0) x ^ 2 + D2 1 (w · 0) x ^ 2 ≤ B)
    (hPDE : ∀ t ∈ Icc 0 S, ∀ x,
      derivWithin (w x ·) (Icc 0 S) t + fderiv ℝ (w · t) x (U x t) = nu * Δ (w · t) x) :
    ∀ t ∈ Icc 0 S, ∀ x, D2 0 (w · t) x ^ 2 + D2 1 (w · t) x ^ 2 ≤ Real.exp (2 * M * t) * B := by
  have hJ : UniqueDiffOn ℝ (Icc (0 : ℝ) S) := uniqueDiffOn_Icc hS
  have hU_dom : UniqueDiffOn ℝ ((univ : Set (Space 2)) ×ˢ Icc (0 : ℝ) S) := uniqueDiffOn_univ.prod hJ
  -- Spatial partial derivatives of `w` are smooth on `univ ×ˢ Icc 0 S`:
  have hDj_smooth : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => D2 j (w · z.2) z.1) (univ ×ˢ Icc 0 S) := by
    intro j
    have h1 : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ =>
        fderivWithin ℝ (fun y : Space 2 × ℝ => w y.1 y.2) (univ ×ˢ Icc 0 S) z (EuclideanSpace.single j 1, 0))
        (univ ×ˢ Icc 0 S) := (hw_smooth.fderivWithin hU_dom (by simp)).clm_apply contDiffOn_const
    refine h1.congr fun z hz => ?_
    have hline : HasFDerivWithinAt (fun y : Space 2 => ((y, z.2) : Space 2 × ℝ))
        (ContinuousLinearMap.inl ℝ (Space 2) ℝ) univ z.1 := (hasFDerivAt_prodMk_left z.1 z.2).hasFDerivWithinAt
    have hcomp := hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.comp (t := univ ×ˢ Icc 0 S)
      (g := fun y : Space 2 × ℝ => w y.1 y.2) (f := fun y : Space 2 => (y, z.2)) z.1
      ((hw_smooth z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt hline fun y _ => ⟨mem_univ _, hz.2⟩)
    simpa [D2, Function.comp_def] using congrArg (fun L => L (EuclideanSpace.single j 1)) hcomp.fderiv
  let F : Space 2 → ℝ → ℝ := fun x t => D2 0 (w · t) x ^ 2 + D2 1 (w · t) x ^ 2
  have hF_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => F z.1 z.2) (univ ×ˢ Icc 0 S) :=
    ((hDj_smooth 0).pow 2).add ((hDj_smooth 1).pow 2)
  have hF_per : ∀ t ∈ Icc 0 S, IsOnePeriodic (F · t) := fun t ht x i => by
    simp only [F, D2, (hw_per t ht).fderiv x i]
  refine parabolic_max_principle_torus2 (U := U) hnu hS hB hF_smooth hF_per (fun _ _ _ => by positivity) hB0 ?_
  -- Now we are at an INTERIOR time `t ∈ Ioo 0 S`, so `w` is `ContDiffAt ℝ ∞` at `(y, t)` for every `y`:
  intro t ht x
  have ht_cc : t ∈ Icc 0 S := Ioo_subset_Icc_self ht
  have hw_at : ∀ y : Space 2, ContDiffAt ℝ ∞ (fun z : Space 2 × ℝ => w z.1 z.2) (y, t) := fun y =>
    hw_smooth.contDiffAt (Filter.mem_of_superset
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds (x := (y, t)) ⟨mem_univ y, ht⟩)
      (prod_mono subset_rfl Ioo_subset_Icc_self))
  have hslice_w : ContDiff ℝ ∞ (w · t) :=
    contDiffOn_univ.1 (hw_smooth.comp (f := fun y : Space 2 => (y, t))
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨mem_univ _, ht_cc⟩)
  have hslice_U : ContDiff ℝ ∞ (U · t) :=
    contDiffOn_univ.1 (hU_smooth.comp (f := fun y : Space 2 => (y, t))
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨mem_univ _, ht_cc⟩)
  have hslice_g : ∀ j : Fin 2, ContDiff ℝ ∞ (D2 j (w · t)) := fun j =>
    contDiffOn_univ.1 ((hDj_smooth j).comp (f := fun y : Space 2 => (y, t))
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨mem_univ _, ht_cc⟩)
  have hdt_eq : ∀ y : Space 2, derivWithin (w y ·) (Icc 0 S) t = deriv (w y ·) t := fun y =>
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  -- Commute `D2 j` with `deriv ... t` at the interior point `(x, t)` via `ContDiffAt.isSymmSndFDerivAt`:
  have hcomm_t : ∀ j : Fin 2, deriv (fun s => D2 j (w · s) x) t = D2 j (fun y => deriv (w y ·) t) x := by
    intro j
    let e : Space 2 := EuclideanSpace.single j 1
    have hsym := (hw_at x).isSymmSndFDerivAt (by simp) (e, (0 : ℝ)) ((0 : Space 2), (1 : ℝ))
    have hdt_f : ∀ y : Space 2, deriv (w y ·) t = fderiv ℝ (fun z : Space 2 × ℝ => w z.1 z.2) (y, t) (0, 1) := fun y => by
      have h1 : HasDerivAt (fun s : ℝ => ((y, s) : Space 2 × ℝ)) (0, 1) t :=
        (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
      exact ((hw_at y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h1 |>.deriv
    have hdx_ev : (fun s => D2 j (w · s) x) =ᶠ[𝓝 t]
        fun s => fderiv ℝ (fun z : Space 2 × ℝ => w z.1 z.2) (x, s) (e, 0) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hws : ContDiffAt ℝ ∞ (fun z : Space 2 × ℝ => w z.1 z.2) (x, s) :=
        hw_smooth.contDiffAt (Filter.mem_of_superset
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds (x := (x, s)) ⟨mem_univ x, hs⟩)
          (prod_mono subset_rfl Ioo_subset_Icc_self))
      have h1 : HasFDerivAt (fun y : Space 2 => ((y, s) : Space 2 × ℝ)) (ContinuousLinearMap.inl ℝ (Space 2) ℝ) x :=
        hasFDerivAt_prodMk_left x s
      have h2 := ((hws.differentiableAt (by simp)).hasFDerivAt.comp x h1).fderiv
      simpa [D2, e, Function.comp_def] using congrArg (fun L => L e) h2
    have hlhs : deriv (fun s => D2 j (w · s) x) t =
        fderiv ℝ (fderiv ℝ (fun z : Space 2 × ℝ => w z.1 z.2)) (x, t) (0, 1) (e, 0) := by
      rw [hdx_ev.deriv_eq]
      have hdif := ((hw_at x).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      have hclm := hdif.hasFDerivAt.clm_apply (hasFDerivAt_const (e, (0 : ℝ)) (x, t))
      have h1 : HasDerivAt (fun s : ℝ => ((x, s) : Space 2 × ℝ)) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      have h2 := (hclm.comp_hasDerivAt t h1).deriv
      simpa [Function.comp_def] using h2
    have hrhs : D2 j (fun y => deriv (w y ·) t) x =
        fderiv ℝ (fderiv ℝ (fun z : Space 2 × ℝ => w z.1 z.2)) (x, t) (e, 0) (0, 1) := by
      simp_rw [hdt_f]
      have hdif := ((hw_at x).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      have hclm := hdif.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : Space 2), (1 : ℝ)) (x, t))
      have h1 : HasFDerivAt (fun y : Space 2 => ((y, t) : Space 2 × ℝ)) (ContinuousLinearMap.inl ℝ (Space 2) ℝ) x :=
        hasFDerivAt_prodMk_left x t
      have h2 := (hclm.comp x h1).fderiv
      simpa [D2, e, Function.comp_def] using congrArg (fun L => L e) h2
    rw [hlhs, hrhs]
    exact hsym.symm
  -- Spatial partial derivative of the PDE along `e_j`:
  have hDj_pde : ∀ j : Fin 2,
      deriv (fun s => D2 j (w · s) x) t +
        fderiv ℝ (D2 j (w · t)) x (U x t) + fderiv ℝ (w · t) x (D2 j (U · t) x) =
      nu * Δ (D2 j (w · t)) x := by
    intro j
    let e : Space 2 := EuclideanSpace.single j 1
    have hfun : (fun y => deriv (w y ·) t + fderiv ℝ (w · t) y (U y t)) = fun y => nu * Δ (w · t) y :=
      funext fun y => by rw [← hdt_eq y]; exact hPDE t ht_cc y
    have hdt_smooth : ContDiff ℝ ∞ fun y : Space 2 => deriv (w y ·) t := by
      have h1 : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ =>
          fderivWithin ℝ (fun y : Space 2 × ℝ => w y.1 y.2) (univ ×ˢ Icc 0 S) z (0, 1)) (univ ×ˢ Icc 0 S) :=
        (hw_smooth.fderivWithin hU_dom (by simp)).clm_apply contDiffOn_const
      have h2 : ContDiffOn ℝ ∞ (fun y : Space 2 =>
          fderivWithin ℝ (fun z : Space 2 × ℝ => w z.1 z.2) (univ ×ˢ Icc 0 S) (y, t) (0, 1)) univ :=
        h1.comp (f := fun y : Space 2 => (y, t)) (contDiff_id.prodMk contDiff_const).contDiffOn
          fun _ _ => ⟨mem_univ _, ht_cc⟩
      refine contDiffOn_univ.1 (h2.congr fun y _ => ?_)
      rw [← hdt_eq y]
      have hline : HasDerivWithinAt (fun s : ℝ => ((y, s) : Space 2 × ℝ)) (0, 1) (Icc 0 S) t :=
        (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
      exact (((hw_smooth (y, t) ⟨mem_univ _, ht_cc⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt
        t hline fun s hs => ⟨mem_univ _, hs⟩).derivWithin (hJ t ht_cc)
    have hadv_deriv : HasFDerivAt (fun y => fderiv ℝ (w · t) y (U y t))
        ((fderiv ℝ (w · t) x).comp (fderiv ℝ (U · t) x) + (fderiv ℝ (fderiv ℝ (w · t)) x).flip (U x t)) x :=
      (((hslice_w.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt).clm_apply
        (hslice_U.differentiable (by simp) x).hasFDerivAt
    have hlap_smooth : ContDiff ℝ ∞ (Δ (w · t)) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (w · t) (EuclideanSpace.basisFun (Fin 2) ℝ)]
      exact ContDiff.sum fun i _ =>
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space 2) ℝ _).contDiff.comp
          (hslice_w.iteratedFDeriv_right (m := ∞) (by simp))
    have hD_eq := congrArg (fun f => D2 j f x) hfun
    have hL : D2 j (fun y => deriv (w y ·) t + fderiv ℝ (w · t) y (U y t)) x =
        D2 j (fun y => deriv (w y ·) t) x +
          fderiv ℝ (D2 j (w · t)) x (U x t) + fderiv ℝ (w · t) x (D2 j (U · t) x) := by
      have hadd := ((hdt_smooth.differentiable (by simp) x).hasFDerivAt.fun_add hadv_deriv).fderiv
      have h1 := congrArg (fun L => L e) hadd
      have hsym_w : fderiv ℝ (fderiv ℝ (w · t)) x e (U x t) = fderiv ℝ (D2 j (w · t)) x (U x t) := by
        have hclm := (((hslice_w.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt).clm_apply
          (hasFDerivAt_const e x)
        have hsym2 := (hslice_w.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (U x t) e
        change fderiv ℝ (fderiv ℝ (w · t)) x e (U x t) = fderiv ℝ (fun y => fderiv ℝ (w · t) y e) x (U x t)
        simpa [hsym2] using (congrArg (fun L => L (U x t)) hclm.fderiv).symm
      simpa [D2, e, hsym_w, add_assoc, add_comm, add_left_comm] using h1
    have hR : D2 j (fun y => nu * Δ (w · t) y) x = nu * Δ (D2 j (w · t)) x := by
      have hsm : D2 j (fun y => nu * Δ (w · t) y) x = nu * D2 j (Δ (w · t)) x := by
        simpa [D2, e] using congrArg (fun L => L e) ((hlap_smooth.differentiable (by simp) x).hasFDerivAt.const_mul nu).fderiv
      rw [hsm, D2_laplacian_eq j hslice_w x]
    rw [hcomm_t j]
    linarith [hD_eq, hL, hR]
  -- Apply chain rule to `g_j^2`:
  have hsq_pde : ∀ j : Fin 2,
      deriv (fun s => D2 j (w · s) x ^ 2) t +
        fderiv ℝ (fun y => D2 j (w · t) y ^ 2) x (U x t) - nu * Δ (fun y => D2 j (w · t) y ^ 2) x ≤
      -2 * D2 j (w · t) x * fderiv ℝ (w · t) x (D2 j (U · t) x) := by
    intro j
    have hgt : DifferentiableAt ℝ (fun s => D2 j (w · s) x) t := by
      have h1 : ContDiffOn ℝ ∞ (fun s => D2 j (w · s) x) (Icc 0 S) :=
        (hDj_smooth j).comp (f := fun s : ℝ => (x, s)) (contDiff_const.prodMk contDiff_id).contDiffOn
          fun s hs => ⟨mem_univ _, hs⟩
      exact (h1.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
    have hdt : deriv (fun s => D2 j (w · s) x ^ 2) t = 2 * D2 j (w · t) x * deriv (fun s => D2 j (w · s) x) t := by
      have h := (hgt.hasDerivAt.pow 2).deriv
      change deriv (fun s => D2 j (w · s) x ^ 2) t = _ at h
      norm_num at h
      linarith
    have hdx : fderiv ℝ (fun y => D2 j (w · t) y ^ 2) x (U x t) =
        2 * D2 j (w · t) x * fderiv ℝ (D2 j (w · t)) x (U x t) := by
      have h := (((hslice_g j).differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
      have h' := congrArg (fun L => L (U x t)) h
      change fderiv ℝ (fun y => D2 j (w · t) y ^ 2) x (U x t) = _ at h'
      simp at h'
      linarith
    have hlap_sq := laplacian_sq_eq (hslice_g j) x
    have hgrad_nn : 0 ≤ 2 * (D2 0 (D2 j (w · t)) x ^ 2 + D2 1 (D2 j (w · t)) x ^ 2) := by positivity
    have h1 := hDj_pde j
    have h2 : 2 * D2 j (w · t) x * (deriv (fun s => D2 j (w · s) x) t +
        fderiv ℝ (D2 j (w · t)) x (U x t) + fderiv ℝ (w · t) x (D2 j (U · t) x)) =
        2 * D2 j (w · t) x * (nu * Δ (D2 j (w · t)) x) :=
      congrArg (2 * D2 j (w · t) x * ·) h1
    rw [hdt, hdx, hlap_sq]
    linarith [h2, mul_nonneg hnu hgrad_nn]
  -- Sum `j = 0, 1` and bound the stretching term `|⟨∇w, (∇U)ᵀ ∇w⟩| ≤ ‖∇U‖ · ‖∇w‖²`:
  have hF_dt : deriv (F x ·) t =
      deriv (fun s => D2 0 (w · s) x ^ 2) t + deriv (fun s => D2 1 (w · s) x ^ 2) t := by
    have hd0 : DifferentiableAt ℝ (fun s => D2 0 (w · s) x ^ 2) t :=
      ((((hDj_smooth 0).pow 2).comp (f := fun s : ℝ => (x, s)) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩).contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ (fun s => D2 1 (w · s) x ^ 2) t :=
      ((((hDj_smooth 1).pow 2).comp (f := fun s : ℝ => (x, s)) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩).contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
    exact deriv_fun_add hd0 hd1
  have hF_dx : fderiv ℝ (F · t) x (U x t) =
      fderiv ℝ (fun y => D2 0 (w · t) y ^ 2) x (U x t) +
        fderiv ℝ (fun y => D2 1 (w · t) y ^ 2) x (U x t) := by
    have h := ((((hslice_g 0).pow 2).differentiable (by simp) x).hasFDerivAt.fun_add
      (((hslice_g 1).pow 2).differentiable (by simp) x).hasFDerivAt).fderiv
    simpa [F] using congrArg (fun L => L (U x t)) h
  have hF_lap : Δ (F · t) x = Δ (fun y => D2 0 (w · t) y ^ 2) x + Δ (fun y => D2 1 (w · t) y ^ 2) x :=
    ContDiffAt.laplacian_add (((hslice_g 0).pow 2).contDiffAt.of_le (by simp))
      (((hslice_g 1).pow 2).contDiffAt.of_le (by simp))
  let gvec : Space 2 := !₂[D2 0 (w · t) x, D2 1 (w · t) x]
  have hgvec_sq : ‖gvec‖ ^ 2 = F x t := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [gvec, F, Real.norm_eq_abs, sq_abs]
  have hbilin : D2 0 (w · t) x * fderiv ℝ (w · t) x (D2 0 (U · t) x) +
      D2 1 (w · t) x * fderiv ℝ (w · t) x (D2 1 (U · t) x) =
      inner ℝ gvec (fderiv ℝ (U · t) x gvec) := by
    have hfw : ∀ v : Space 2, fderiv ℝ (w · t) x v = v 0 * D2 0 (w · t) x + v 1 * D2 1 (w · t) x := fun v => by
      have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hv]
      simp [D2]
    have hUg : fderiv ℝ (U · t) x gvec = gvec 0 • D2 0 (U · t) x + gvec 1 • D2 1 (U · t) x := by
      have hv : gvec = gvec 0 • EuclideanSpace.single 0 1 + gvec 1 • EuclideanSpace.single 1 1 := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hv]
      simp [D2]
    rw [hfw, hfw, hUg, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [gvec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  have hstretch : -(2 * D2 0 (w · t) x * fderiv ℝ (w · t) x (D2 0 (U · t) x)) +
      -(2 * D2 1 (w · t) x * fderiv ℝ (w · t) x (D2 1 (U · t) x)) ≤ 2 * M * F x t := by
    have h1 : |inner ℝ gvec (fderiv ℝ (U · t) x gvec)| ≤ M * F x t := by
      calc |inner ℝ gvec (fderiv ℝ (U · t) x gvec)|
          ≤ ‖gvec‖ * ‖fderiv ℝ (U · t) x gvec‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖gvec‖ * (M * ‖gvec‖) := by
            gcongr
            exact (fderiv ℝ (U · t) x).le_of_opNorm_le (hM t ht_cc x) gvec
        _ = M * ‖gvec‖ ^ 2 := by ring
        _ = M * F x t := by rw [hgvec_sq]
    have h2 := neg_le_of_abs_le h1
    linarith [hbilin]
  have hs0 := hsq_pde 0
  have hs1 := hsq_pde 1
  rw [hF_dt, hF_dx, hF_lap]
  linarith

end LeanBoard.HeightIndep
