import LeanBoard.NS3D.TimeSet
import LeanBoard.BKM.Calculus

/-!
# `D1`: height-independence is preserved for velocity and pressure (`ν ≥ 0`)

If a smooth periodic 3D initial velocity `u₀` does not depend on the height coordinate `x 2`
(`∀ x (h : ℝ), u₀ (x + h • e₂) = u₀ x`), then for any smooth periodic solution `(v, p)` on `[0, S]` (`0 ≤ nu`):
1. The shifted flow `(x, t) ↦ (v (x + h • e₂) t, p (x + h • e₂) t)` solves the exact same equation with the same start,
   so uniqueness (`NSOn.unique`) gives `v (x + h • e₂) t = v x t` and `D 2 (v · t) x = 0`.
2. By the momentum equation, `gradient (p · t)` is also height-independent; in particular `D 2 (p · t)` is constant
   along `e₂`. Since `p (·, t)` is 1-periodic in `x 2`, `D 2 (p · t) x = 0` and `p (x + h • e₂) t = p x t`.

Plan: `plan/ns-after-bkm.md` (Section 6, Candidate (d)).
-/

open MeasureTheory Set Filter Topology InnerProductSpace ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.HeightIndep

/-- A field on `Space 3` does not depend on the height coordinate `x 2`. -/
def IsHeightIndep {F : Type*} (u : Space 3 → F) : Prop :=
  ∀ (x : Space 3) (h : ℝ), u (x + h • EuclideanSpace.single 2 1) = u x

/-- Spatial translation preserves `NSOn nu J v p`. -/
theorem nsOn_translate_space {n : ℕ} {nu : ℝ} {J : Set ℝ} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (hv : NSOn nu J v p) (a : Space n) :
    NSOn nu J (fun x t => v (x + a) t) (fun x t => p (x + a) t) := fun t ht => by
  have H := hv t ht
  have htr : ContDiff ℝ ∞ fun z : Space n × ℝ => ((z.1 + a, z.2) : Space n × ℝ) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hmap : MapsTo (fun z : Space n × ℝ => ((z.1 + a, z.2) : Space n × ℝ)) (univ ×ˢ J) (univ ×ˢ J) :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  have hsv : ContDiff ℝ ∞ (v · t) := contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ J)
    (g := fun z : Space n × ℝ => v z.1 z.2) (f := fun y : Space n => (y, t)) x (H.vel x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  have hsp : ContDiff ℝ ∞ (p · t) := contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ J)
    (g := fun z : Space n × ℝ => p z.1 z.2) (f := fun y : Space n => (y, t)) x (H.pre x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  have hf_v : ∀ x, fderiv ℝ (fun y => v (y + a) t) x = fderiv ℝ (v · t) (x + a) := fun x => by
    have h1 : HasFDerivAt (fun y : Space n => y + a) (ContinuousLinearMap.id ℝ (Space n)) x :=
      (hasFDerivAt_id x).add_const a
    have h2 := ((hsv.differentiable (by simp) (x + a)).hasFDerivAt.comp x h1).fderiv
    simpa [Function.comp_def] using h2
  have hf_p : ∀ x, fderiv ℝ (fun y => p (y + a) t) x = fderiv ℝ (p · t) (x + a) := fun x => by
    have h1 : HasFDerivAt (fun y : Space n => y + a) (ContinuousLinearMap.id ℝ (Space n)) x :=
      (hasFDerivAt_id x).add_const a
    have h2 := ((hsp.differentiable (by simp) (x + a)).hasFDerivAt.comp x h1).fderiv
    simpa [Function.comp_def] using h2
  have hlap_v : ∀ x, Δ (fun y => v (y + a) t) x = Δ (v · t) (x + a) := fun x => by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => v (y + a) t) (EuclideanSpace.basisFun (Fin n) ℝ),
      laplacian_eq_iteratedFDeriv_orthonormalBasis (v · t) (EuclideanSpace.basisFun (Fin n) ℝ)]
    dsimp only
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : iteratedFDeriv ℝ 2 (fun y => v (y + a) t) x = iteratedFDeriv ℝ 2 (v · t) (x + a) := by
      ext m
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      have hfd : fderiv ℝ (fun y => v (y + a) t) = fun y => fderiv ℝ (v · t) (y + a) := funext hf_v
      rw [hfd]
      have h1 : HasFDerivAt (fun y : Space n => y + a) (ContinuousLinearMap.id ℝ (Space n)) x :=
        (hasFDerivAt_id x).add_const a
      have hdif : DifferentiableAt ℝ (fderiv ℝ (v · t)) (x + a) :=
        ((hsv.fderiv_right (m := 1) (by simp)).differentiable (by simp)) (x + a)
      have hc := (hdif.hasFDerivAt.comp x h1).fderiv
      have hc' : fderiv ℝ (fun y => fderiv ℝ (v · t) (y + a)) x = fderiv ℝ (fderiv ℝ (v · t)) (x + a) := by
        simpa [Function.comp_def] using hc
      rw [hc']
    rw [h2]
  refine ⟨fun x => ?_, fun x => ?_,
    fun x => ContDiffWithinAt.comp (g := fun z : Space n × ℝ => v z.1 z.2) (x, t) (H.vel (x + a))
      htr.contDiffWithinAt hmap,
    fun x => ContDiffWithinAt.comp (g := fun z : Space n × ℝ => p z.1 z.2) (x, t) (H.pre (x + a))
      htr.contDiffWithinAt hmap,
    fun x i => by dsimp only; rw [add_right_comm]; exact H.per_v (x + a) i,
    fun x i => by dsimp only; rw [add_right_comm]; exact H.per_p (x + a) i⟩
  · have hgrad : gradient (fun y => p (y + a) t) x = gradient (p · t) (x + a) := by
      simp [gradient, hf_p x]
    rw [hf_v x, hlap_v x, hgrad]
    exact H.eqn (x + a)
  · rw [divergence, hf_v x]
    exact H.div_free (x + a)

/-- **D1a:** If `u₀` is height-independent, then any smooth periodic solution on `[0, S]` (`0 ≤ nu`) has
height-independent velocity at every `t ∈ [0, S]`. -/
theorem velocity_height_indep {nu S : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (hv : NSOn nu (Icc 0 S) v p) (h0 : IsHeightIndep (v · 0)) :
    ∀ t ∈ Icc 0 S, IsHeightIndep (v · t) := by
  intro t ht x h
  exact (nsOn_translate_space hv (h • EuclideanSpace.single 2 1)).unique hnu hS hv (fun y => h0 y h) t ht x

/-- Height-independence implies vanishing partial derivative along `e₂`. -/
theorem D2_eq_zero_of_heightIndep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space 3 → F} (hf : ContDiff ℝ ∞ f) (hhi : IsHeightIndep f) (x : Space 3) :
    D 2 f x = 0 := by
  let e : Space 3 := EuclideanSpace.single 2 1
  let γ : ℝ → Space 3 := fun s => x + s • e
  have h1 : HasDerivAt γ e 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    rwa [one_smul] at h
  have hγ0 : γ 0 = x := by simp [γ]
  have h2 : HasDerivAt (f ∘ γ) (fderiv ℝ f x e) 0 := by
    have hd := (hf.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 h1
    rwa [hγ0] at hd
  have hconst : f ∘ γ = fun _ => f x := funext (hhi x)
  have h3 : HasDerivAt (f ∘ γ) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 (f x)
  exact h2.unique h3

/-- **D1b (Pressure height-independence):** For a height-independent smooth periodic solution `(v, p)` on `[0, S]`,
the pressure is also height-independent (`p (x + h • e₂) t = p x t`) and `D 2 (p · t) x = 0`. -/
theorem pressure_height_indep {nu S : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (hv : NSOn nu (Icc 0 S) v p) (h0 : IsHeightIndep (v · 0)) :
    ∀ t ∈ Icc 0 S, IsHeightIndep (p · t) := by
  have hvel := velocity_height_indep hnu hS hv h0
  intro t ht x h
  have H := hv t ht
  have hsv : ContDiff ℝ ∞ (v · t) := contDiffOn_univ.1 fun y _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
    (g := fun z : Space 3 × ℝ => v z.1 z.2) (f := fun w : Space 3 => (w, t)) y (H.vel y)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  have hsp : ContDiff ℝ ∞ (p · t) := contDiffOn_univ.1 fun y _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
    (g := fun z : Space 3 × ℝ => p z.1 z.2) (f := fun w : Space 3 => (w, t)) y (H.pre y)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  -- `gradient (p · t)` is invariant under shifts by `s • e₂` because all velocity terms in the PDE are:
  have hgrad_inv : ∀ (y : Space 3) (s : ℝ),
      gradient (p · t) (y + s • EuclideanSpace.single 2 1) = gradient (p · t) y := by
    intro y s
    let a : Space 3 := s • EuclideanSpace.single 2 1
    have hv_eq : ∀ w, ∀ r ∈ Icc 0 S, v (w + a) r = v w r := fun w r hr => hvel r hr w s
    have hdt : derivWithin (v (y + a) ·) (Icc 0 S) t = derivWithin (v y ·) (Icc 0 S) t :=
      derivWithin_congr (fun r hr => hv_eq y r hr) (hv_eq y t ht)
    have htr := (nsOn_translate_space hv a t ht).eqn y
    have hv_slice : (fun w => v (w + a) t) = (v · t) := funext fun w => hv_eq w t ht
    have hgrad_eq : gradient (fun w => p (w + a) t) y = gradient (p · t) (y + a) := by
      have h1 : HasFDerivAt (fun w : Space 3 => w + a) (ContinuousLinearMap.id ℝ (Space 3)) y :=
        (hasFDerivAt_id y).add_const a
      have h2 := ((hsp.differentiable (by simp) (y + a)).hasFDerivAt.comp y h1).fderiv
      simp [gradient, show fderiv ℝ (fun w => p (w + a) t) y = fderiv ℝ (p · t) (y + a) by
        simpa [Function.comp_def] using h2]
    rw [hdt, hv_slice, hgrad_eq, hv_eq y t ht] at htr
    have he := H.eqn y
    -- Both equations say `LHS = nu • Δ v y - gradient p (...)`:
    have hsub : nu • Δ (v · t) y - gradient (p · t) (y + a) = nu • Δ (v · t) y - gradient (p · t) y :=
      htr.symm.trans he
    exact sub_right_inj.1 hsub
  -- Along the vertical line `g s = p (x + s • e₂) t`, `g' s = D 2 (p · t) x` is constant:
  let e : Space 3 := EuclideanSpace.single 2 1
  let γ : ℝ → Space 3 := fun s => x + s • e
  let g : ℝ → ℝ := (p · t) ∘ γ
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (D 2 (p · t) x) s := fun s => by
    have h1 : HasDerivAt γ e s := by
      have h' := ((hasDerivAt_id s).smul_const e).const_add x
      rwa [one_smul] at h'
    have h2 : HasDerivAt g (fderiv ℝ (p · t) (γ s) e) s :=
      (hsp.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s h1
    have hd_eq : fderiv ℝ (p · t) (γ s) e = D 2 (p · t) x := by
      have hg1 := congrArg (fun w : Space 3 => w 2) (hgrad_inv x s)
      simpa [γ, e, gradient_apply, D] using hg1
    rwa [hd_eq] at h2
  -- By MVT on `[0, 1]` and 1-periodicity `g 1 = g 0`, the constant slope `D 2 (p · t) x` is 0:
  have hg01 : g 1 = g 0 := by
    change p (x + (1 : ℝ) • e) t = p (x + (0 : ℝ) • e) t
    simp only [one_smul, zero_smul, add_zero, e]
    exact H.per_p x 2
  have hslope0 : D 2 (p · t) x = 0 := by
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => D 2 (p · t) x) zero_lt_one
      (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ => hg_deriv s)
    simp [hg01] at hc
    exact hc
  -- Since `g' ≡ 0`, `g h = g 0`:
  have hconst : g h = g 0 := is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
    (fun s => by rw [(hg_deriv s).deriv, hslope0]) h 0
  change p (x + h • e) t = p (x + (0 : ℝ) • e) t at hconst
  simpa [e] using hconst

/-- Corollary: `D 2 (p · t) x = 0` for a height-independent solution on `[0, S]`. -/
theorem D2_pressure_eq_zero {nu S : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (hv : NSOn nu (Icc 0 S) v p) (h0 : IsHeightIndep (v · 0))
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space 3) : D 2 (p · t) x = 0 := by
  have hsp : ContDiff ℝ ∞ (p · t) := contDiffOn_univ.1 fun y _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
    (g := fun z : Space 3 × ℝ => p z.1 z.2) (f := fun w : Space 3 => (w, t)) y ((hv t ht).pre y)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  exact D2_eq_zero_of_heightIndep hsp (pressure_height_indep hnu hS hv h0 t ht) x

end LeanBoard.HeightIndep
