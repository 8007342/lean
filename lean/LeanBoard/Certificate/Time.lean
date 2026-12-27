import Mathlib
import LeanBoard.BKM.Calculus
import LeanBoard.Certificate.Space
import LeanBoard.NS3D.TimeSet

/-!
# `T1`, `T2`: the distance to an approximate flow stays below a barrier

`IsApprox T w q` says that `(w, q)` is an approximate flow on `[0, T]`: smooth, periodic, `w` without divergence. Its
`residual` is what is missing in the equation. `dist v w t` is the energy plus the steepness of `v - w` at the time `t`.
If a function `B` starts above the distance, grows faster than the rate of `Space.lean` allows, and is never above
`16 ν²`, then the distance stays below `B`, on every `[0, S]` where the true flow `v` exists.
Plan: `plan/certificate.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM LeanBoard.Decay
open scoped ContDiff Laplacian

namespace LeanBoard.Certificate

/-- An approximate flow on `[0, T]`: a smooth periodic field without divergence, and a smooth periodic function in the
place of the pressure. No equation is asked. -/
structure IsApprox (T : ℝ) (w : Space 3 → ℝ → Space 3) (q : Space 3 → ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => w z.1 z.2) (univ ×ˢ Icc 0 T)
  smooth_q : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => q z.1 z.2) (univ ×ˢ Icc 0 T)
  periodic : ∀ t ∈ Icc 0 T, IsOnePeriodic (w · t)
  periodic_q : ∀ t ∈ Icc 0 T, IsOnePeriodic (q · t)
  div_free : ∀ t ∈ Icc 0 T, ∀ x, divergence (w · t) x = 0

/-- What is missing in the equation: `r = ∂ₜw + (w·∇)w - νΔw + ∇q`. -/
noncomputable def residual (nu T : ℝ) (w : Space 3 → ℝ → Space 3) (q : Space 3 → ℝ → ℝ) (x : Space 3) (t : ℝ) :
    Space 3 :=
  derivWithin (w x ·) (Icc 0 T) t + fderiv ℝ (w · t) x (w x t) - nu • Δ (w · t) x + gradient (q · t) x

/-- The energy plus the steepness of a field: the square of its H¹ norm. -/
noncomputable def size (u : Space 3 → Space 3) : ℝ := (∫ x in box 3, ‖u x‖ ^ 2) + steepness u

/-- The square of the H¹ distance of two flows at the time `t`. -/
noncomputable def dist (v w : Space 3 → ℝ → Space 3) (t : ℝ) : ℝ := size fun x => v x t - w x t

theorem size_nonneg (u : Space 3 → Space 3) : 0 ≤ size u :=
  add_nonneg (integral_nonneg fun _ => by positivity) (steepness_nonneg u)

/-! ### Time and space derivatives -/

section Joint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S t : ℝ} {f : Space 3 → ℝ → E}

private lemma slice_joint {J : Set ℝ} (ht : t ∈ J)
    (hf : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ J)) : ContDiff ℝ ∞ (f · t) :=
  slice_contDiff ht fun x => hf (x, t) ⟨mem_univ _, ht⟩

private lemma D_joint' {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ J)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => D i (f · z.2) z.1) (univ ×ˢ J) := by
  have h := (hf.fderivWithin (m := ∞) (uniqueDiffOn_univ.prod hJ) (by simp)).clm_apply
    (contDiffOn_const (c := ((EuclideanSpace.single i 1, 0) : Space 3 × ℝ)))
  refine h.congr fun z hz => ?_
  have h1 : HasFDerivWithinAt (fun y : Space 3 => ((y, z.2) : Space 3 × ℝ)) (.inl ℝ (Space 3) ℝ) univ z.1 :=
    (hasFDerivAt_prodMk_left z.1 z.2).hasFDerivWithinAt
  have h2 := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt.comp (t := univ ×ˢ J) z.1 h1 fun y _ =>
    ⟨mem_univ _, hz.2⟩
  exact congrArg (fun A => A (EuclideanSpace.single i 1)) (hasFDerivWithinAt_univ.1 h2).fderiv

private lemma time_joint {J : Set ℝ} (ht : t ∈ J) (hf : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ J))
    (x : Space 3) : HasDerivWithinAt (f x ·)
      (fderivWithin ℝ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ J) (x, t) (0, 1)) J t := by
  have h1 : HasDerivWithinAt (fun s : ℝ => ((x, s) : Space 3 × ℝ)) (0, 1) J t :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  exact (hf.differentiableOn (by simp) (x, t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t h1
    fun s hs => ⟨mem_univ _, hs⟩

/-- The time derivative is smooth in space. -/
theorem dt_contDiff {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (ht : t ∈ J)
    (hf : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ J)) :
    ContDiff ℝ ∞ fun x => derivWithin (f x ·) J t := by
  have h := (hf.fderivWithin (m := ∞) (uniqueDiffOn_univ.prod hJ) (by simp)).clm_apply
    (contDiffOn_const (c := ((0, 1) : Space 3 × ℝ)))
  have h2 := slice_joint (f := fun x s => fderivWithin ℝ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ J) (x, s) (0, 1))
    ht h
  rwa [show (fun x => derivWithin (f x ·) J t) = _ from funext fun x => (time_joint ht hf x).derivWithin (hJ t ht)]

/-- Time and space derivatives commute. -/
private lemma deriv_D' (ht : t ∈ Ioo 0 S) (hf : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ Icc 0 S))
    (i : Fin 3) (x : Space 3) : derivWithin (fun s => D i (f · s) x) (Icc 0 S) t =
      D i (fun x => derivWithin (f x ·) (Icc 0 S) t) x := by
  have hn := Icc_mem_nhds ht.1 ht.2
  simp only [derivWithin_of_mem_nhds hn]
  let Φ : Space 3 × ℝ → E := fun z => f z.1 z.2
  have hΩ : IsOpen (univ ×ˢ Ioo 0 S : Set (Space 3 × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hΦ : ∀ z ∈ (univ ×ˢ Ioo 0 S : Set (Space 3 × ℝ)), ContDiffAt ℝ ∞ Φ z := fun z hz =>
    (hf.mono (prod_mono_right Ioo_subset_Icc_self)).contDiffAt (hΩ.mem_nhds hz)
  have hd : ∀ z ∈ (univ ×ˢ Ioo 0 S : Set (Space 3 × ℝ)), HasFDerivAt Φ (fderiv ℝ Φ z) z := fun z hz =>
    ((hΦ z hz).differentiableAt (by simp)).hasFDerivAt
  have hz : ((x, t) : Space 3 × ℝ) ∈ (univ ×ˢ Ioo 0 S : Set (Space 3 × ℝ)) := ⟨mem_univ _, ht⟩
  have h2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (x, t)) (x, t) :=
    (((hΦ _ hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((x, s) : Space 3 × ℝ)) (0, 1) t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hslice : HasFDerivAt (fun y : Space 3 => ((y, t) : Space 3 × ℝ)) (.inl ℝ (Space 3) ℝ) x :=
    hasFDerivAt_prodMk_left x t
  have l1 : (fun s => D i (f · s) x) =ᶠ[𝓝 t] fun s => fderiv ℝ Φ (x, s) (EuclideanSpace.single i 1, 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have h3 := (hd (x, s) ⟨mem_univ _, hs⟩).comp x (hasFDerivAt_prodMk_left x s)
    exact congrArg (fun A => A (EuclideanSpace.single i 1)) h3.fderiv
  have l2 : HasDerivAt (fun s => fderiv ℝ Φ (x, s) (EuclideanSpace.single i 1, 0))
      (fderiv ℝ (fderiv ℝ Φ) (x, t) (0, 1) (EuclideanSpace.single i 1, 0)) t := by
    have h3 := (h2.comp_hasDerivAt t hline).clm_apply (hasDerivAt_const t
      ((EuclideanSpace.single i 1, 0) : Space 3 × ℝ))
    simpa using h3
  have r1 : (fun y => deriv (f y ·) t) = fun y => fderiv ℝ Φ (y, t) (0, 1) := funext fun y =>
    ((hd (y, t) ⟨mem_univ _, ht⟩).comp_hasDerivAt t
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _) :
        HasDerivAt (fun s : ℝ => ((y, s) : Space 3 × ℝ)) (0, 1) t)).deriv
  have r2 := ((h2.comp x hslice).clm_apply (hasFDerivAt_const ((0, 1) : Space 3 × ℝ) x)).fderiv
  rw [l1.deriv_eq, l2.deriv, r1]
  refine Eq.trans ?_ (congrArg (fun A => A (EuclideanSpace.single i 1)) r2).symm
  refine (((hΦ _ hz).isSymmSndFDerivAt (by simp)).eq _ _).trans ?_
  simp

end Joint

/-! ### The distance in time -/

/-- The size of a smooth periodic field that moves is continuous in time, and its rate comes from Green's formula. -/
theorem size_hasDerivWithinAt {S : ℝ} (hS : 0 < S) {e : Space 3 → ℝ → Space 3}
    (he : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => e z.1 z.2) (univ ×ˢ Icc 0 S))
    (pe : ∀ t ∈ Icc 0 S, IsOnePeriodic (e · t)) :
    ContinuousOn (fun t => size (e · t)) (Icc 0 S) ∧ ∀ t ∈ Ioo 0 S, HasDerivAt (fun t => size (e · t))
      (2 * (∫ x in box 3, inner ℝ (derivWithin (e x ·) (Icc 0 S) t) (e x t)) -
        2 * ∫ x in box 3, inner ℝ (derivWithin (e x ·) (Icc 0 S) t) (Δ (e · t) x)) t := by
  have hJ : UniqueDiffOn ℝ (Icc 0 S) := uniqueDiffOn_Icc hS
  have h1 := fun t ht => hasDerivWithinAt_energy_Icc (t := t) hS he ht
  have h2 := fun i t ht => hasDerivWithinAt_energy_Icc (t := t) hS (d := fun x s => D i (e · s) x) (D_joint' hJ he i) ht
  have h3 : ∀ t ∈ Icc 0 S, HasDerivWithinAt (fun t => size (e · t)) _ (Icc 0 S) t := fun t ht =>
    (h1 t ht).add (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) => h2 i t ht)
  refine ⟨fun t ht => (h3 t ht).continuousWithinAt, fun t ht => ?_⟩
  have hts := Ioo_subset_Icc_self ht
  refine ((h3 t hts).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_
  have se := slice_joint hts he
  have sF := dt_contDiff hJ hts he
  have pF : IsOnePeriodic fun x => derivWithin (e x ·) (Icc 0 S) t := fun x i =>
    derivWithin_congr (fun s hs => pe s hs x i) (pe t hts x i)
  have g := green sF se pF (pe t hts)
  simp only [integral_const_mul, ← Finset.mul_sum, deriv_D' ht he]
  rw [g]
  ring

/-- The equation of the difference. -/
private lemma difference_eq {nu T S : ℝ} (hS : 0 < S) (hST : S ≤ T) {w : Space 3 → ℝ → Space 3} {q : Space 3 → ℝ → ℝ}
    (ha : IsApprox T w q) {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hv : NSOn nu (Icc 0 S) v p) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : Space 3) : derivWithin (fun s => v x s - w x s) (Icc 0 S) t =
      force nu (fun x => v x t - w x t) (w · t) (residual nu T w q · t) (fun x => p x t - q x t) x := by
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  have hu := uniqueDiffOn_Icc hS t ht
  have hv1 : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 S) := fun z hz => (hv z.2 hz.2).vel z.1
  have sv := slice_contDiff ht (hv t ht).vel
  have sp := slice_contDiff ht (hv t ht).pre
  have sw := slice_joint (hsub ht) ha.smooth
  have sq := slice_joint (hsub ht) ha.smooth_q
  have dw := time_joint (hsub ht) ha.smooth x
  have e1 : derivWithin (fun s => v x s - w x s) (Icc 0 S) t =
      derivWithin (v x ·) (Icc 0 S) t - derivWithin (w x ·) (Icc 0 T) t := by
    have h := ((time_joint ht hv1 x).sub (dw.mono hsub)).derivWithin hu
    rw [(time_joint ht hv1 x).derivWithin hu, dw.derivWithin (uniqueDiffOn_Icc (hS.trans_le hST) t (hsub ht))]
    exact h
  have e2 := eq_sub_of_add_eq ((hv t ht).eqn x)
  have fd : fderiv ℝ (fun x => v x t - w x t) x = fderiv ℝ (v · t) x - fderiv ℝ (w · t) x :=
    fderiv_fun_sub (sv.differentiable (by simp) x) (sw.differentiable (by simp) x)
  have lap : Δ (fun x => v x t - w x t) x = Δ (v · t) x - Δ (w · t) x :=
    ContDiffAt.laplacian_sub (sv.contDiffAt.of_le (by simp)) (sw.contDiffAt.of_le (by simp))
  have gr : gradient (fun x => p x t - q x t) x = gradient (p · t) x - gradient (q · t) x := by
    simp only [gradient]
    rw [fderiv_fun_sub (sp.differentiable (by simp) x) (sq.differentiable (by simp) x), map_sub]
  have hs : ∀ (A B : Space 3 →L[ℝ] Space 3) y, (A - B) y = A y - B y := fun _ _ _ => rfl
  rw [e1, e2, force, lap, gr]
  simp only [adv, residual, fd, hs, map_sub, smul_sub]
  abel

/-- **T2.** The distance to the approximate flow stays below the barrier, as long as the true flow exists. -/
theorem dist_le_barrier {nu T S : ℝ} (hnu : 0 < nu) (hS : 0 < S) (hST : S ≤ T) {w : Space 3 → ℝ → Space 3}
    {q : Space 3 → ℝ → ℝ} (ha : IsApprox T w q) {G H R B B' : ℝ → ℝ}
    (hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G t)
    (hH : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (w · t)) x‖ ≤ H t)
    (hR : ∀ t ∈ Icc 0 T, ∫ x in box 3, ‖residual nu T w q x t‖ ^ 2 ≤ R t)
    (hBc : ContinuousOn B (Icc 0 T)) (hBd : ∀ t ∈ Ioo 0 T, HasDerivAt B (B' t) t)
    (hB' : ∀ t ∈ Ioo 0 T, (4 * G t + 2 * H t + nu) * B t + 3 * R t / nu < B' t)
    (hBlt : ∀ t ∈ Icc 0 T, B t ≤ 16 * nu ^ 2) {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (hv : NSOn nu (Icc 0 S) v p) (h0 : dist v w 0 < B 0) : ∀ t ∈ Icc 0 S, dist v w t ≤ B t := by
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  have hJ : UniqueDiffOn ℝ (Icc 0 S) := uniqueDiffOn_Icc hS
  have hv1 : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 S) := fun z hz => (hv z.2 hz.2).vel z.1
  have he : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => v z.1 z.2 - w z.1 z.2) (univ ×ˢ Icc 0 S) :=
    hv1.sub (ha.smooth.mono (prod_mono_right hsub))
  have pe : ∀ t ∈ Icc 0 S, IsOnePeriodic fun x => v x t - w x t := fun t ht x i =>
    congrArg₂ (· - ·) ((hv t ht).per_v x i) (ha.periodic t (hsub ht) x i)
  obtain ⟨hc, hd⟩ := size_hasDerivWithinAt hS (e := fun x s => v x s - w x s) he pe
  -- the rate, wherever the distance is at most `16 ν²`
  have rate : ∀ t ∈ Ioo 0 S, dist v w t ≤ 16 * nu ^ 2 →
      2 * (∫ x in box 3, inner ℝ (derivWithin (fun s => v x s - w x s) (Icc 0 S) t) (v x t - w x t)) -
        2 * (∫ x in box 3, inner ℝ (derivWithin (fun s => v x s - w x s) (Icc 0 S) t) (Δ (fun x => v x t - w x t) x)) ≤
      (4 * G t + 2 * H t + nu) * dist v w t + 3 * R t / nu := fun t ht hle => by
    have hts := Ioo_subset_Icc_self ht
    have htT := hsub hts
    have sw := slice_joint htT ha.smooth
    have se := slice_joint (f := fun x s => v x s - w x s) hts he
    have sπ : ContDiff ℝ ∞ fun x => p x t - q x t :=
      (slice_contDiff hts (hv t hts).pre).sub (slice_joint htT ha.smooth_q)
    have pπ : IsOnePeriodic fun x => p x t - q x t := fun x i =>
      congrArg₂ (· - ·) ((hv t hts).per_p x i) (ha.periodic_q t htT x i)
    have de : ∀ x, divergence (fun x => v x t - w x t) x = 0 := fun x => by
      have sv := slice_contDiff hts (hv t hts).vel
      have h1 := (hv t hts).div_free x
      have h2 := ha.div_free t htT x
      rw [divergence_eq] at h1 h2 ⊢
      simp only [D_sub sv sw, PiLp.sub_apply, Finset.sum_sub_distrib, h1, h2, sub_zero]
    have hr : Continuous (residual nu T w q · t) := by
      have k1 := (dt_contDiff (uniqueDiffOn_Icc (hS.trans_le hST)) htT ha.smooth).continuous
      have k2 := (adv_contDiff sw sw).continuous
      have k3 := (laplacian_contDiff sw).continuous
      have k4 := (gradient_contDiff (slice_joint htT ha.smooth_q)).continuous
      exact ((k1.add k2).sub (k3.const_smul nu)).add k4
    have hsteep : steepness (fun x => v x t - w x t) ≤ 16 * nu ^ 2 := by
      refine le_trans ?_ hle
      have : 0 ≤ ∫ x in box 3, ‖v x t - w x t‖ ^ 2 := integral_nonneg fun x => by positivity
      simp only [dist, size]
      linarith
    simp only [fun x => difference_eq hS hST ha hv hts x]
    exact total_rate hnu se sw hr sπ (pe t hts) (ha.periodic t htT) pπ de (ha.div_free t htT) (hG t htT) (hH t htT)
      (hR t htT) hsteep
  intro t ht
  have z0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    exact h0.le
  -- a little later the distance is still below the barrier
  have hBS : ContinuousOn B (Icc 0 S) := hBc.mono hsub
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ : ∃ δ, 0 < δ ∧ δ < t ∧ dist v w δ ≤ B δ := by
    have hev : ∀ᶠ s in 𝓝[Icc 0 S] 0, dist v w s < B s := (hc 0 z0).eventually_lt (hBS 0 z0) h0
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 S] 0 :=
      nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hS) Ioc_subset_Icc_self)
    obtain ⟨δ, h1, h2, h3⟩ := ((hev.filter_mono hle).and (Ioo_mem_nhdsGT h)).exists
    exact ⟨δ, h2, h3, h1.le⟩
  have hsub2 : Icc δ S ⊆ Icc 0 S := Icc_subset_Icc_left hδ1.le
  have hin : ∀ s ∈ Ico δ S, s ∈ Ioo 0 S := fun s hs => ⟨hδ1.trans_le hs.1, hs.2⟩
  refine image_le_of_deriv_right_lt_deriv_boundary' (hc.mono hsub2)
    (fun s hs => (hd s (hin s hs)).hasDerivWithinAt) hδ3 (hBS.mono hsub2)
    (fun s hs => (hBd s ⟨(hin s hs).1, (hin s hs).2.trans_le hST⟩).hasDerivWithinAt) (fun s hs heq => ?_)
    ⟨hδ2.le, ht.2⟩
  have hsT : s ∈ Ioo 0 T := ⟨(hin s hs).1, (hin s hs).2.trans_le hST⟩
  change dist v w s = B s at heq
  refine (rate s (hin s hs) (heq ▸ hBlt s (Ioo_subset_Icc_self hsT))).trans_lt ?_
  rw [heq]
  exact hB' s hsT

end LeanBoard.Certificate
