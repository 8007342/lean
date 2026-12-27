import Mathlib
import LeanBoard.NS3D.TimeSet
import LeanBoard.Decay.Poincare

/-!
# A flow with friction comes to rest

Let `(v, p)` be a smooth periodic solution without force on `[0, T]`, in any dimension `n`, with viscosity `ν ≥ 0`, and
let `m` be the mean of `v` over the unit box at time 0. Then for `t` in `[0, T]`
`∫ ‖v(t) - m‖² ≤ exp (-8 π² ν t) · ∫ ‖v(0) - m‖²`.

* `energy_balance`: for every constant `c`, `d/dt ∫ ‖v - c‖² = -2 ν ∑ᵢ ∫ ‖∂ᵢ v‖²`. The friction term is kept.
* `mean_eq`: the mean does not change. The right side of the balance does not depend on `c`, and
  `∫ ‖v‖² - ∫ ‖v - c‖²` is `2 ⟨mean, c⟩` up to a constant.
* `comes_to_rest`: the balance for `c = m`, Poincaré–Wirtinger (`Poincare.lean`) and Grönwall.

The mathematics is classical. Nothing here says that a solution exists on `[0, T]`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Decay

variable {n : ℕ}

theorem slice_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Space n → ℝ → F} {J : Set ℝ} {t : ℝ}
    (ht : t ∈ J) (h : ∀ x, ContDiffWithinAt ℝ ∞ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t)) :
    ContDiff ℝ ∞ (u · t) :=
  contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ J)
    (g := fun z : Space n × ℝ => u z.1 z.2) (f := fun y : Space n => (y, t)) x (h x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩

/-- The sum of the squares of all partial derivatives, integrated over the unit box. -/
noncomputable def steepness (v : Space n → Space n) : ℝ :=
  ∑ i, ∫ x in box n, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2

/-! ### The energy balance -/

/-- What friction takes away, exactly: `∫ ⟨Δv, v⟩ = -∑ᵢ ∫ ‖∂ᵢ v‖²`. -/
theorem integral_box_viscous_eq {v : Space n → Space n} (hv : ContDiff ℝ 2 v) (hvp : IsOnePeriodic v) :
    ∫ x in box n, inner ℝ (Δ v x) (v x) = -steepness v := by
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
  have hi3 : ∀ i, IntegrableOn (fun x => fderiv ℝ (g i) x (e i) - ‖fderiv ℝ v x (e i)‖ ^ 2) (box n) :=
    fun i => (hi1 i).sub (hi2 i)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => hi3 i, steepness, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_sub (hi1 i) (hi2 i), integral_box_fderiv (hg i) (hgp i) i, zero_sub]

/-- The energy balance at one time, seen by an observer with constant velocity `c`. -/
theorem energy_balance_at {nu : ℝ} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (hv : NSAt nu J v p t) (c : Space n) :
    (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - c) J t) (v x t - c)) =
      -(2 * nu * steepness (v · t)) := by
  have sv := slice_contDiff ht hv.vel
  have sp := slice_contDiff ht hv.pre
  let V : Space n → Space n := (v · t)
  let P : Space n → ℝ := (p · t)
  let d : Space n → Space n := fun x => V x - c
  have sd : ContDiff ℝ ∞ d := sv.sub contDiff_const
  have pd : IsOnePeriodic d := fun x i => congrArg (· - c) (hv.per_v x i)
  have fd : ∀ x, fderiv ℝ d x = fderiv ℝ V x := fun x => fderiv_sub_const c
  have divd : ∀ x, divergence d x = 0 := fun x => by
    rw [divergence, fd]
    exact hv.div_free x
  have lapd : ∀ x, Δ d x = Δ V x := fun x => by
    have h : Δ (fun x => V x - (fun _ => c) x) x = Δ V x - Δ (fun _ : Space n => c) x :=
      ContDiffAt.laplacian_sub (sv.contDiffAt.of_le (by simp)) contDiffAt_const
    simpa [InnerProductSpace.laplacian_const] using h
  have hst : steepness d = steepness V := by simp only [steepness, fd]
  have hpt : ∀ x, 2 * inner ℝ (derivWithin (fun s => v x s - c) J t) (d x) =
      2 * (nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient P x) (d x) - inner ℝ (fderiv ℝ d x (V x)) (d x)) := by
    intro x
    rw [derivWithin_sub_const, eq_sub_of_add_eq (hv.eqn x), lapd, fd]
    simp only [inner_sub_left, real_inner_smul_left, V, P]
  have cd := sd.continuous
  have cL : Continuous fun x => inner ℝ (Δ d x) (d x) := by
    have : Continuous (Δ d) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis d (EuclideanSpace.basisFun (Fin n) ℝ)]
      exact continuous_finsetSum _ fun i _ =>
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space n) (Space n) _).continuous.comp
          (sd.continuous_iteratedFDeriv (by simp))
    exact this.inner cd
  have cP : Continuous fun x => inner ℝ (gradient P x) (d x) :=
    ((InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp (sp.continuous_fderiv (by simp))).inner cd
  have cT : Continuous fun x => inner ℝ (fderiv ℝ d x (V x)) (d x) :=
    ((sd.continuous_fderiv (by simp)).clm_apply sv.continuous).inner cd
  have iL := integral_box_viscous_eq (sd.of_le (by simp)) pd
  have iP := integral_box_pressure (sp.of_le (by simp)) (sd.of_le (by simp)) hv.per_p pd divd
  have iT := integral_box_transport (sv.of_le (by simp)) (sd.of_le (by simp)) hv.per_v pd hv.div_free
  have iN := integrableOn_box (cL.const_mul nu)
  have i1 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient P x) (d x)) (box n) :=
    iN.sub (integrableOn_box cP)
  change (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - c) J t) (d x)) = -(2 * nu * steepness V)
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub i1 (integrableOn_box cT), integral_sub iN (integrableOn_box cP),
    integral_const_mul, iP, iT, iL, hst]
  ring

section Interval

variable {nu T : ℝ} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}

/-- **The energy balance with friction:** `d/dt ∫ ‖v - c‖² = -2 ν ∑ᵢ ∫ ‖∂ᵢ v‖²` on `[0, T]`, for every constant `c`. -/
theorem energy_balance (hT : 0 < T) (h : NSOn nu (Icc 0 T) v p) (c : Space n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ x in box n, ‖v x s - c‖ ^ 2) (-(2 * nu * steepness (v · t))) (Icc 0 T) t := by
  have hd : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => v z.1 z.2 - c) (univ ×ˢ Icc 0 T) :=
    ContDiffOn.sub (fun z hz => (h z.2 hz.2).vel z.1) contDiffOn_const
  rw [← energy_balance_at ht (h t ht) c]
  exact hasDerivWithinAt_energy_Icc (d := fun x s => v x s - c) hT hd ht

private lemma energy_shift {w : Space n → Space n} (hw : Continuous w) (c : Space n) :
    ∫ x in box n, ‖w x - c‖ ^ 2 = (∫ x in box n, ‖w x‖ ^ 2) - 2 * inner ℝ c (∫ x in box n, w x) + ‖c‖ ^ 2 := by
  have h1 : IntegrableOn (fun x => ‖w x‖ ^ 2) (box n) := integrableOn_box (hw.norm.pow 2)
  have h2 : IntegrableOn (fun x => 2 * inner ℝ c (w x)) (box n) :=
    integrableOn_box ((continuous_const.inner hw).const_mul 2)
  have h3 : IntegrableOn (fun x => ‖w x‖ ^ 2 - 2 * inner ℝ c (w x)) (box n) := h1.sub h2
  simp_rw [norm_sub_sq_real, real_inner_comm c]
  rw [integral_add h3 (integrableOn_box continuous_const), integral_sub h1 h2, integral_const_mul,
    integral_inner (integrableOn_box hw), integral_box_const]

/-- **The mean velocity does not change.** -/
theorem mean_eq (hT : 0 < T) (h : NSOn nu (Icc 0 T) v p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in box n, v x t = ∫ x in box n, v x 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hc : ∀ s ∈ Icc 0 T, Continuous (v · s) := fun s hs => (slice_contDiff hs (h s hs).vel).continuous
  have key : ∀ c : Space n, inner ℝ c (∫ x in box n, v x t) = inner ℝ c (∫ x in box n, v x 0) := fun c => by
    have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt
        (fun s => (∫ x in box n, ‖v x s - 0‖ ^ 2) - ∫ x in box n, ‖v x s - c‖ ^ 2) 0 (Icc 0 T) s := fun s hs => by
      have e := (energy_balance hT h 0 hs).sub (energy_balance hT h c hs)
      rw [sub_self] at e
      exact e
    have e := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun s _ => by simp) h0 ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at e
    simp only [energy_shift (hc t ht), energy_shift (hc 0 h0)] at e
    simp only [inner_zero_left, norm_zero] at e
    linarith
  exact ext_inner_left ℝ key

/-- **A flow with friction comes to rest.** For a smooth periodic solution on `[0, T]` without force, in every
dimension, the energy of the deviation from the mean velocity shrinks at least like `exp (-8 π² ν t)`. The mean is
that of the start; it is the same at every time (`mean_eq`). -/
theorem comes_to_rest (hnu : 0 ≤ nu) (hT : 0 < T) (h : NSOn nu (Icc 0 T) v p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in box n, ‖v x t - ∫ y in box n, v y 0‖ ^ 2) ≤
      Real.exp (-(8 * Real.pi ^ 2 * nu * t)) * ∫ x in box n, ‖v x 0 - ∫ y in box n, v y 0‖ ^ 2 := by
  set m := ∫ y in box n, v y 0 with hm
  have hder := fun s hs => energy_balance (t := s) hT h m hs
  have hle : ∀ s ∈ Icc 0 T, -(2 * nu * steepness (v · s)) ≤
      -(8 * Real.pi ^ 2 * nu) * (∫ x in box n, ‖v x s - m‖ ^ 2) + 0 := fun s hs => by
    have hP := poincare_box ((slice_contDiff hs (h s hs).vel).of_le (by simp)) (h s hs).per_v
    rw [mean_eq hT h hs] at hP
    have := mul_le_mul_of_nonneg_left hP hnu
    change _ ≤ nu * steepness (v · s) at this
    linarith
  have hg := le_gronwallBound_of_liminf_deriv_right_le (f := fun s => ∫ x in box n, ‖v x s - m‖ ^ 2)
    (δ := ∫ x in box n, ‖v x 0 - m‖ ^ 2) (K := -(8 * Real.pi ^ 2 * nu)) (ε := 0) (a := 0) (b := T)
    (fun s hs => (hder s hs).continuousWithinAt)
    (fun s hs r hr => ((hder s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)).liminf_right_slope_le hr)
    le_rfl (fun s hs => hle s (Ico_subset_Icc_self hs)) t ht
  rw [gronwallBound_ε0, sub_zero, mul_comm, neg_mul] at hg
  exact hg

end Interval

/-- A solution for all times: the deviation from the mean dies out if there is friction. -/
theorem tendsto_rest {nu : ℝ} (hnu : 0 < nu) {u₀ : Space n → Space n} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) :
    Tendsto (fun t => ∫ x in box n, ‖v x t - ∫ y in box n, u₀ y‖ ^ 2) atTop (𝓝 0) := by
  have hon : NSOn nu (Ici 0) v p := fun t ht =>
    ⟨fun x => by simpa using h.navier_stokes x t ht, fun x => h.div_free x t ht,
      fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩, fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
      h.isOnePeriodic_velocity t ht, h.isOnePeriodic_pressure t ht⟩
  have e : (v · 0) = u₀ := funext h.initial_condition
  rw [← e]
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(8 * Real.pi ^ 2 * nu * t)) *
      ∫ x in box n, ‖v x 0 - ∫ y in box n, v y 0‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 8 * Real.pi ^ 2 * nu * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const
      (∫ x in box n, ‖v x 0 - ∫ y in box n, v y 0‖ ^ 2)
  refine squeeze_zero' (.of_forall fun t => integral_nonneg fun x => by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact comes_to_rest hnu.le ht (hon.mono (uniqueDiffOn_Icc ht) Icc_subset_Ici_self) ⟨ht.le, le_rfl⟩

end LeanBoard.Decay
