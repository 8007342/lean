import Mathlib
import LeanBoard.NS3D.Defs
import LeanBoard.Proofs.PeriodicUniqueness.EnergyEstimate
import LeanBoard.Proofs.PeriodicUniqueness.ZeroIntegral

/-!
# X7, X8 and X9: energy, uniqueness and glueing for solutions on any interval of time

`NSOn nu J v p` says that `(v, p)` is a smooth periodic solution of the unforced equations for the times in `J`. It
covers `[0, T]`, `[0, T)` and shifted intervals at once. The estimate for the difference of two solutions is that of
`Proofs/PeriodicUniqueness`, here at a single time and for any set of times. Two solutions with the same velocity have
pressures that differ by a function of time, so `p x t - p 0 t` is the same for both; with it the solutions glue.
Statements: `LeanBoard/Drafts/NSExtend.lean`; plan: `plan/ns-next.md`, Phase 2.
-/

open MeasureTheory Set Filter Topology InnerProductSpace ClayNavierStokes
open scoped ContDiff Laplacian

namespace LeanBoard.NS3D

variable {n : ℕ}

/-! ### Solutions on a set of times -/

/-- `(v, p)` solves the unforced periodic equations at the time `t`; time derivative and smoothness are within `J`. -/
structure NSAt (nu : ℝ) (J : Set ℝ) (v : Space n → ℝ → Space n) (p : Space n → ℝ → ℝ) (t : ℝ) : Prop where
  eqn : ∀ x, derivWithin (v x ·) J t + fderiv ℝ (v · t) x (v x t) = nu • Δ (v · t) x - gradient (p · t) x
  div_free : ∀ x, divergence (v · t) x = 0
  vel : ∀ x, ContDiffWithinAt ℝ ∞ (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ J) (x, t)
  pre : ∀ x, ContDiffWithinAt ℝ ∞ (fun z : Space n × ℝ => p z.1 z.2) (univ ×ˢ J) (x, t)
  per_v : IsOnePeriodic (v · t)
  per_p : IsOnePeriodic (p · t)

/-- `(v, p)` is a smooth periodic solution of the unforced equations for the times in `J`. -/
def NSOn (nu : ℝ) (J : Set ℝ) (v : Space n → ℝ → Space n) (p : Space n → ℝ → ℝ) : Prop :=
  ∀ t ∈ J, NSAt nu J v p t

theorem LocalNavierStokesPeriodic.nsOn {nu T : ℝ} {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (h : LocalNavierStokesPeriodic nu T u₀ v p) :
    NSOn nu (Icc 0 T) v p := fun t ht =>
  ⟨fun x => h.navier_stokes x t ht, fun x => h.div_free x t ht, fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
    fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩, h.isOnePeriodic_velocity t ht, h.isOnePeriodic_pressure t ht⟩

theorem HalfOpenNavierStokesPeriodic.nsOn {nu T : ℝ} {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (h : HalfOpenNavierStokesPeriodic nu T u₀ v p) :
    NSOn nu (Ico 0 T) v p := fun t ht =>
  ⟨fun x => h.navier_stokes x t ht, fun x => h.div_free x t ht, fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
    fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩, h.isOnePeriodic_velocity t ht, h.isOnePeriodic_pressure t ht⟩

theorem NSOn.toLocal {nu T : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (h : NSOn nu (Icc 0 T) v p) (h0 : ∀ x, v x 0 = u₀ x) : LocalNavierStokesPeriodic nu T u₀ v p :=
  ⟨fun x t ht => (h t ht).eqn x, fun x t ht => (h t ht).div_free x, h0, fun z hz => (h z.2 hz.2).vel z.1,
    fun z hz => (h z.2 hz.2).pre z.1, fun t ht => (h t ht).per_v, fun t ht => (h t ht).per_p⟩

theorem NSOn.toHalfOpen {nu T : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (h : NSOn nu (Ico 0 T) v p) (h0 : ∀ x, v x 0 = u₀ x) : HalfOpenNavierStokesPeriodic nu T u₀ v p :=
  ⟨fun x t ht => (h t ht).eqn x, fun x t ht => (h t ht).div_free x, h0, fun z hz => (h z.2 hz.2).vel z.1,
    fun z hz => (h z.2 hz.2).pre z.1, fun t ht => (h t ht).per_v, fun t ht => (h t ht).per_p⟩

section Slices

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Space n → ℝ → F} {J : Set ℝ}

private theorem slice_smooth {t : ℝ} (ht : t ∈ J)
    (h : ∀ x, ContDiffWithinAt ℝ ∞ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t)) : ContDiff ℝ ∞ (u · t) :=
  contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ J)
    (g := fun z : Space n × ℝ => u z.1 z.2) (f := fun y : Space n => (y, t)) x (h x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩

private theorem hasDeriv_time {t : ℝ} (ht : t ∈ J) {x : Space n}
    (h : ContDiffWithinAt ℝ ∞ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t)) :
    HasDerivWithinAt (u x ·) (fderivWithin ℝ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t) (0, 1)) J t := by
  have h1 : HasDerivWithinAt (fun s : ℝ => ((x, s) : Space n × ℝ)) (0, 1) J t :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  exact (h.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t h1
    fun s hs => ⟨mem_univ _, hs⟩

private theorem hasFDeriv_space {t : ℝ} (ht : t ∈ J) {x : Space n}
    (h : ContDiffWithinAt ℝ ∞ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t)) :
    HasFDerivAt (u · t)
      ((fderivWithin ℝ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t)).comp (.inl ℝ (Space n) ℝ)) x := by
  have h1 : HasFDerivWithinAt (fun y : Space n => ((y, t) : Space n × ℝ)) (.inl ℝ (Space n) ℝ) univ x :=
    (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt
  exact hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.comp (t := univ ×ˢ J)
    (g := fun z : Space n × ℝ => u z.1 z.2) (f := fun y : Space n => (y, t)) x
    (h.differentiableWithinAt (by simp)).hasFDerivWithinAt h1 fun y _ => ⟨mem_univ _, ht⟩)

end Slices

/-- A solution stays a solution when the clock is moved. -/
theorem NSOn.shift {nu c : ℝ} {J K : Set ℝ} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} (h : NSOn nu J v p)
    (hK : UniqueDiffOn ℝ K) (hm : ∀ t ∈ K, c + t ∈ J) :
    NSOn nu K (fun x t => v x (c + t)) fun x t => p x (c + t) := fun t ht => by
  have H := h _ (hm t ht)
  have hsm : ContDiff ℝ ∞ fun z : Space n × ℝ => ((z.1, c + z.2) : Space n × ℝ) := by fun_prop
  have hmt : MapsTo (fun z : Space n × ℝ => ((z.1, c + z.2) : Space n × ℝ)) (univ ×ˢ K) (univ ×ˢ J) :=
    fun z hz => ⟨mem_univ _, hm _ hz.2⟩
  refine ⟨fun x => ?_, H.div_free,
    fun x => ContDiffWithinAt.comp (g := fun z : Space n × ℝ => v z.1 z.2) (x, t) (H.vel x)
      hsm.contDiffWithinAt hmt,
    fun x => ContDiffWithinAt.comp (g := fun z : Space n × ℝ => p z.1 z.2) (x, t) (H.pre x)
      hsm.contDiffWithinAt hmt, H.per_v, H.per_p⟩
  have hd := (hasDeriv_time (hm t ht) (H.vel x)).differentiableWithinAt.hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun s => c + s) 1 K t := (hasDerivWithinAt_id t K).const_add c
  have h2 := hd.scomp t h1 hm
  rw [one_smul] at h2
  have h3 : derivWithin (fun s => v x (c + s)) K t = derivWithin (v x ·) J (c + t) := h2.derivWithin (hK t ht)
  rw [h3]
  exact H.eqn x

theorem NSOn.mono {nu : ℝ} {J K : Set ℝ} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} (h : NSOn nu J v p)
    (hK : UniqueDiffOn ℝ K) (hKJ : K ⊆ J) : NSOn nu K v p := by
  simpa using h.shift (c := 0) hK fun t ht => by simpa using hKJ ht

/-- Being a solution at the time `t` depends only on what happens near `t`. -/
theorem NSAt.congr {nu t : ℝ} {J K U : Set ℝ} {v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ}
    (h : NSAt nu J v p t) (hU : IsOpen U) (htU : t ∈ U) (htJ : t ∈ J) (hJK : ∀ s ∈ U, s ∈ J ↔ s ∈ K)
    (hvw : ∀ s ∈ U, s ∈ J → ∀ x, w x s = v x s) (hpq : ∀ s ∈ U, s ∈ J → ∀ x, q x s = p x s) : NSAt nu K w q t := by
  have ev : (w · t) = (v · t) := funext (hvw t htU htJ)
  have ep : (q · t) = (p · t) := funext (hpq t htU htJ)
  have hset : J =ᶠ[𝓝 t] K := by
    filter_upwards [hU.mem_nhds htU] with s hs
    exact hJK s hs
  have hn : ∀ x : Space n, ∀ᶠ z in 𝓝[univ ×ˢ K] (x, t), z.2 ∈ U ∧ z.2 ∈ J := fun x => by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hU.preimage continuous_snd).mem_nhds (show (x, t).2 ∈ U from htU))] with z h1 h2
    exact ⟨h2, (hJK _ h2).2 h1.2⟩
  have hmem : ∀ x : Space n, (univ ×ˢ J : Set (Space n × ℝ)) ∈ 𝓝[univ ×ˢ K] (x, t) := fun x => by
    filter_upwards [hn x] with z hz
    exact ⟨mem_univ _, hz.2⟩
  refine ⟨fun x => ?_, fun x => by rw [ev]; exact h.div_free x, fun x => ?_, fun x => ?_, by rw [ev]; exact h.per_v,
    by rw [ep]; exact h.per_p⟩
  · have e : derivWithin (w x ·) K t = derivWithin (v x ·) J t := by
      rw [derivWithin_congr_set hset]
      refine Filter.EventuallyEq.derivWithin_eq ?_ (hvw t htU htJ x)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU)] with s h1 h2
      exact hvw s h2 ((hJK s h2).2 h1) x
    rw [e, ev, ep, hvw t htU htJ x]
    exact h.eqn x
  · refine ((h.vel x).mono_of_mem_nhdsWithin (hmem x)).congr_of_eventuallyEq ?_ (hvw t htU htJ x)
    filter_upwards [hn x] with z hz
    exact hvw _ hz.1 hz.2 _
  · refine ((h.pre x).mono_of_mem_nhdsWithin (hmem x)).congr_of_eventuallyEq ?_ (hpq t htU htJ x)
    filter_upwards [hn x] with z hz
    exact hpq _ hz.1 hz.2 _

/-! ### The energy of a difference -/

/-- The estimate for the difference of two solutions at one time: `d/dt ∫ |v - w|² ≤ 2 M ∫ |v - w|²`, where `M` bounds
the gradient of `w`. -/
theorem energy_deriv_le_at {nu : ℝ} (hnu : 0 ≤ nu) {J : Set ℝ} {t M : ℝ} (hu : UniqueDiffWithinAt ℝ J t) (ht : t ∈ J)
    {v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ} (hv : NSAt nu J v p t) (hw : NSAt nu J w q t)
    (hM : ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ M) :
    (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - w x s) J t) (v x t - w x t)) ≤
      2 * M * ∫ x in box n, ‖v x t - w x t‖ ^ 2 := by
  have sv := slice_smooth ht hv.vel
  have sw := slice_smooth ht hw.vel
  have sp := slice_smooth ht hv.pre
  have sq := slice_smooth ht hw.pre
  let V : Space n → Space n := (v · t)
  let W : Space n → Space n := (w · t)
  let d : Space n → Space n := fun x => V x - W x
  let r : Space n → ℝ := fun x => p x t - q x t
  have sd : ContDiff ℝ ∞ d := sv.sub sw
  have sr : ContDiff ℝ ∞ r := sp.sub sq
  have dV : ∀ x, DifferentiableAt ℝ V x := fun x => sv.differentiable (by simp) x
  have dW : ∀ x, DifferentiableAt ℝ W x := fun x => sw.differentiable (by simp) x
  have pd : IsOnePeriodic d := fun x i => congrArg₂ (· - ·) (hv.per_v x i) (hw.per_v x i)
  have pr : IsOnePeriodic r := fun x i => congrArg₂ (· - ·) (hv.per_p x i) (hw.per_p x i)
  have fd : ∀ x, fderiv ℝ d x = fderiv ℝ V x - fderiv ℝ W x := fun x => fderiv_fun_sub (dV x) (dW x)
  have divd : ∀ x, divergence d x = 0 := by
    intro x
    have h1 := hv.div_free x
    have h2 := hw.div_free x
    change divergence V x = 0 at h1
    change divergence W x = 0 at h2
    rw [divergence_eq_sum] at h1 h2 ⊢
    simp [fd, Finset.sum_sub_distrib, h1, h2]
  have lapd : ∀ x, Δ d x = Δ V x - Δ W x := fun x =>
    ContDiffAt.laplacian_sub (sv.contDiffAt.of_le (by simp)) (sw.contDiffAt.of_le (by simp))
  have gradr : ∀ x, gradient r x = gradient (p · t) x - gradient (q · t) x := by
    intro x
    simp only [gradient, r]
    rw [fderiv_fun_sub (sp.differentiable (by simp) x) (sq.differentiable (by simp) x), map_sub]
  have hpt : ∀ x, inner ℝ (derivWithin (fun s => v x s - w x s) J t) (d x) =
      nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient r x) (d x) - inner ℝ (fderiv ℝ d x (V x)) (d x)
        - inner ℝ (fderiv ℝ W x (d x)) (d x) := by
    intro x
    have e1 : derivWithin (fun s => v x s - w x s) J t = derivWithin (v x ·) J t - derivWithin (w x ·) J t :=
      ((hasDeriv_time ht (hv.vel x)).differentiableWithinAt.hasDerivWithinAt.sub
        (hasDeriv_time ht (hw.vel x)).differentiableWithinAt.hasDerivWithinAt).derivWithin hu
    have e2 := eq_sub_of_add_eq (hv.eqn x)
    have e3 := eq_sub_of_add_eq (hw.eqn x)
    have e4 : derivWithin (fun s => v x s - w x s) J t =
        nu • Δ d x - gradient r x - fderiv ℝ d x (V x) - fderiv ℝ W x (d x) := by
      rw [e1, e2, e3, lapd, gradr, fd]
      have hs : ∀ (A B : Space n →L[ℝ] Space n) y, (A - B) y = A y - B y := fun _ _ _ => rfl
      simp only [d, V, W, map_sub, hs, smul_sub]
      abel
    rw [e4]
    simp only [inner_sub_left, real_inner_smul_left]
  have cd := sd.continuous
  have cL : Continuous fun x => inner ℝ (Δ d x) (d x) := by
    have : Continuous (Δ d) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis d (EuclideanSpace.basisFun (Fin n) ℝ)]
      exact continuous_finsetSum _ fun i _ =>
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space n) (Space n) _).continuous.comp
          (sd.continuous_iteratedFDeriv (by simp))
    exact this.inner cd
  have cP : Continuous fun x => inner ℝ (gradient r x) (d x) :=
    ((InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
      (sr.continuous_fderiv (by simp))).inner cd
  have cT : Continuous fun x => inner ℝ (fderiv ℝ d x (V x)) (d x) :=
    ((sd.continuous_fderiv (by simp)).clm_apply sv.continuous).inner cd
  have cW : Continuous fun x => inner ℝ (fderiv ℝ W x (d x)) (d x) :=
    ((sw.continuous_fderiv (by simp)).clm_apply cd).inner cd
  have iL := integral_box_viscous (sd.of_le (by simp)) pd
  have iP := integral_box_pressure (sr.of_le (by simp)) (sd.of_le (by simp)) pr pd divd
  have iT := integral_box_transport (sv.of_le (by simp)) (sd.of_le (by simp)) hv.per_v pd hv.div_free
  have iW : -(∫ x in box n, inner ℝ (fderiv ℝ W x (d x)) (d x)) ≤ M * ∫ x in box n, ‖d x‖ ^ 2 := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (integrableOn_box cW.neg) (integrableOn_box (by fun_prop)) fun x => ?_
    calc -inner ℝ (fderiv ℝ W x (d x)) (d x) ≤ ‖fderiv ℝ W x (d x)‖ * ‖d x‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (M * ‖d x‖) * ‖d x‖ := by
          gcongr
          exact (fderiv ℝ W x).le_of_opNorm_le (hM x) _
      _ = M * ‖d x‖ ^ 2 := by ring
  change (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - w x s) J t) (d x)) ≤
    2 * M * ∫ x in box n, ‖d x‖ ^ 2
  simp_rw [hpt]
  have iN := integrableOn_box (cL.const_mul nu)
  have i1 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient r x) (d x)) (box n) :=
    iN.sub (integrableOn_box cP)
  have i2 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient r x) (d x)
      - inner ℝ (fderiv ℝ d x (V x)) (d x)) (box n) := i1.sub (integrableOn_box cT)
  rw [integral_const_mul, integral_sub i2 (integrableOn_box cW), integral_sub i1 (integrableOn_box cT),
    integral_sub iN (integrableOn_box cP), integral_const_mul, iP, iT]
  nlinarith [mul_nonneg hnu (neg_nonneg.2 iL)]

/-- The energy on `[0, T]` may be differentiated under the integral. -/
theorem hasDerivWithinAt_energy_Icc {T : ℝ} (hT : 0 < T) {d : Space n → ℝ → Space n}
    (hd : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => d z.1 z.2) (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ x in box n, ‖d x s‖ ^ 2)
      (∫ x in box n, 2 * inner ℝ (derivWithin (d x ·) (Icc 0 T) t) (d x t)) (Icc 0 T) t := by
  let D : Space n × ℝ → Space n := fun z =>
    fderivWithin ℝ (fun z : Space n × ℝ => d z.1 z.2) (univ ×ˢ Icc 0 T) z (0, 1)
  let G : Space n × ℝ → ℝ := fun z => 2 * inner ℝ (D z) (d z.1 z.2)
  have hD : ContinuousOn D (univ ×ˢ Icc 0 T) :=
    (hd.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (by simp)).clm_apply
      continuousOn_const
  have hG : ContinuousOn G (univ ×ˢ Icc 0 T) := continuousOn_const.mul (hD.inner hd.continuousOn)
  have htime : ∀ x, ∀ s ∈ Icc 0 T, HasDerivWithinAt (d x ·) (D (x, s)) (Icc 0 T) s := fun x s hs =>
    hasDeriv_time hs (hd (x, s) ⟨mem_univ _, hs⟩)
  have hder : ∀ x, ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r => ‖d x r‖ ^ 2) (G (x, s)) (Icc 0 T) s := by
    intro x s hs
    have h := (htime x s hs).norm_sq
    rwa [real_inner_comm] at h
  have hdw : ∀ x, derivWithin (d x ·) (Icc 0 T) t = D (x, t) := fun x =>
    (htime x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hsq : ∀ s ∈ Icc 0 T, Continuous fun x => ‖d x s‖ ^ 2 := fun s hs =>
    (slice_smooth hs fun x => hd (x, s) ⟨mem_univ _, hs⟩).continuous.norm.pow 2
  obtain ⟨C, hC⟩ := (isCompact_cube.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG.mono (prod_mono (subset_univ (cube n)) subset_rfl))
  simp_rw [hdw]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hev : ∀ᶠ s in nhdsWithin t (Icc 0 T \ {t}), s ∈ Icc 0 T ∧ s ≠ t := by
    filter_upwards [self_mem_nhdsWithin] with s h1
    exact ⟨h1.1, h1.2⟩
  have main : Tendsto (fun s => ∫ x in box n, slope (fun r => ‖d x r‖ ^ 2) t s)
      (nhdsWithin t (Icc 0 T \ {t})) (nhds (∫ x in box n, G (x, t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_box continuous_const) ?_
    · filter_upwards [hev] with s hs
      simp_rw [slope_def_field]
      exact (((hsq s hs.1).sub (hsq t ht)).div_const _).aestronglyMeasurable
    · filter_upwards [hev] with s hs
      refine (ae_restrict_iff' measurableSet_box).2 (.of_forall fun x hx => ?_)
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 T)
        (f := fun r => ‖d x r‖ ^ 2) (f' := fun r => G (x, r)) (fun r hr => hder x r hr)
        (fun r hr => hC (x, r) ⟨box_subset_cube hx, hr⟩) (convex_Icc _ _) ht hs.1
      rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs.2))]
      exact hm
    · exact .of_forall fun x => hasDerivWithinAt_iff_tendsto_slope.1 (hder x t ht)
  refine main.congr' ?_
  filter_upwards [hev] with s hs
  simp_rw [slope_def_field]
  rw [integral_div, integral_sub (integrableOn_box (hsq s hs.1)) (integrableOn_box (hsq t ht))]

/-- On `[0, T]` the gradient of a smooth periodic field is bounded. -/
theorem exists_fderiv_bound_Icc {T : ℝ} (hT : 0 < T) {v : Space n → ℝ → Space n}
    (hv : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T))
    (hvp : ∀ t ∈ Icc 0 T, IsOnePeriodic (v · t)) : ∃ M, ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v · t) x‖ ≤ M := by
  have hc : ContinuousOn (fun z => (fderivWithin ℝ (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) z).comp
      (.inl ℝ (Space n) ℝ)) (cube n ×ˢ Icc 0 T) :=
    ((hv.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (by simp)).mono
      (prod_mono (subset_univ _) subset_rfl)).clm_comp continuousOn_const
  obtain ⟨M, hM⟩ := (isCompact_cube.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨M, fun t ht x => ?_⟩
  obtain ⟨m, hm⟩ := exists_add_int_mem_box x
  rw [← (hvp t ht).fderiv.add_int m x, (hasFDeriv_space ht (hv (_, t) ⟨mem_univ _, ht⟩)).fderiv]
  exact hM (_, t) ⟨box_subset_cube hm, ht⟩

/-- On `[0, T]` the squared gradient of a smooth periodic field, integrated over the box, is bounded. -/
theorem exists_enstrophy_bound_Icc {T : ℝ} (hT : 0 < T) {v : Space n → ℝ → Space n}
    (hv : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T))
    (hvp : ∀ t ∈ Icc 0 T, IsOnePeriodic (v · t)) :
    ∃ E, ∀ t ∈ Icc 0 T, (∫ x in box n, ‖fderiv ℝ (v · t) x‖ ^ 2) ≤ E := by
  obtain ⟨M, hM⟩ := exists_fderiv_bound_Icc hT hv hvp
  refine ⟨∫ x in box n, M ^ 2, fun t ht => ?_⟩
  have hc : Continuous (fderiv ℝ (v · t)) :=
    (slice_smooth ht fun x => hv (x, t) ⟨mem_univ _, ht⟩).continuous_fderiv (by simp)
  exact integral_mono (integrableOn_box (hc.norm.pow 2)) (integrableOn_box continuous_const) fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (hM t ht x) 2

/-- The zero flow is a solution. -/
theorem nsOn_zero (nu : ℝ) (J : Set ℝ) : NSOn nu J (fun _ _ => (0 : Space n)) fun _ _ => (0 : ℝ) := fun t _ =>
  ⟨fun x => by simp [gradient, InnerProductSpace.laplacian_const], fun x => by simp [divergence],
    fun x => contDiffWithinAt_const, fun x => contDiffWithinAt_const, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The energy of a solution on `[0, T]` does not grow above its start. -/
theorem NSOn.energy_le {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (h : NSOn nu (Icc 0 T) v p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in box n, ‖v x t‖ ^ 2) ≤ ∫ x in box n, ‖v x 0‖ ^ 2 := by
  have hd : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) := fun z hz => (h z.2 hz.2).vel z.1
  have hder := fun s hs => hasDerivWithinAt_energy_Icc (t := s) hT hd hs
  have hanti : AntitoneOn (fun s => ∫ x in box n, ‖v x s‖ ^ 2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (fun s hs => (hder s hs).continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    have hs' := interior_subset hs
    have := energy_deriv_le_at (M := 0) hnu (uniqueDiffOn_Icc hT s hs') hs' (h s hs') (nsOn_zero nu _ s hs')
      fun x => by simp
    simpa using this
  exact hanti ⟨le_rfl, hT.le⟩ ht ht.1

/-- **Uniqueness on `[0, T]`.** -/
theorem NSOn.unique {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ}
    (hv : NSOn nu (Icc 0 T) v p) (hw : NSOn nu (Icc 0 T) w q) (h0 : ∀ x, v x 0 = w x 0) :
    ∀ t ∈ Icc 0 T, ∀ x, v x t = w x t := by
  intro t ht x
  have sw : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => w z.1 z.2) (univ ×ˢ Icc 0 T) := fun z hz => (hw z.2 hz.2).vel z.1
  have sv : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) := fun z hz => (hv z.2 hz.2).vel z.1
  obtain ⟨M, hM⟩ := exists_fderiv_bound_Icc hT sw fun s hs => (hw s hs).per_v
  have hder := fun s hs => hasDerivWithinAt_energy_Icc (t := s) (d := fun x s => v x s - w x s) hT (sv.sub sw) hs
  have hle := fun s (hs : s ∈ Icc 0 T) =>
    energy_deriv_le_at hnu (uniqueDiffOn_Icc hT s hs) hs (hv s hs) (hw s hs) (hM s hs)
  have hE0 : (∫ x in box n, ‖v x 0 - w x 0‖ ^ 2) = 0 := by simp [h0]
  have hg := le_gronwallBound_of_liminf_deriv_right_le (f := fun s => ∫ x in box n, ‖v x s - w x s‖ ^ 2)
    (δ := 0) (K := 2 * M) (ε := 0) (a := 0) (b := T) (fun s hs => (hder s hs).continuousWithinAt)
    (fun s hs r hr => ((hder s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)).liminf_right_slope_le hr)
    hE0.le (fun s hs => by simpa using hle s (Ico_subset_Icc_self hs)) t ht
  have hz : gronwallBound 0 (2 * M) 0 (t - 0) = 0 := by simp [gronwallBound_ε0]
  have hE : (∫ x in box n, ‖v x t - w x t‖ ^ 2) = 0 :=
    le_antisymm (hg.trans hz.le) (integral_nonneg fun x => by positivity)
  have hc : Continuous fun x => v x t - w x t :=
    (slice_smooth ht (hv t ht).vel).continuous.sub (slice_smooth ht (hw t ht).vel).continuous
  exact sub_eq_zero.1 (eq_zero_of_integral_box hc
    (fun y i => congrArg₂ (· - ·) ((hv t ht).per_v y i) ((hw t ht).per_v y i)) hE x)

/-! ### Pressure and glueing -/

/-- Subtracting the value of the pressure at the origin changes nothing in the equations. -/
theorem NSOn.normalize {nu : ℝ} {J : Set ℝ} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} (h : NSOn nu J v p) :
    NSOn nu J v fun x t => p x t - p 0 t := fun t ht => by
  have H := h t ht
  refine ⟨fun x => ?_, H.div_free, H.vel, fun x => (H.pre x).sub ?_, H.per_v, fun x i => ?_⟩
  · have e : gradient (fun y => p y t - p 0 t) x = gradient (p · t) x := by simp only [gradient, fderiv_sub_const]
    rw [e]
    exact H.eqn x
  · exact ContDiffWithinAt.comp (t := univ ×ˢ J) (g := fun z : Space n × ℝ => p z.1 z.2)
      (f := fun z : Space n × ℝ => ((0 : Space n), z.2)) (x, t) (H.pre 0)
      (contDiff_const.prodMk contDiff_snd).contDiffWithinAt fun z hz => ⟨mem_univ _, hz.2⟩
  · have := H.per_p x i
    simp only at this ⊢
    rw [this]

/-- Two solutions with the same velocity have the same normalized pressure. -/
theorem NSOn.pressure_eq {nu : ℝ} {J : Set ℝ} {v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ}
    (hv : NSOn nu J v p) (hw : NSOn nu J w q) (he : ∀ t ∈ J, ∀ x, v x t = w x t) {t : ℝ} (ht : t ∈ J) (x : Space n) :
    p x t - p 0 t = q x t - q 0 t := by
  have sp := (slice_smooth ht (hv t ht).pre).differentiable (by simp)
  have sq := (slice_smooth ht (hw t ht).pre).differentiable (by simp)
  have ev : (v · t) = (w · t) := funext (he t ht)
  have hg : ∀ y, fderiv ℝ (fun y => p y t - q y t) y = 0 := fun y => by
    have h1 := (hv t ht).eqn y
    have h2 := (hw t ht).eqn y
    rw [derivWithin_congr (fun s hs => he s hs y) (he t ht y), ev, he t ht y, h2] at h1
    have h3 : gradient (p · t) y = gradient (q · t) y := (sub_right_injective h1).symm
    rw [fderiv_fun_sub (sp y) (sq y), sub_eq_zero]
    exact (InnerProductSpace.toDual ℝ (Space n)).symm.injective h3
  have h4 : p x t - q x t = p 0 t - q 0 t := is_const_of_fderiv_eq_zero (sp.sub sq) hg x 0
  linarith

/-- Two solutions that agree on `[t₀, T)` glue. -/
theorem NSOn.glue {nu t₀ T S : ℝ} (ht₀ : 0 ≤ t₀) (h₀T : t₀ < T) (hTS : T < S) {v w : Space n → ℝ → Space n}
    {p q : Space n → ℝ → ℝ} (hv : NSOn nu (Ico 0 T) v p) (hw : NSOn nu (Icc t₀ S) w q)
    (he : ∀ t ∈ Ico t₀ T, ∀ x, v x t = w x t) :
    ∃ v' p', NSOn nu (Icc 0 S) v' p' ∧ ∀ x, ∀ t ∈ Ico (0 : ℝ) T, v' x t = v x t := by
  have hI : UniqueDiffOn ℝ (Ico t₀ T) := uniqueDiffOn_Ico t₀ T
  have hp := fun t (ht : t ∈ Ico t₀ T) x => (hv.mono hI (Ico_subset_Ico_left ht₀)).pressure_eq
    (hw.mono hI fun s hs => ⟨hs.1, hs.2.le.trans hTS.le⟩) he ht x
  refine ⟨fun x t => if t < T then v x t else w x t,
    fun x t => if t < T then p x t - p 0 t else q x t - q 0 t, fun t ht => ?_, fun x t ht => if_pos ht.2⟩
  rcases lt_or_ge t T with hlt | hge
  · refine (hv.normalize t ⟨ht.1, hlt⟩).congr isOpen_Iio hlt ⟨ht.1, hlt⟩ (fun s hs => ?_) (fun s hs _ x => if_pos hs)
      fun s hs _ x => if_pos hs
    exact ⟨fun h => ⟨h.1, h.2.le.trans hTS.le⟩, fun h => ⟨h.1, hs⟩⟩
  · have ht' : t ∈ Icc t₀ S := ⟨h₀T.le.trans hge, ht.2⟩
    refine (hw.normalize t ht').congr isOpen_Ioi (h₀T.trans_le hge) ht' (fun s hs => ?_) (fun s hs _ x => ?_)
      fun s hs _ x => ?_
    · exact ⟨fun h => ⟨ht₀.trans h.1, h.2⟩, fun h => ⟨(le_of_lt hs : t₀ ≤ s), h.2⟩⟩
    · rcases lt_or_ge s T with h | h
      · rw [if_pos h]
        exact he s ⟨le_of_lt hs, h⟩ x
      · exact if_neg h.not_gt
    · rcases lt_or_ge s T with h | h
      · rw [if_pos h]
        exact hp s ⟨le_of_lt hs, h⟩ x
      · exact if_neg h.not_gt

/-! ### The statements -/

/-- **X7:** the energy of a smooth periodic solution on `[0, T)` never exceeds that of the start. -/
theorem halfOpen_energy_le {nu T : ℝ} (hnu : 0 ≤ nu)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {v : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3} {p : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hsol : HalfOpenNavierStokesPeriodic nu T u₀ v p) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖v x t‖ ^ 2) ≤
      ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2 := by
  have e : (v · 0) = u₀ := funext hsol.initial_condition
  rw [← e]
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
  · exact (hsol.nsOn.mono (uniqueDiffOn_Icc h) (Icc_subset_Ico_right ht.2)).energy_le hnu h ⟨h.le, le_rfl⟩

/-- **X8:** two smooth periodic solutions on `[0, T]` with the same start have the same velocity. -/
theorem local_uniqueness {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {v w : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3} {p q : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hv : LocalNavierStokesPeriodic nu T u₀ v p) (hw : LocalNavierStokesPeriodic nu T u₀ w q) :
    ∀ t ∈ Icc 0 T, ∀ x, v x t = w x t :=
  hv.nsOn.unique hnu hT hw.nsOn fun x => (hv.initial_condition x).trans (hw.initial_condition x).symm

/-- **X9:** a solution on `[0, T)` and a solution on `[0, τ]` that starts from it at the time `t₀`, with
`t₀ < T < t₀ + τ`, together give a solution on `[0, t₀ + τ]`. -/
theorem glue_restart {nu T t₀ τ : ℝ} (hnu : 0 ≤ nu) (ht₀ : t₀ ∈ Ico 0 T) (hτ : T < t₀ + τ)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {v w : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3} {p q : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hv : HalfOpenNavierStokesPeriodic nu T u₀ v p) (hw : LocalNavierStokesPeriodic nu τ (v · t₀) w q) :
    ∃ v' p', LocalNavierStokesPeriodic nu (t₀ + τ) u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico (0 : ℝ) T, v' x t = v x t := by
  have hT : 0 < T := ht₀.1.trans_lt ht₀.2
  -- the new solution on the old clock
  have hw' : NSOn nu (Icc t₀ (t₀ + τ)) (fun x t => w x (-t₀ + t)) fun x t => q x (-t₀ + t) :=
    hw.nsOn.shift (uniqueDiffOn_Icc (ht₀.2.trans hτ)) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : ∀ t ∈ Ico t₀ T, ∀ x, v x t = w x (-t₀ + t) := fun t ht x => by
    obtain ⟨b, hb1, hb2⟩ := exists_between ht.2
    have hb : 0 < b - t₀ := by linarith [ht.1]
    have h1 : NSOn nu (Icc 0 (b - t₀)) (fun x s => v x (t₀ + s)) fun x s => p x (t₀ + s) :=
      hv.nsOn.shift (uniqueDiffOn_Icc hb) fun s hs => ⟨by linarith [hs.1, ht₀.1], by linarith [hs.2]⟩
    have h2 : NSOn nu (Icc 0 (b - t₀)) w q :=
      hw.nsOn.mono (uniqueDiffOn_Icc hb) (Icc_subset_Icc_right (by linarith))
    have h3 := h1.unique hnu hb h2 (fun y => by simp [hw.initial_condition]) (-t₀ + t)
      ⟨by linarith [ht.1], by linarith⟩ x
    simpa using h3
  obtain ⟨v', p', h1, h2⟩ := hv.nsOn.glue ht₀.1 ht₀.2 hτ hw' he
  exact ⟨v', p', h1.toLocal fun x => (h2 x 0 ⟨le_rfl, hT⟩).trans (hv.initial_condition x), h2⟩

end LeanBoard.NS3D
