import LeanBoard.Proofs.Enstrophy
import LeanBoard.PlaneSpin.Test

/-!
# Row M: in the plane without friction (`ν = 0`), the total squared spin is conserved

For every smooth periodic 2D Euler solution without outside force,
`∫_{box 2} ω(x, t)² dx = ∫_{box 2} ω(x, 0)² dx` for all `t ≥ 0`.
Reuses the exact `d x r := ω(x, r) • e₀` construction from `LeanBoard/Proofs/Enstrophy.lean`:
when `ν = 0`, the viscous term vanishes and the transport term vanishes by
`integral_box_transport`, so the time derivative of the enstrophy is identically `0`.
-/

open MeasureTheory Set ContDiff InnerProductSpace ClayNavierStokes
open scoped Laplacian

namespace LeanBoard.PlaneSpin

/-- At `ν = 0`, the time derivative of the 2D enstrophy is identically zero. -/
theorem euler_enstrophy_deriv_zero {u₀ : Space 2 → Space 2}
    {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in box 2, 2 * inner ℝ
      (derivWithin (fun s => vorticity (v · s) x • (EuclideanSpace.single 0 1 : Space 2)) (Ici 0) t)
      (vorticity (v · t) x • (EuclideanSpace.single 0 1 : Space 2)) = 0 := by
  let e : Space 2 := EuclideanSpace.single 0 1
  let w : Space 2 → ℝ := vorticity (v · t)
  let W : Space 2 → Space 2 := fun x => w x • e
  have sv : ContDiff ℝ ∞ (v · t) := contDiff_slice hv.velocity_smooth ht
  have hj := contDiffOn_vorticity hv.velocity_smooth
  have sw : ContDiff ℝ ∞ w := contDiff_slice hj ht
  have sW : ContDiff ℝ ∞ W := sw.smul contDiff_const
  have pv := hv.isOnePeriodic_velocity t ht
  have pW : IsOnePeriodic W := fun x i => congrArg (· • e) (pv.vorticity x i)
  have hfd : ∀ x y, fderiv ℝ W x y = fderiv ℝ w x y • e := fun x y => by
    rw [((sw.differentiable (by simp) x).hasFDerivAt.smul_const e).fderiv]
    simp
  have hdt : ∀ x, derivWithin (fun s => vorticity (v · s) x • e) (Ici 0) t =
      -fderiv ℝ W x (v x t) := by
    intro x
    have h := (hasDerivWithinAt_time hj x ht).differentiableWithinAt.hasDerivWithinAt
    rw [(h.smul_const e).derivWithin (uniqueDiffOn_Ici 0 t ht), hfd, ← neg_smul]
    exact congrArg (· • e) (by linarith [vorticity_equation hv ht x])
  have iT := integral_box_transport (sv.of_le (by simp)) (sW.of_le (by simp)) pv pW
    fun x => hv.div_free x t ht
  have hpt : ∀ x, 2 * inner ℝ (derivWithin (fun s => vorticity (v · s) x • e) (Ici 0) t) (W x) =
      -(2 * inner ℝ (fderiv ℝ W x (v x t)) (W x)) := by
    intro x
    rw [hdt, inner_neg_left]
    ring
  change ∫ x in box 2, 2 * inner ℝ (derivWithin (fun s => vorticity (v · s) x • e) (Ici 0) t) (W x) = 0
  simp_rw [hpt]
  rw [integral_neg, integral_const_mul, iT, mul_zero, neg_zero]

/-- **Row M:** In the plane without friction (`ν = 0`) and without outside force, the total
squared vorticity over one periodic box is conserved for all `t ≥ 0`. -/
theorem plane_euler_enstrophy_conserved {u₀ : Space 2 → Space 2}
    {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, vorticity (v · t) x ^ 2 =
      ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, vorticity u₀ x ^ 2 := by
  let d : Space 2 → ℝ → Space 2 := fun x r => vorticity (v · r) x • EuclideanSpace.single 0 1
  have hd : ContDiffOn ℝ ∞ (↿d) (univ ×ˢ Ici 0) :=
    (contDiffOn_vorticity hv.velocity_smooth).smul contDiffOn_const
  have hE := fun r (hr : r ∈ Ici (0 : ℝ)) => hasDerivWithinAt_energy hd hr
  have hconst : ∀ r ∈ Ici (0 : ℝ),
      (∫ x in box 2, ‖d x r‖ ^ 2) = ∫ x in box 2, ‖d x 0‖ ^ 2 := by
    have hat : ∀ r ∈ interior (Ici (0 : ℝ)), HasDerivAt (fun s => ∫ x in box 2, ‖d x s‖ ^ 2) 0 r := by
      intro r hr
      have h1 := (hE r (interior_subset hr)).hasDerivAt (mem_interior_iff_mem_nhds.1 hr)
      rwa [euler_enstrophy_deriv_zero hv (interior_subset hr)] at h1
    have hmono1 : MonotoneOn (fun s => ∫ x in box 2, ‖d x s‖ ^ 2) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s hs => (hE s hs).continuousWithinAt)
        (fun s hs => (hat s hs).differentiableAt.differentiableWithinAt) fun s hs => by
          rw [(hat s hs).deriv]
    have hmono2 : AntitoneOn (fun s => ∫ x in box 2, ‖d x s‖ ^ 2) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (hE s hs).continuousWithinAt)
        (fun s hs => (hat s hs).differentiableAt.differentiableWithinAt) fun s hs => by
          rw [(hat s hs).deriv]
    intro r hr
    exact le_antisymm (hmono2 Set.self_mem_Ici hr hr) (hmono1 Set.self_mem_Ici hr hr)
  have hn : ∀ x r, ‖d x r‖ ^ 2 = vorticity (v · r) x ^ 2 := fun x r => by
    simp [d, norm_smul]
  have h0eq : (v · 0) = u₀ := funext hv.initial_condition
  have h := hconst t ht
  simp only [hn, h0eq] at h
  exact h

/-- Non-vacuity test: for the inviscid 2D shear flow from `Test.lean`, the conserved squared
vorticity is strictly positive for all `t ≥ 0`. -/
theorem shear_euler_enstrophy_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1},
      vorticity (Test.shearVel 0 · t) x ^ 2 := by
  rw [plane_euler_enstrophy_conserved (Test.shear_solution 0) ht]
  have hv0 : vorticity Test.shearStart = fun x => -(2 * Real.pi * Real.cos (2 * Real.pi * x 1)) := by
    have e : Test.shearStart = (Test.shearVel 0 · 0) :=
      funext fun x => ((Test.shear_solution 0).initial_condition x).symm
    funext x
    rw [e, Test.shear_vorticity]
    simp
  have hcont : Continuous (fun x : Space 2 => vorticity Test.shearStart x ^ 2) := by
    rw [hv0]
    exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))).neg.pow 2
  have hpos : 0 < vorticity Test.shearStart 0 ^ 2 := by
    rw [hv0]
    simp
    positivity
  -- Show integral over the unit box is strictly positive by continuity near `0`
  have hopen : IsOpen {x : Space 2 | 0 < vorticity Test.shearStart x ^ 2} :=
    isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.1 hopen 0 hpos
  let r := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  let small : Set (Space 2) := {x | ∀ i : Fin 2, x i ∈ Ico (0 : ℝ) r}
  have hsmall_sub : small ⊆ box 2 := fun x hx i =>
    ⟨(hx i).1, (hx i).2.trans_le (min_le_right _ _ |>.trans (by norm_num))⟩
  have hsmall_ball : ∀ x ∈ small, x ∈ Metric.ball (0 : Space 2) δ := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖x‖ ^ 2 < δ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : x 0 ^ 2 < r ^ 2 := by
        have := (hx 0).1; have := (hx 0).2; nlinarith
      have h1 : x 1 ^ 2 < r ^ 2 := by
        have := (hx 1).1; have := (hx 1).2; nlinarith
      have hr : r ≤ δ / 2 := min_le_left _ _
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) hδ_pos.le).1 hsq
  have hmin : ∃ c > 0, ∀ x ∈ small, c ≤ vorticity Test.shearStart x ^ 2 := by
    let smallC : Set (Space 2) := {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) r}
    have hcomp : IsCompact smallC := by
      have : smallC = WithLp.toLp 2 '' (Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) r) := by
        ext x
        constructor
        · intro hx
          exact ⟨x.ofLp, fun i _ => hx i, rfl⟩
        · rintro ⟨y, hy, rfl⟩ i
          exact hy i (mem_univ _)
      rw [this]
      exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    have hne : smallC.Nonempty := ⟨0, fun _ => ⟨le_rfl, hr_pos.le⟩⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hx₀_ball : x₀ ∈ Metric.ball (0 : Space 2) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖x₀‖ ^ 2 < δ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have h0 := hx₀_mem 0; have h1 := hx₀_mem 1
        have hr : r ≤ δ / 2 := min_le_left _ _
        nlinarith [h0.1, h0.2, h1.1, h1.2]
      exact (sq_lt_sq₀ (norm_nonneg _) hδ_pos.le).1 hsq
    exact ⟨vorticity Test.shearStart x₀ ^ 2, hδ hx₀_ball, fun x hx =>
      hx₀_min fun i => Ico_subset_Icc_self (hx i)⟩
  obtain ⟨c, hc_pos, hc⟩ := hmin
  have hvol_small : volume small = ENNReal.ofReal (r ^ 2) := by
    have : small = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 2 => Ico (0 : ℝ) r) := by
      ext x; simp [small]
    rw [this, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
      Real.volume_pi_Ico]
    simp [ENNReal.ofReal_mul hr_pos.le, sq]
  have hmeas_pos : 0 < volume.real small := by
    rw [Measure.real, hvol_small, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hsmall_meas : MeasurableSet small := by
    have : small = ⋂ i : Fin 2, (fun x : Space 2 => x i) ⁻¹' Ico 0 r := by ext x; simp [small]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  calc 0 < c * volume.real small := mul_pos hc_pos hmeas_pos
    _ = ∫ _ in small, c := by simp [smul_eq_mul, mul_comm]
    _ ≤ ∫ x in small, vorticity Test.shearStart x ^ 2 :=
        setIntegral_mono_on (integrableOn_const (by
          rw [hvol_small]; exact ENNReal.ofReal_ne_top))
          ((integrableOn_box hcont).mono_set hsmall_sub) hsmall_meas hc
    _ ≤ ∫ x in box 2, vorticity Test.shearStart x ^ 2 :=
        setIntegral_mono_set (integrableOn_box hcont)
          (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsmall_sub)

end LeanBoard.PlaneSpin
