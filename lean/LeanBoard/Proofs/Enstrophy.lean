import LeanBoard.Proofs.Enstrophy.Equation
import LeanBoard.Proofs.PeriodicUniqueness.EnergyDeriv
import LeanBoard.Proofs.PeriodicUniqueness.Transport
import LeanBoard.Proofs.PeriodicUniqueness.Viscous

open MeasureTheory Set ContDiff InnerProductSpace
open scoped Laplacian

namespace ClayNavierStokes

/-- The enstrophy does not grow: transport moves it, viscosity removes it. -/
theorem enstrophy_deriv_nonpos {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space 2 → Space 2}
    {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in box 2, 2 * inner ℝ
      (derivWithin (fun s => vorticity (v · s) x • (EuclideanSpace.single 0 1 : Space 2)) (Ici 0) t)
      (vorticity (v · t) x • (EuclideanSpace.single 0 1 : Space 2)) ≤ 0 := by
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
  have hlap : ∀ x, Δ W x = Δ w x • e := fun x =>
    (sw.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left (l := ContinuousLinearMap.toSpanSingleton ℝ e)
  have hdt : ∀ x, derivWithin (fun s => vorticity (v · s) x • e) (Ici 0) t =
      nu • Δ W x - fderiv ℝ W x (v x t) := by
    intro x
    have h := (hasDerivWithinAt_time hj x ht).differentiableWithinAt.hasDerivWithinAt
    rw [(h.smul_const e).derivWithin (uniqueDiffOn_Ici 0 t ht), hfd, hlap, smul_smul, ← sub_smul]
    exact congrArg (· • e) (eq_sub_of_add_eq (vorticity_equation hv ht x))
  have cL : Continuous fun x => inner ℝ (Δ W x) (W x) :=
    (contDiff_laplacian (m := 0) sW (by simp)).continuous.inner sW.continuous
  have cT : Continuous fun x => inner ℝ (fderiv ℝ W x (v x t)) (W x) :=
    ((sW.continuous_fderiv (by simp)).clm_apply sv.continuous).inner sW.continuous
  have iL := integral_box_viscous (sW.of_le (by simp)) pW
  have iT := integral_box_transport (sv.of_le (by simp)) (sW.of_le (by simp)) pv pW fun x => hv.div_free x t ht
  have hpt : ∀ x, 2 * inner ℝ (derivWithin (fun s => vorticity (v · s) x • e) (Ici 0) t) (W x) =
      2 * nu * inner ℝ (Δ W x) (W x) - 2 * inner ℝ (fderiv ℝ W x (v x t)) (W x) := by
    intro x
    rw [hdt, inner_sub_left, real_inner_smul_left]
    ring
  change ∫ x in box 2, 2 * inner ℝ (derivWithin (fun s => vorticity (v · s) x • e) (Ici 0) t) (W x) ≤ 0
  simp_rw [hpt]
  rw [integral_sub (integrableOn_box (cL.const_mul _)) (integrableOn_box (cT.const_mul _)),
    integral_const_mul, integral_const_mul, iT, mul_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) iL

/-- For a smooth periodic flow in the plane without outside force, with viscosity `ν ≥ 0`, the integral of the squared
vorticity over one period does not grow with time. It does not say that a solution exists. -/
theorem enstrophy_antitone {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space 2 → Space 2}
    {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, vorticity (v · t) x ^ 2 ≤
      ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, vorticity (v · s) x ^ 2 := by
  let d : Space 2 → ℝ → Space 2 := fun x r => vorticity (v · r) x • EuclideanSpace.single 0 1
  have hd : ContDiffOn ℝ ∞ (↿d) (univ ×ˢ Ici 0) :=
    (contDiffOn_vorticity hv.velocity_smooth).smul contDiffOn_const
  have hE := fun r (hr : r ∈ Ici (0 : ℝ)) => hasDerivWithinAt_energy hd hr
  have anti : AntitoneOn (fun r => ∫ x in box 2, ‖d x r‖ ^ 2) (Ici 0) := by
    have hat : ∀ r ∈ interior (Ici (0 : ℝ)), HasDerivAt (fun r => ∫ x in box 2, ‖d x r‖ ^ 2) _ r :=
      fun r hr => (hE r (interior_subset hr)).hasDerivAt (mem_interior_iff_mem_nhds.1 hr)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun r hr => (hE r hr).continuousWithinAt)
      (fun r hr => (hat r hr).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [(hat r hr).deriv]
    exact enstrophy_deriv_nonpos hnu hv (interior_subset hr)
  have hn : ∀ x r, ‖d x r‖ ^ 2 = vorticity (v · r) x ^ 2 := fun x r => by simp [d, norm_smul]
  have h := anti hs (hs.trans hst) hst
  simp only [hn] at h
  exact h

end ClayNavierStokes
