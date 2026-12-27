import Mathlib
import LeanBoard.Certificate.Theorem

/-!
# The starts whose flow is smooth for ever form an open set

An exact solution is an approximate flow with residual 0. So the certificate holds for every start near its own.

* `ball`: around the start of a smooth solution on `[0, T]` every start has a smooth solution on `[0, T]`.
* `global_open`: around a start whose flow is smooth for ever, every start has a flow that is smooth for ever.

Near means: small in the H¹ norm (`size`). The proof gives the radius of the ball for `[0, T]`: `16 ν²` divided by
`exp ((4G + 2H + ν) T)`. This says nothing about starts that are not near such a flow, so it does not settle the prize
problem. Plan: `plan/certificate.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM LeanBoard.Decay
open scoped ContDiff Laplacian

namespace LeanBoard.Certificate

/-- An exact solution is an approximate flow. -/
theorem isApprox_of_nsOn {nu T : ℝ} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (h : NSOn nu (Icc 0 T) v p) :
    IsApprox T v p :=
  ⟨fun z hz => (h z.2 hz.2).vel z.1, fun z hz => (h z.2 hz.2).pre z.1, fun t ht => (h t ht).per_v,
    fun t ht => (h t ht).per_p, fun t ht => (h t ht).div_free⟩

/-- An exact solution misses nothing. -/
theorem residual_eq_zero {nu T : ℝ} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (h : NSOn nu (Icc 0 T) v p)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space 3) : residual nu T v p x t = 0 := by
  rw [ClayNavierStokes.residual, (h t ht).eqn x]
  abel

/-- On `[0, T]` the second derivative of a smooth periodic field is bounded. -/
theorem exists_second_bound {T : ℝ} (hT : 0 < T) {v : Space 3 → ℝ → Space 3}
    (hv : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, IsOnePeriodic (v · t)) :
    ∃ H, ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (v · t)) x‖ ≤ H := by
  have h1 := fun k => exists_fderiv_bound_Icc hT (v := fun x s => D k (v · s) x)
    (D_joint' (uniqueDiffOn_Icc hT) hv k) fun t ht => D_periodic (hp t ht) k
  choose M hM using h1
  refine ⟨∑ k, M k, fun t ht x => ?_⟩
  have hM0 : ∀ k, 0 ≤ M k := fun k => (norm_nonneg _).trans (hM k t ht x)
  have sv := slice_contDiff (u := v) ht fun x => hv (x, t) ⟨mem_univ _, ht⟩
  have hd := ((sv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (Finset.sum_nonneg fun k _ => hM0 k) fun a b => ?_
  have e : ∀ k, fderiv ℝ (fderiv ℝ (v · t)) x a (EuclideanSpace.single k 1) = fderiv ℝ (D k (v · t)) x a := fun k => by
    change _ = fderiv ℝ (fun y => fderiv ℝ (v · t) y (EuclideanSpace.single k 1)) x a
    rw [(hd.clm_apply (hasFDerivAt_const (EuclideanSpace.single k (1 : ℝ) : Space 3) x)).fderiv]
    simp
  have hb : b = ∑ k, b k • EuclideanSpace.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hb, map_sum]
  simp only [map_smul, e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul]
  have h2 := (fderiv ℝ (D k (v · t)) x).le_of_opNorm_le (hM k t ht x) a
  refine (mul_le_mul (PiLp.norm_apply_le b k) h2 (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  ring

/-- **A ball of starts around an exact solution on `[0, T]`.** -/
theorem ball {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (h : NSOn nu (Icc 0 T) v p) : ∃ ε > 0, ∀ u₀ : Space 3 → Space 3, InitialVelocityConditionPeriodic u₀ →
      size (fun x => u₀ x - v x 0) < ε → ∃ v' p', LocalNavierStokesPeriodic nu T u₀ v' p' := by
  have ha := isApprox_of_nsOn h
  obtain ⟨G, hG⟩ := exists_fderiv_bound_Icc hT ha.smooth ha.periodic
  obtain ⟨H, hH⟩ := exists_second_bound hT ha.smooth ha.periodic
  refine ⟨16 * nu ^ 2 / Real.exp ((4 * G + 2 * H + nu) * T), by positivity, fun u₀ hu₀ hs => ?_⟩
  obtain ⟨v', p', h1, -⟩ := certificate_const (R := 0) hnu hT hu₀ ha hG hH
    (fun t ht => by simp [residual_eq_zero h ht]) (by
      rw [lt_div_iff₀ (Real.exp_pos _)] at hs
      simp only [mul_zero, zero_div, zero_mul, add_zero]
      linarith)
  exact ⟨v', p', h1⟩

/-- The energy of a start near another one. -/
private lemma energy_le {u v : Space 3 → Space 3} (hu : Continuous u) (hv : Continuous v) :
    ∫ x in box 3, ‖u x‖ ^ 2 ≤ 2 * size (fun x => u x - v x) + 2 * ∫ x in box 3, ‖v x‖ ^ 2 := by
  have k1 : Continuous fun x => 2 * ‖u x - v x‖ ^ 2 := by fun_prop
  have k2 : Continuous fun x => 2 * ‖v x‖ ^ 2 := by fun_prop
  have h1 : ∫ x in box 3, ‖u x‖ ^ 2 ≤ ∫ x in box 3, (2 * ‖u x - v x‖ ^ 2 + 2 * ‖v x‖ ^ 2) := by
    refine integral_mono (integrableOn_box (hu.norm.pow 2)) (integrableOn_box (k1.add k2)) fun x => ?_
    have h2 : ‖u x‖ ≤ ‖u x - v x‖ + ‖v x‖ := by simpa using norm_add_le (u x - v x) (v x)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    change _ ≤ 2 * ‖u x - v x‖ ^ 2 + 2 * ‖v x‖ ^ 2
    nlinarith [sq_nonneg (‖u x - v x‖ - ‖v x‖)]
  rw [integral_add (integrableOn_box k1) (integrableOn_box k2), integral_const_mul, integral_const_mul] at h1
  have h3 := steepness_nonneg fun x => u x - v x
  simp only [size_eq]
  linarith

/-- **The starts whose flow is smooth for ever form an open set,** for every viscosity `ν > 0`: with a start, all starts
near it in the H¹ norm have a smooth flow for all times. Whether every start belongs to this set is not settled. -/
theorem global_open {nu : ℝ} (hnu : 0 < nu) {u : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic nu u 0 v p) :
    ∃ ε > 0, ∀ u₀ : Space 3 → Space 3, InitialVelocityConditionPeriodic u₀ → size (fun x => u₀ x - u x) < ε →
      ∃ v' p', NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v' p' := by
  have h2 := periodicSolutionOn_Ici.2 h
  have hon : NSOn nu (Ici 0) v p := fun t ht =>
    ⟨fun x => h2.navier_stokes x t ht, fun x => h2.div_free x t ht, fun x => h2.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
      fun x => h2.pressure_smooth (x, t) ⟨mem_univ _, ht⟩, h2.isOnePeriodic_velocity t ht,
      h2.isOnePeriodic_pressure t ht⟩
  have e : (v · 0) = u := funext h2.initial_condition
  have cu : Continuous u := e ▸ (slice_contDiff (u := v) self_mem_Ici (hon 0 self_mem_Ici).vel).continuous
  have hE : 0 ≤ ∫ x in box 3, ‖u x‖ ^ 2 := integral_nonneg fun x => by positivity
  set T := (2 + 2 * ∫ x in box 3, ‖u x‖ ^ 2) / (2 * nu ^ 3) with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨ε, hε, hb⟩ := ball hnu hT0 (hon.mono (uniqueDiffOn_Icc hT0) Icc_subset_Ici_self)
  refine ⟨min ε 1, lt_min hε one_pos, fun u₀ hu₀ hs => ?_⟩
  obtain ⟨v₁, p₁, h3⟩ := hb u₀ hu₀ (by
    simp only [h2.initial_condition]
    exact hs.trans_le (min_le_left _ _))
  obtain ⟨v', p', h4, -⟩ := global_of_local hnu h3 (by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have h5 := energy_le hu₀.smooth.continuous cu
    have h6 := hs.trans_le (min_le_right _ _)
    change ∫ x in box 3, ‖u₀ x‖ ^ 2 < _
    linarith)
  exact ⟨v', p', h4⟩

end LeanBoard.Certificate
