import Mathlib
import LeanBoard.Certificate.Ball
import LeanBoard.Decay.EarlyTest

/-!
# A test: starts that are too steep for the theorem on slow flows, and whose flow is smooth for ever

Take the sliding layers `loud` of `Decay/EarlyTest.lean` and stir them a little in the two other directions:
`u₀ = c + A sin (2π (x₁ + c₁ν)) e₀ + δ (sin (2π x₂) e₁ + sin (2π x₀) e₂)`, `A = e^(4π²ν²)`.
For every `ν > 0`, every wind `c` and every small `δ > 0` this start is allowed, is too steep for `ns3d_slow_global`,
and changes along each of the three axes, so `ns3d_height_independent_global` does not apply to it either. Its flow is
smooth for ever, by the certificate with the layers as the approximate flow (`stirred_global`). We know no formula for
it. How small `δ` must be is not computed here; the proof gives a number, and it is very small.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM LeanBoard.Decay
  LeanBoard.Decay.Test
open scoped ContDiff

namespace LeanBoard.Certificate.Test

/-! ### Too steep stays too steep nearby -/

private lemma steep_open {u : Space 3 → Space 3} (hu : ContDiff ℝ ∞ u) {b : ℝ} (hb : 0 < b)
    (h : b < ∫ x in box 3, ‖fderiv ℝ u x‖ ^ 2) : ∃ ε > 0, ∀ u₀ : Space 3 → Space 3, ContDiff ℝ ∞ u₀ →
      size (fun x => u₀ x - u x) < ε → b < ∫ x in box 3, ‖fderiv ℝ u₀ x‖ ^ 2 := by
  set A := ∫ x in box 3, ‖fderiv ℝ u x‖ ^ 2 with hA
  set η := (A - b) / (2 * b) with hη
  have hη0 : 0 < η := div_pos (by linarith) (by linarith)
  refine ⟨(A - b) / 2 / (1 + 1 / η), div_pos (by linarith) (by positivity), fun u₀ hu₀ hs => ?_⟩
  by_contra! hle
  have c0 := hu.continuous_fderiv (by simp)
  have c1 := hu₀.continuous_fderiv (by simp)
  have c2 := (hu₀.sub hu).continuous_fderiv (by simp)
  have k1 : Continuous fun x => (1 + η) * ‖fderiv ℝ u₀ x‖ ^ 2 := by fun_prop
  have k2 : Continuous fun x => (1 + 1 / η) * ‖fderiv ℝ (fun x => u₀ x - u x) x‖ ^ 2 := (c2.norm.pow 2).const_mul _
  have h1 : A ≤ ∫ x in box 3, ((1 + η) * ‖fderiv ℝ u₀ x‖ ^ 2 +
      (1 + 1 / η) * ‖fderiv ℝ (fun x => u₀ x - u x) x‖ ^ 2) := by
    refine integral_mono (integrableOn_box (c0.norm.pow 2)) (integrableOn_box (k1.add k2)) fun x => ?_
    have e : fderiv ℝ u x = fderiv ℝ u₀ x - fderiv ℝ (fun x => u₀ x - u x) x := by
      rw [fderiv_fun_sub (hu₀.differentiable (by simp) x) (hu.differentiable (by simp) x)]
      abel
    have h2 : ‖fderiv ℝ u x‖ ≤ ‖fderiv ℝ u₀ x‖ + ‖fderiv ℝ (fun x => u₀ x - u x) x‖ := by
      rw [e]
      exact norm_sub_le _ _
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    change _ ≤ (1 + η) * ‖fderiv ℝ u₀ x‖ ^ 2 + (1 + 1 / η) * ‖fderiv ℝ (fun x => u₀ x - u x) x‖ ^ 2
    generalize ‖fderiv ℝ u₀ x‖ = a
    generalize ‖fderiv ℝ (fun x => u₀ x - u x) x‖ = d
    have h3 : (1 + η) * a ^ 2 + (1 + 1 / η) * d ^ 2 - (a + d) ^ 2 = (η * a - d) ^ 2 / η := by field_simp; ring
    have h4 : 0 ≤ (η * a - d) ^ 2 / η := by positivity
    linarith
  rw [integral_add (integrableOn_box k1) (integrableOn_box k2), integral_const_mul, integral_const_mul] at h1
  have h2 : ∫ x in box 3, ‖fderiv ℝ (fun x => u₀ x - u x) x‖ ^ 2 ≤ size fun x => u₀ x - u x :=
    (integral_fderiv_sq_le_steepness ((hu₀.sub hu).of_le (by simp))).trans
      (le_add_of_nonneg_left (integral_nonneg fun x => by positivity))
  have h3 : (1 + 1 / η) * (∫ x in box 3, ‖fderiv ℝ (fun x => u₀ x - u x) x‖ ^ 2) < (A - b) / 2 := by
    have h5 := (lt_div_iff₀ (by positivity : 0 < 1 + 1 / η)).1 (h2.trans_lt hs)
    linarith
  have h4 : (1 + η) * (∫ x in box 3, ‖fderiv ℝ u₀ x‖ ^ 2) ≤ (1 + η) * b := mul_le_mul_of_nonneg_left hle (by positivity)
  have h5 : (1 + η) * b = (A + b) / 2 := by rw [hη]; field_simp; ring
  linarith

/-! ### The stirred start -/

/-- Stirring in the two directions that the layers do not use. -/
noncomputable def stir (x : Space 3) : Space 3 := layers 0 0 1 2 x 0 + layers 0 0 2 0 x 0

/-- The layers, stirred with strength `δ`. -/
noncomputable def stirred (nu : ℝ) (c : Space 3) (δ : ℝ) (x : Space 3) : Space 3 := loud nu c x 0 + δ • stir x

/-- The start in coordinates. -/
theorem stirred_eq (nu : ℝ) (c : Space 3) (δ : ℝ) (x : Space 3) : stirred nu c δ x =
    c + (Real.exp (4 * Real.pi ^ 2 * nu ^ 2) * Real.sin (2 * Real.pi * (x 1 + c 1 * nu))) • EuclideanSpace.single 0 1 +
      δ • (Real.sin (2 * Real.pi * x 2) • EuclideanSpace.single 1 1 +
        Real.sin (2 * Real.pi * x 0) • EuclideanSpace.single 2 1) := by
  rw [stirred, loud_start]
  simp [stir, layers, fade]

private lemma layers_start {i j : Fin 3} (hij : i ≠ j) :
    InitialVelocityConditionPeriodic (layers 0 (0 : Space 3) i j · 0) :=
  halfOpen_slice (T := 1) (((layers_nsOn 0 0 hij uniqueDiffOn_univ).mono (uniqueDiffOn_Ico 0 1)
    (subset_univ _)).toHalfOpen fun _ => rfl) ⟨le_rfl, one_pos⟩

private lemma add_ok {u v : Space 3 → Space 3} (hu : InitialVelocityConditionPeriodic u)
    (hv : InitialVelocityConditionPeriodic v) (δ : ℝ) : InitialVelocityConditionPeriodic fun x => u x + δ • v x := by
  refine ⟨⟨fun x => ?_, hu.smooth.add (hv.smooth.const_smul δ)⟩, fun x i => by
    simp only [hu.isOnePeriodic x i, hv.isOnePeriodic x i]⟩
  have h1 := hu.div_free x
  have h2 := hv.div_free x
  rw [divergence_eq] at h1 h2 ⊢
  simp only [D_add hu.smooth (hv.smooth.const_smul δ), D_smul hv.smooth, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  simp

private lemma stir_ok : InitialVelocityConditionPeriodic stir := by
  have h := add_ok (layers_start (by decide : (1 : Fin 3) ≠ 2)) (layers_start (by decide : (2 : Fin 3) ≠ 0)) 1
  simp only [one_smul] at h
  exact h

theorem stirred_ok (nu : ℝ) (c : Space 3) (δ : ℝ) : InitialVelocityConditionPeriodic (stirred nu c δ) :=
  add_ok (loud_ok nu c) stir_ok δ

private lemma size_smul {u : Space 3 → Space 3} (hu : ContDiff ℝ ∞ u) (δ : ℝ) :
    size (fun x => δ • u x) = δ ^ 2 * size u := by
  have h : ∀ i x, ‖fderiv ℝ (fun x => δ • u x) x (EuclideanSpace.single i 1)‖ ^ 2 =
      δ ^ 2 * ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 := fun i x => by
    have h1 : fderiv ℝ (fun x => δ • u x) x (EuclideanSpace.single i 1) = δ • D i u x := congrFun (D_smul hu δ i) x
    rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, D]
  simp only [size, steepness, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
  rw [← Finset.mul_sum]
  ring

/-- It changes along each axis, so it is not the same at every height, whatever axis is called the height. -/
theorem stirred_changes (nu : ℝ) (c : Space 3) {δ : ℝ} (hδ : δ ≠ 0) (i : Fin 3) :
    ∃ (x : Space 3) (s : ℝ), stirred nu c δ (x + s • EuclideanSpace.single i 1) ≠ stirred nu c δ x := by
  have h4 : Real.sin (2 * Real.pi * 4⁻¹) = 1 := by
    rw [show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two]
  fin_cases i
  · refine ⟨0, 4⁻¹, fun h => ?_⟩
    have := congrArg (fun v : Space 3 => v 2) h
    simp [stirred_eq, h4, hδ] at this
  · refine ⟨-(c 1 * nu) • EuclideanSpace.single 1 1, 4⁻¹, fun h => ?_⟩
    have := congrArg (fun v : Space 3 => v 0) h
    simp [stirred_eq, h4] at this
  · refine ⟨0, 4⁻¹, fun h => ?_⟩
    have := congrArg (fun v : Space 3 => v 1) h
    simp [stirred_eq, h4, hδ] at this

/-- **The certificate at work.** For every `ν > 0` and every wind `c`, all sufficiently small `δ > 0` give a start that
is allowed, too steep for `ns3d_slow_global`, changes along each axis, and has a smooth flow for all times. -/
theorem stirred_global {nu : ℝ} (hnu : 0 < nu) (c : Space 3) : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
    InitialVelocityConditionPeriodic (stirred nu c δ) ∧
    ¬ (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (stirred nu c δ) x‖ ^ 2) ≤ nu ^ 2 ∧
    (∀ i, ∃ (x : Space 3) (s : ℝ), stirred nu c δ (x + s • EuclideanSpace.single i 1) ≠ stirred nu c δ x) ∧
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu (stirred nu c δ) 0 v p := by
  obtain ⟨-, -, T, -, -, v, p, hv, -⟩ := loud_early hnu c
  obtain ⟨ε₁, h1, hg⟩ := global_open hnu hv
  obtain ⟨ε₂, h2, hs⟩ := steep_open (loud_ok nu c).smooth (by positivity) (loud_not_slow hnu c)
  have hz := size_nonneg stir
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min h1 h2
  refine ⟨min 1 (ε / (size stir + 1)), by positivity, fun δ hδ => ?_⟩
  have hsmall : size (fun x => stirred nu c δ x - loud nu c x 0) < ε := by
    simp only [stirred, add_sub_cancel_left]
    rw [size_smul stir_ok.smooth]
    have d1 := hδ.2.trans_le (min_le_left _ _)
    have d2 := (lt_div_iff₀ (by positivity)).1 (hδ.2.trans_le (min_le_right _ _))
    have d0 := hδ.1
    nlinarith [mul_nonneg d0.le hz, mul_nonneg (mul_nonneg d0.le hz) (sub_nonneg.2 d1.le)]
  exact ⟨stirred_ok nu c δ, (hs _ (stirred_ok nu c δ).smooth (hsmall.trans_le (min_le_right _ _))).not_ge,
    stirred_changes nu c hδ.1.ne', hg _ (stirred_ok nu c δ) (hsmall.trans_le (min_le_left _ _))⟩

/-- The conditions of `certificate_const` hold together, for a flow that is too steep for the slow theorem. -/
example {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) (c : Space 3) : ∃ G H,
    IsApprox T (loud nu c) (fun _ _ => 0) ∧ (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (loud nu c · t) x‖ ≤ G) ∧
    (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (loud nu c · t)) x‖ ≤ H) ∧
    (∀ t ∈ Icc 0 T, ∫ x in box 3, ‖residual nu T (loud nu c) (fun _ _ => 0) x t‖ ^ 2 ≤ 0) ∧
    Real.exp ((4 * G + 2 * H + nu) * T) * (size (fun x => loud nu c x 0 - loud nu c x 0) + 3 * 0 / nu * T) <
      16 * nu ^ 2 := by
  have h : NSOn nu (Icc 0 T) (loud nu c) fun _ _ => 0 :=
    (loud_halfOpen nu (T + 1) c).nsOn.mono (uniqueDiffOn_Icc hT) (Icc_subset_Ico_right (by linarith))
  have ha := isApprox_of_nsOn h
  obtain ⟨G, hG⟩ := exists_fderiv_bound_Icc hT ha.smooth ha.periodic
  obtain ⟨H, hH⟩ := exists_second_bound hT ha.smooth ha.periodic
  refine ⟨G, H, ha, hG, hH, fun t ht => by simp [residual_eq_zero h ht], ?_⟩
  have e : size (fun x => loud nu c x 0 - loud nu c x 0) = 0 := by simp [size, steepness]
  rw [e]
  simp
  positivity

end LeanBoard.Certificate.Test
