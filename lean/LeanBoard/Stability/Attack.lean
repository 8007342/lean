import LeanBoard.Stability.Test
import LeanBoard.Decay.RestTest

/-!
# Hostile tests for the theorem that nearby starts stay near

The pair of flows in `Test.lean` has no friction, no force and no pressure. Here:

* `either_flow`: the bound `G` may belong to either of the two flows. One of them is enough.
* `friction_applies`: the theorem at work with friction, `ν > 0`.
* `needs_same_force`: two flows with the same start and different forces move apart. So the common force is needed.
* `false_for_negative_viscosity`: for `ν < 0` the claim is false, even with `G = 0`.
* `factor_must_grow`: no factor `C` serves for all times, not even for one and the same flow `w`.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D LeanBoard.Stability LeanBoard.Stability.Test LeanBoard.Decay.Test
open scoped ContDiff Laplacian

namespace LeanBoard.Stability.Attack

variable {n : ℕ}

/-- **One of the two flows is enough:** `G` may bound the slope of `v` or of `w`. -/
theorem either_flow {nu T G : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ w₀ : Space n → Space n} {v w : Space n → ℝ → Space n}
    {p q : Space n → ℝ → ℝ} (hv : PeriodicSolutionOn (Icc 0 T) nu u₀ v p) (hw : PeriodicSolutionOn (Icc 0 T) nu w₀ w q)
    (hG : (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v · t) x‖ ≤ G) ∨ ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G) :
    ∀ t ∈ Icc 0 T, ∫ x in box n, ‖v x t - w x t‖ ^ 2 ≤ Real.exp (2 * G * t) * ∫ x in box n, ‖u₀ x - w₀ x‖ ^ 2 := by
  rcases hG with hG | hG
  · have h := continuous_dep_periodicOn hnu hT hw hv hG
    simp only [norm_sub_rev (w _ _), norm_sub_rev (w₀ _)] at h
    exact h
  · exact continuous_dep_periodicOn hnu hT hv hw hG

private lemma still (nu : ℝ) {J : Set ℝ} (c : Space n) :
    PeriodicSolutionOn J nu (fun _ => c) (fun _ _ => c) fun _ _ => 0 := by
  refine ⟨fun x t _ => ?_, fun x t _ => ?_, fun _ => rfl, contDiffOn_const, contDiffOn_const, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  · have h : Δ (fun _ : Space n => c) x = 0 := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
      simp [iteratedFDeriv_two_apply]
    simp [h, gradient]
  · simp [divergence]

private lemma layers_on {nu T : ℝ} (hT : 0 < T) :
    PeriodicSolutionOn (Icc 0 T) nu (layers nu (0 : Space 2) 0 1 · 0) (layers nu 0 0 1) fun _ _ => 0 :=
  have h := layers_nsOn nu (0 : Space 2) (by decide : (0 : Fin 2) ≠ 1) (uniqueDiffOn_Icc hT)
  ⟨fun x t ht => (h t ht).eqn x, fun x t ht => (h t ht).div_free x, fun _ => rfl, fun z hz => (h z.2 hz.2).vel z.1,
    fun z hz => (h z.2 hz.2).pre z.1, fun t ht => (h t ht).per_v, fun t ht => (h t ht).per_p⟩

/-- **With friction.** The layers of `Decay/RestTest.lean` against the fluid at rest. Here `G = 0`, because the fluid at
rest has no slope, and the distance really shrinks, from `1/2` to `e^(-8π²νt) / 2`. -/
theorem friction_applies {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, ∫ x in box 2, ‖layers nu 0 0 1 x t - 0‖ ^ 2 ≤
      Real.exp (2 * 0 * t) * ∫ x in box 2, ‖layers nu 0 0 1 x 0 - 0‖ ^ 2) ∧
    ∀ t, ∫ x in box 2, ‖layers nu 0 0 1 x t - 0‖ ^ 2 = Real.exp (-(8 * Real.pi ^ 2 * nu * t)) / 2 :=
  ⟨continuous_dep_periodicOn hnu.le hT (layers_on hT) (still nu 0) fun t _ x => by simp, layers_energy nu 0 0 1⟩

/-- **`0 ≤ ν` is needed.** With `ν = -1` the same two flows are smooth periodic solutions, one of them has slope 0, and
their distance grows. -/
theorem false_for_negative_viscosity : ∃ (u₀ : Space 2 → Space 2) (v : Space 2 → ℝ → Space 2) (p : Space 2 → ℝ → ℝ),
    PeriodicSolutionOn (Icc 0 1) (-1) u₀ v p ∧
    PeriodicSolutionOn (Icc 0 1) (-1) (fun _ : Space 2 => 0) (fun _ _ => 0) (fun _ _ => 0) ∧
    ∫ x in box 2, ‖v x 0 - 0‖ ^ 2 < ∫ x in box 2, ‖v x 1 - 0‖ ^ 2 := by
  refine ⟨_, _, _, layers_on one_pos, still _ 0, ?_⟩
  rw [layers_energy, layers_energy]
  have h : Real.exp (-(8 * Real.pi ^ 2 * -1 * 0)) < Real.exp (-(8 * Real.pi ^ 2 * -1 * 1)) := Real.exp_lt_exp.2 (by
    have : 0 < 8 * Real.pi ^ 2 := by positivity
    linarith)
  linarith

/-- **The common force is needed.** The fluid at rest, and the same fluid pushed by the constant force `c`: the start is
the same, both have slope 0 at all times, and at the time 1 their velocities differ by `c`. -/
theorem needs_same_force (nu : ℝ) (c : Space n) :
    NavierStokesExistenceAndSmoothnessPeriodic nu (fun _ => 0) (fun _ _ => c) (fun _ t => t • c) (fun _ _ => 0) ∧
    NavierStokesExistenceAndSmoothnessPeriodic nu (fun _ : Space n => 0) 0 (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨⟨fun x t ht => ?_, fun x t _ => ?_, fun x => by simp, ?_, contDiffOn_const⟩, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩, periodicSolutionOn_Ici.1 (still nu 0)⟩
  · have h1 : derivWithin (fun s : ℝ => s • c) (Ici 0) t = c := by
      simpa using ((hasDerivAt_id t).smul_const c).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    have h2 : Δ (fun _ : Space n => t • c) x = 0 := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
      simp [iteratedFDeriv_two_apply]
    simp [h1, h2, gradient]
  · simp [divergence]
  · exact ContDiff.contDiffOn (by fun_prop : ContDiff ℝ ∞ fun z : Space n × ℝ => z.2 • c)

/-- **The factor must grow with time.** For the one flow `refVel` without friction and for every number `C`, there is a
flow `v` and a time `t` such that the squared distance at `t` is more than `C` times the one at the start. -/
theorem factor_must_grow (C : ℝ) : ∃ (u₀ : Space 2 → Space 2) (v : Space 2 → ℝ → Space 2) (p : Space 2 → ℝ → ℝ),
    ∃ t > 0,
    NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p ∧
    0 < ∫ x in box 2, ‖u₀ x - refVel x 0‖ ^ 2 ∧
    C * ∫ x in box 2, ‖u₀ x - refVel x 0‖ ^ 2 < ∫ x in box 2, ‖v x t - refVel x t‖ ^ 2 := by
  -- a drift `a` with `C a² < 2`
  set a : ℝ := 1 / (|C| + 1) with ha
  have hC : 0 < |C| + 1 := by positivity
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hC]
    linarith [abs_nonneg C]
  have h := drift_shear_grows ha0.ne'
  refine ⟨_, driftVel a, zeroPres, 1 / (2 * |a|), by positivity, driftVel_solution a, ?_, ?_⟩
  · exact h.1 ▸ h.2.2.1
  · have e1 : ∫ x in box 2, ‖driftVel a x 0 - refVel x 0‖ ^ 2 = a ^ 2 := h.1
    have e2 : ∫ x in box 2, ‖driftVel a x (1 / (2 * |a|)) - refVel x (1 / (2 * |a|))‖ ^ 2 = a ^ 2 + 2 := h.2.1
    rw [e1, e2]
    have h1 : (|C| + 1) * a = 1 := by rw [ha]; field_simp
    have h2 : C * a ^ 2 ≤ |C| * a ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg a)
    nlinarith [sq_nonneg a]

end LeanBoard.Stability.Attack
