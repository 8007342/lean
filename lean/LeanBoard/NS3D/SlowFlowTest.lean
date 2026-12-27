import LeanBoard.NS3D.SlowFlow
import LeanBoard.NS3D.ContinuationTest

/-!
# A test of the theorem on slow flows: its condition can be met by flows that are not constant

Every allowed start, made slow enough by a constant factor, meets the condition, for every viscosity. The shear flow
`(sin 2πy, 0, 0)` gives an example that is not constant. A shear flow has no nonlinear term, but the first theorem
holds for every shape, so the condition does not single out such easy flows.
-/

open MeasureTheory Set

namespace LeanBoard.NS3D.SlowFlowTest

open ClayNavierStokes ContinuationTest

/-- Every allowed start meets the condition after it is slowed down by some factor `ε > 0`. -/
theorem slow_enough {nu : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ ε : ℝ, 0 < ε ∧ InitialVelocityConditionPeriodic (fun x => ε • u₀ x) ∧
      (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (fun x => ε • u₀ x) x‖ ^ 2) ≤ nu ^ 2 := by
  have hI : 0 ≤ ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2 :=
    integral_nonneg fun x => by positivity
  have hd : ∀ (ε : ℝ) x, fderiv ℝ (fun x => ε • u₀ x) x = ε • fderiv ℝ u₀ x := fun ε x =>
    fderiv_fun_const_smul (hu₀.smooth.differentiable (by simp) x) ε
  set I := ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2 with hI'
  refine ⟨nu / (I + 1), by positivity, ⟨⟨fun x => ?_, hu₀.smooth.const_smul _⟩, fun x i => ?_⟩, ?_⟩
  · have h := hu₀.div_free x
    unfold divergence at h ⊢
    rw [hd]
    simp [h]
  · simp only [hu₀.isOnePeriodic x i]
  · simp only [hd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul, ← hI', div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg nu)

/-- For every viscosity some flow that is not constant meets the condition, and so has a smooth solution for ever. -/
theorem slow_not_const {nu : ℝ} (hnu : 0 < nu) : ∃ u₀ : Space 3 → Space 3, InitialVelocityConditionPeriodic u₀ ∧
    (∃ x y, u₀ x ≠ u₀ y) ∧
    (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) ≤ nu ^ 2 ∧
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  obtain ⟨ε, hε, h1, h2⟩ := slow_enough hnu shear_ok
  exact ⟨_, h1, ⟨0, EuclideanSpace.single 1 (1 / 4), fun h => shear_not_const (smul_right_injective _ hε.ne' h)⟩, h2,
    ns3d_slow_global hnu h1 h2⟩

end LeanBoard.NS3D.SlowFlowTest
