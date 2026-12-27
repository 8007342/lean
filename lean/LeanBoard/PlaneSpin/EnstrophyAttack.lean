import LeanBoard.PlaneSpin.EnstrophyConserved
import LeanBoard.PlaneSpin.Attack

/-!
# Hostile tests for the theorem that the total squared spin is kept in the plane without friction

The shear flow without friction, the test in `EnstrophyConserved.lean`, does not change in time at all, so there the
theorem says nothing new. Here:

* `drift_keeps_total`: a flow whose spin changes at a fixed place, and whose total squared spin is kept.
* `false_with_friction`: with any friction `ν > 0` the claim is false. So `ν = 0` is needed.
-/

open Set MeasureTheory ClayNavierStokes

namespace LeanBoard.PlaneSpin.Attack

/-- The spin moves (at the place 0 it goes from `-2π` to `2π`), and the total of its square stays. -/
theorem drift_keeps_total :
    (∀ t ≥ 0, ∫ x in box 2, vorticity (drift · t) x ^ 2 = ∫ x in box 2, vorticity (drift · 0) x ^ 2) ∧
    vorticity (drift · 0) 0 ≠ vorticity (drift · (1 / 2)) 0 := by
  refine ⟨fun t ht => plane_euler_enstrophy_conserved drift_solution ht, ?_⟩
  rw [drift_moves.2.1, drift_moves.2.2]
  linarith [Real.pi_pos]

/-- With friction the total squared spin of the shear flow shrinks, from every start time 0 on. -/
theorem false_with_friction {nu t : ℝ} (hnu : 0 < nu) (ht : 0 < t) :
    NavierStokesExistenceAndSmoothnessPeriodic nu Test.shearStart 0 (Test.shearVel nu) Test.shearPres ∧
    ∫ x in box 2, vorticity (Test.shearVel nu · t) x ^ 2 < ∫ x in box 2, vorticity (Test.shearVel nu · 0) x ^ 2 := by
  refine ⟨Test.shear_solution nu, ?_⟩
  set e := Real.exp (-(4 * Real.pi ^ 2 * nu * t)) with he
  have e1 : ∀ x, vorticity (Test.shearVel nu · t) x ^ 2 = e ^ 2 * vorticity (Test.shearVel 0 · 0) x ^ 2 := fun x => by
    rw [Test.shear_vorticity, Test.shear_vorticity]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    ring
  have e2 : ∀ x, vorticity (Test.shearVel nu · 0) x ^ 2 = vorticity (Test.shearVel 0 · 0) x ^ 2 := fun x => by
    rw [Test.shear_vorticity, Test.shear_vorticity]
    simp only [mul_zero, neg_zero, Real.exp_zero]
  have hpos : 0 < ∫ x in box 2, vorticity (Test.shearVel 0 · 0) x ^ 2 := shear_euler_enstrophy_pos le_rfl
  have h1 : e < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  have h0 : 0 < e := Real.exp_pos _
  simp only [e1, e2, integral_const_mul]
  exact mul_lt_of_lt_one_left hpos (by nlinarith)

end LeanBoard.PlaneSpin.Attack
