import LeanBoard.EulerReverse.Test
import LeanBoard.EulerReverse.Friction
import LeanBoard.PlaneSpin.Attack

/-!
# Hostile tests for the theorem that the film can run backwards without friction

The test flow without friction in `Test.lean` stands still in time. For such a flow it makes no difference whether the
velocity is turned or not, so a wrong theorem would pass that test. Here:

* `drift_reverses`: a flow that changes in time, and its film run backwards.
* `velocity_must_turn`: run the same film backwards and forget to turn the velocity. That is no solution, for any
  pressure.
* `reversed_shear_not_ns_any`: with friction, the reversed shear flow is no solution for **any** pressure, not only for
  the pressure 0 as in `Test.lean`.
* `wind_reverses`: a constant wind can be run backwards, with friction too. So `only_rest_reverses` is not empty.
-/

open Set ClayNavierStokes LeanBoard.NS3D LeanBoard.Decay.Test LeanBoard.PlaneSpin.Attack

namespace LeanBoard.EulerReverse.Attack

private lemma drift_nsOn (J : Set ℝ) (hJ : UniqueDiffOn ℝ J) : NSOn 0 J drift fun _ _ => 0 :=
  layers_nsOn 0 _ (by decide) hJ

private lemma drift_on {T : ℝ} (hT : 0 < T) : PeriodicSolutionOn (Icc 0 T) 0 (drift · 0) drift fun _ _ => 0 :=
  have h := drift_nsOn _ (uniqueDiffOn_Icc hT)
  ⟨fun x t ht => (h t ht).eqn x, fun x t ht => (h t ht).div_free x, fun _ => rfl, fun z hz => (h z.2 hz.2).vel z.1,
    fun z hz => (h z.2 hz.2).pre z.1, fun t ht => (h t ht).per_v, fun t ht => (h t ht).per_p⟩

private lemma drift_apply (x : Space 2) (t : ℝ) : drift x t 0 = Real.sin (2 * Real.pi * (x 1 - t)) := by
  simp [drift, layers, LeanBoard.Decay.Test.fade]

/-- **A moving flow, run backwards.** The theorem applies, and the flow does change in time. -/
theorem drift_reverses {T : ℝ} (hT : 0 < T) :
    PeriodicSolutionOn (Icc 0 T) 0 (fun x => -drift x T) (fun x t => -drift x (T - t)) (fun _ _ => 0) ∧
    drift 0 0 ≠ drift 0 (1 / 4) := by
  refine ⟨euler_reverse_periodic hT (drift_on hT), fun h => ?_⟩
  have h1 := congrArg (fun v : Space 2 => v 0) h
  simp only [drift_apply] at h1
  rw [show 2 * Real.pi * ((0 : Space 2) 1 - 1 / 4) = -(Real.pi / 2) by simp; ring, Real.sin_neg,
    Real.sin_pi_div_two] at h1
  simp at h1

/-- **The velocity must be turned.** The same film run backwards, with the velocities as they were, is no solution, for
any pressure. -/
theorem velocity_must_turn {T : ℝ} (hT : 0 < T) (w₀ : Space 2 → Space 2) (q : Space 2 → ℝ → ℝ) :
    ¬ PeriodicSolutionOn (Icc 0 T) 0 w₀ (fun x t => drift x (T - t)) q := by
  intro h
  have h1 : NSOn 0 (Icc 0 T) (fun x t => drift x (T - t)) q := fun t ht =>
    ⟨fun x => h.navier_stokes x t ht, fun x => h.div_free x t ht, fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
      fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩, h.isOnePeriodic_velocity t ht, h.isOnePeriodic_pressure t ht⟩
  -- the only solution from the same start goes on forwards
  have h2 := (drift_nsOn univ uniqueDiffOn_univ).shift (c := T) (uniqueDiffOn_Icc hT) fun _ _ => mem_univ _
  have h3 := NSOn.unique le_rfl hT h1 h2 (fun x => by simp)
  have hs : 0 < min T (1 / 4) := lt_min hT (by norm_num)
  have h4 := congrArg (fun v : Space 2 => v 0)
    (h3 (min T (1 / 4)) ⟨hs.le, min_le_left _ _⟩ (EuclideanSpace.single 1 T))
  simp only [drift_apply] at h4
  have e1 : 2 * Real.pi * ((EuclideanSpace.single 1 T : Space 2) 1 - (T - min T (1 / 4))) =
      2 * Real.pi * min T (1 / 4) := by simp
  have e2 : 2 * Real.pi * ((EuclideanSpace.single 1 T : Space 2) 1 - (T + min T (1 / 4))) =
      -(2 * Real.pi * min T (1 / 4)) := by simp
  rw [e1, e2, Real.sin_neg] at h4
  have h5 : 0 < Real.sin (2 * Real.pi * min T (1 / 4)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith [min_le_right T (1 / 4 : ℝ), Real.pi_pos]
  linarith

/-- **With friction no pressure helps.** The shear flow of `Test.lean` with `ν > 0`, run backwards, is no solution with
this `ν`, whatever the pressure and the start. -/
theorem reversed_shear_not_ns_any {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) (w₀ : Space 2 → Space 2)
    (q : Space 2 → ℝ → ℝ) : ¬ PeriodicSolutionOn (Icc 0 T) nu w₀ (fun x t => -Test.shearVel nu x (T - t)) q := by
  intro h
  obtain ⟨c, hc⟩ := only_rest_reverses hnu hT (Test.shear_periodicOn nu hT) h
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h1 := congrArg (fun v : Space 2 => v 0) ((hc 0 h0 !₂[0, 1 / 4]).trans (hc 0 h0 0).symm)
  have hsin : Real.sin (2 * Real.pi * 4⁻¹) = 1 := by
    rw [show 2 * Real.pi * (4⁻¹ : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp [Test.shearVel, hsin] at h1

/-- **The conditions of `only_rest_reverses` can be met together:** a constant wind `c` and its film run backwards both
solve the equations, with every viscosity, in every dimension. By the theorem these are the only such flows. -/
theorem wind_reverses {n : ℕ} (nu : ℝ) {T : ℝ} (c : Space n) :
    PeriodicSolutionOn (Icc 0 T) nu (fun _ => c) (fun _ _ => c) (fun _ _ => 0) ∧
    PeriodicSolutionOn (Icc 0 T) nu (fun _ => -c) (fun _ _ => -c) fun _ _ => 0 := by
  have key : ∀ c : Space n, PeriodicSolutionOn (Icc 0 T) nu (fun _ => c) (fun _ _ => c) fun _ _ => 0 := fun c => by
    refine ⟨fun x t _ => ?_, fun x t _ => ?_, fun _ => rfl, contDiffOn_const, contDiffOn_const, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩
    · have h : Laplacian.laplacian (fun _ : Space n => c) x = 0 := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
        simp [iteratedFDeriv_two_apply]
      simp [h, gradient]
    · simp [divergence]
  exact ⟨key c, key (-c)⟩

/-- Dimension 0 is allowed and says nothing: space is one point there, and the only velocity is 0. -/
example (v : Space 0 → ℝ → Space 0) (x : Space 0) (t : ℝ) : v x t = 0 := Subsingleton.elim _ _

end LeanBoard.EulerReverse.Attack
