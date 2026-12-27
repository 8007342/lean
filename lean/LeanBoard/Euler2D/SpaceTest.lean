import LeanBoard.Euler2D.SpaceShort
import LeanBoard.Euler2D.Test

/-!
# A test of the short-time theorem in space without friction: a flow that must change

The start is the one of `Test.lean`, two crossing shear flows, taken as a flow in space: `(sin 2πy, sin 4πx, 0)`. If a solution
stayed equal to it on `[0, T]`, the same velocity with the pressure at time 0 would be a solution in the plane for all
times. `cross_moves` excludes that.
-/

open Set ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff

namespace LeanBoard.Euler2D.Test

private lemma inc_apply (y : Space 2) : inc y = y 0 • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1 := rfl
private lemma prj_apply (x : Space 3) : prj x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := rfl

private lemma prj_inc' (y : Space 2) : prj (inc y) = y := by
  ext i
  fin_cases i <;> simp [prj_apply, inc_apply]

/-- The two crossing shear flows as a flow in space, `(sin 2πy, sin 4πx, 0)`. -/
noncomputable def cross3 : Space 3 → Space 3 := lift cross

private lemma cross3_fderiv (x : Space 3) :
    HasFDerivAt cross3 (inc.comp ((fderiv ℝ cross (prj x)).comp prj)) x :=
  inc.hasFDerivAt.comp x ((cross_smooth.differentiable (by simp) _).hasFDerivAt.comp x prj.hasFDerivAt)

/-- It is an allowed start. -/
theorem cross3_ok : InitialVelocityConditionPeriodic cross3 where
  div_free x := by
    rw [divergence, (cross3_fderiv x).fderiv]
    refine Eq.trans ?_ (cross_ok.div_free (prj x))
    refine (LinearMap.trace_comp_comm' (inc : Space 2 →ₗ[ℝ] Space 3)
      (((fderiv ℝ cross (prj x)).comp prj : Space 3 →L[ℝ] Space 2) : Space 3 →ₗ[ℝ] Space 2)).symm.trans ?_
    refine congrArg (LinearMap.trace ℝ (Space 2)) (LinearMap.ext fun y => ?_)
    exact congrArg (fderiv ℝ cross (prj x)) (prj_inc' y)
  smooth := inc.contDiff.comp (cross_smooth.comp prj.contDiff)
  isOnePeriodic x i := by
    refine congrArg inc ?_
    rw [map_add]
    fin_cases i
    · have h : prj (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by simp [prj_apply]
      exact (congrArg (fun w => cross (prj x + w)) h).trans (cross_ok.isOnePeriodic _ _)
    · have h : prj (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by simp [prj_apply]
      exact (congrArg (fun w => cross (prj x + w)) h).trans (cross_ok.isOnePeriodic _ _)
    · have h : prj (EuclideanSpace.single 2 1) = 0 := by simp [prj_apply]
      exact (congrArg (fun w => cross (prj x + w)) h).trans (by rw [add_zero])

/-- **The flow must change.** Every solution in space from this start is different from it at some time up to `T`. -/
theorem cross3_moves {T : ℝ} (hT : 0 < T) {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (h : PeriodicSolutionOn (Icc 0 T) 0 cross3 v p) : ∃ t ∈ Icc 0 T, ∃ x, v x t ≠ cross3 x := by
  by_contra! hc
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hv : ∀ t ∈ Icc 0 T, (v · t) = cross3 := fun t ht => funext (hc t ht)
  have hpl := NSOn_pull (uniqueDiffOn_Icc hT) (periodicSolutionOn_Icc.1 h).nsOn inc prj 0 (fun g w => by
      simp [prj_apply, inc_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, mul_comm])
    (fun t ht y => by
      rw [hv t ht, (cross3_fderiv y).fderiv]
      refine ContinuousLinearMap.ext fun w => ?_
      change inc (fderiv ℝ cross (prj y) (prj (inc (prj w)))) = _
      rw [prj_inc']
      rfl)
    (fun i => by
      fin_cases i
      · exact ⟨0, by simp [inc_apply]⟩
      · exact ⟨1, by simp [inc_apply]⟩)
  have hw : ∀ t ∈ Icc 0 T, ∀ x, prj (v (inc x + 0) t) = cross x := fun t ht x => by
    rw [hc t ht, add_zero, cross3, lift, prj_inc', prj_inc']
  have H := hpl 0 h0
  have hq : ContDiff ℝ ∞ fun x : Space 2 => p (inc x + 0) 0 :=
    contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 T)
      (g := fun z : Space 2 × ℝ => p (inc z.1 + 0) z.2) (f := fun y : Space 2 => (y, (0 : ℝ))) x (H.pre x)
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, h0⟩
  have hsol : NavierStokesExistenceAndSmoothnessPeriodic 0 cross 0 (fun x _ => cross x) (fun x _ => p (inc x + 0) 0) := by
    refine ⟨⟨fun x t _ => ?_, fun x t _ => cross_ok.div_free x, fun x => rfl, ?_, ?_⟩, fun t _ => cross_ok.isOnePeriodic,
      fun t _ => H.per_p⟩
    · have e := H.eqn x
      have e1 : derivWithin (fun s => prj (v (inc x + 0) s)) (Icc 0 T) 0 = 0 :=
        (derivWithin_congr (fun s hs => hw s hs x) (hw 0 h0 x)).trans (by simp)
      have e2 : (fun x => prj (v (inc x + 0) 0)) = cross := funext (hw 0 h0)
      simp only [e2, hw 0 h0 x] at e
      rw [e1] at e
      simpa using e
    · exact (cross_smooth.comp contDiff_fst).contDiffOn
    · exact (hq.comp contDiff_fst).contDiffOn
  obtain ⟨t, -, x, hx⟩ := cross_moves hsol
  exact hx rfl

/-- The theorem gives a solution from this start for a short time, and it is not the start repeated: the flow changes. -/
theorem cross3_short : ∃ T > 0, ∃ v p, PeriodicSolutionOn (Icc 0 T) 0 cross3 v p ∧ ∃ t ∈ Icc 0 T, ∃ x, v x t ≠ cross3 x := by
  obtain ⟨T, hT, v, p, h⟩ := space_euler_short_time cross3_ok
  exact ⟨T, hT, v, p, h, cross3_moves hT h⟩

end LeanBoard.Euler2D.Test
