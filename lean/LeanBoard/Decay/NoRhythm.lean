import LeanBoard.Decay.Rest
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Row Q: without outside force, friction forbids every rhythm

A short corollary of `comes_to_rest` (`LeanBoard.Decay.Rest`): for `ν > 0` and `T > 0` in any
dimension `n : ℕ`, if a smooth 1-periodic unforced solution on `[0, T]` returns to its starting
velocity (`∀ x, v x T = v x 0`), then it is a constant wind everywhere and at all times in `[0, T]`.
In particular, every steady smooth 1-periodic Navier–Stokes flow with `ν > 0` and no force is constant.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D LeanBoard.Decay

namespace LeanBoard.Decay

/-- **Row Q:** Without outside force, friction forbids non-constant time-periodic flows. -/
theorem no_rhythm_with_friction {n : ℕ} {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T)
    {u₀ : Space n → Space n} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (hsol : PeriodicSolutionOn (Icc 0 T) nu u₀ v p)
    (hret : ∀ x, v x T = v x 0) :
    ∃ c, ∀ t ∈ Icc 0 T, ∀ x, v x t = c := by
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hns : NSOn nu (Icc 0 T) v p := fun t ht =>
    ⟨fun x => hsol.navier_stokes x t ht, fun x => hsol.div_free x t ht,
      fun x => hsol.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
      fun x => hsol.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
      hsol.isOnePeriodic_velocity t ht, hsol.isOnePeriodic_pressure t ht⟩
  set m := ∫ y in box n, v y 0 with hm
  have hdec := comes_to_rest hnu.le hT hns hTT
  simp only [hret, ← hm] at hdec
  set E := ∫ x in box n, ‖v x 0 - m‖ ^ 2 with hE
  set e := Real.exp (-(8 * Real.pi ^ 2 * nu * T)) with he
  have he1 : e < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  have hE0 : 0 ≤ E := integral_nonneg fun _ => by positivity
  have hEz : E = 0 := by nlinarith
  refine ⟨m, fun t ht x => sub_eq_zero.1 (eq_zero_of_integral_box (g := fun x => v x t - m) ?_ ?_ ?_ x)⟩
  · exact (slice_contDiff ht (hns t ht).vel).continuous.sub continuous_const
  · exact fun y i => congrArg (· - m) (hsol.isOnePeriodic_velocity t ht y i)
  · refine le_antisymm ?_ (integral_nonneg fun _ => by positivity)
    have h1 := comes_to_rest hnu.le hT hns ht
    rwa [← hm, ← hE, hEz, mul_zero] at h1

end LeanBoard.Decay
