import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.HeightIndep.Global

/-!
# Periodic flows in space that are the same at every height stay smooth for ever

The proof is in `LeanBoard/HeightIndep/`. The horizontal part is a flow in the plane, where smooth flows last for ever,
and it carries the vertical part along. This bounds the spin on every `[0, T]`, and then the flow goes on.
`Global.lean` joins the steps.
-/

open Set LeanBoard LeanBoard.HeightIndep

namespace ClayNavierStokes

/-- **Flows that are the same at every height stay smooth for ever.** Take a smooth flow in space without divergence
that repeats with period 1 in every direction. Let it be the same at every height: going up or down by any number `h`
does not change the velocity. The water may still rise and fall. Then for every viscosity `nu ≥ 0` this flow is the
start of a smooth periodic solution without outside force for all times `t ≥ 0`, and that solution is the same at every
height at every time. With `nu = 0` this is about Euler's equations. The number 2 names the third direction, the
height, because Lean counts 0, 1, 2. -/
theorem ns3d_same_height_global {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space 3 → Space 3}
    (hu₀ : InitialVelocityConditionPeriodic u₀)
    (hheight : ∀ (x : Space 3) (h : ℝ), u₀ (x + h • EuclideanSpace.single 2 1) = u₀ x) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p ∧
      ∀ t ≥ 0, ∀ (x : Space 3) (h : ℝ), v (x + h • EuclideanSpace.single 2 1) t = v x t := by
  obtain ⟨v, p, h⟩ := ns3d_height_independent_global hnu hu₀ hheight
  refine ⟨v, p, h, fun t ht => ?_⟩
  have hS : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
  have hon : NS3D.NSOn nu (Ici 0) v p := fun s hs =>
    ⟨fun x => by simpa using h.navier_stokes x s hs, fun x => h.div_free x s hs,
      fun x => h.velocity_smooth (x, s) ⟨mem_univ _, hs⟩, fun x => h.pressure_smooth (x, s) ⟨mem_univ _, hs⟩,
      h.isOnePeriodic_velocity s hs, h.isOnePeriodic_pressure s hs⟩
  exact velocity_height_indep hnu hS (hon.mono (uniqueDiffOn_Icc hS) Icc_subset_Ici_self)
    (fun x s => by simpa only [h.initial_condition] using hheight x s) t ⟨ht, by linarith⟩

end ClayNavierStokes
