import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.Inviscid.Space3D

/-!
# As friction goes to zero, periodic flows in space tend to the flow without friction, for a short time

The proof is in `LeanBoard/Inviscid/`; `Space3D.lean` joins its steps. It also bounds the square mean of the distance by a
multiple of `nu`, and `Test.lean` shows that no higher power of `nu` is possible there.
-/

open Set

namespace ClayNavierStokes

/-- **Friction to zero, in space, for a short time.** Take a smooth flow in space without divergence that repeats with
period 1 in every direction. Then there is one time `T > 0` for all viscosities `nu ≥ 0`, so that two things hold. For
every `nu ≥ 0` there is a smooth periodic solution from this start for `0 ≤ t ≤ T`, without outside force. And there is one
number `C` so that such a solution `v` with viscosity `nu` and one, `v₀`, with viscosity 0 differ by at most `C * √nu`, at
every point and at every time up to `T`. So they come together everywhere at once as `nu` goes to 0. `T` and `C` may
depend on the start, but not on `nu`. -/
theorem friction_to_zero_space {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ T > 0, (∀ nu ≥ 0, ∃ v p, PeriodicSolutionOn (Icc 0 T) nu u₀ v p) ∧
      ∃ C : ℝ, ∀ nu ≥ 0, ∀ v p v₀ p₀, PeriodicSolutionOn (Icc 0 T) nu u₀ v p →
        PeriodicSolutionOn (Icc 0 T) 0 u₀ v₀ p₀ → ∀ t ∈ Icc 0 T, ∀ x, ‖v x t - v₀ x t‖ ≤ C * √nu := by
  obtain ⟨T, hT, hex, C, -, hC⟩ := LeanBoard.Inviscid.inviscid_limit_3d_local hu₀
  exact ⟨T, hT, hex, C, fun nu hnu v p v₀ p₀ hv hv₀ => (hC hnu hv hv₀).2⟩

end ClayNavierStokes
