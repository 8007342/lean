import LeanBoard.Defs.Vorticity
import LeanBoard.PlaneSpin.MaxSpin

/-!
# In the plane, the greatest spin never grows

The proof is by Antigravity (Google), in `LeanBoard/PlaneSpin/MaxSpin.lean`. In the plane, the spin solves
`∂ₜω + (v · ∇)ω = ν Δω`, with no term that could make it stronger. So the square of `ω - c`, where `c` is the middle
between `m` and `M`, obeys a maximum principle. Here we only start the clock at the time `s` instead of 0.
Claude (Anthropic) attacked the proof; the hostile tests are in `LeanBoard/PlaneSpin/Attack.lean`.
-/

open LeanBoard

namespace ClayNavierStokes

/-- **In the plane, the greatest spin never grows.** Take a smooth flow in the plane, without outside force, which
repeats with period 1 in both directions. Its viscosity (friction) `ν` may be any number from 0 on. The *vorticity* `ω`
says how fast the fluid spins at a place; its sign says in which sense. Let `m` and `M` be two numbers such that at some
time `s` the spin is between `m` and `M` at every place. Then it is between `m` and `M` at every place and at every
later time `t`.

Think of the spin as a temperature. Friction spreads it out, as heat spreads: the hottest spot only cools, and the
coldest only warms. Without friction the spin is only carried around with the fluid. At one single place it can still
grow, when stronger spin arrives from elsewhere; so the bounds must hold everywhere at the time `s`.

**In space this is false.** There a flow can stretch its own spin and make it stronger. Our own test has an exact flow
without friction whose spin grows beyond every bound: `stretch_spin` in `LeanBoard/HeightIndep/Test.lean`.

The theorem speaks about a given flow for all times. It does not say that there is one. Two other theorems
say that: `plane_global_regularity` for `ν > 0`, and `euler_plane_global` for `ν = 0`. -/
theorem plane_max_spin {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space 2 → Space 2}
    {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {m M : ℝ}
    (h : ∀ x, m ≤ vorticity (v · s) x ∧ vorticity (v · s) x ≤ M) :
    ∀ x, m ≤ vorticity (v · t) x ∧ vorticity (v · t) x ≤ M := by
  intro x
  have h1 := PlaneSpin.plane_spin_range_preserved hnu ((h 0).1.trans (h 0).2) (PlaneSpin.nsPeriodic_shift hs hv) h
    (t - s) (sub_nonneg.2 hst) x
  simpa only [add_sub_cancel] using h1

end ClayNavierStokes
