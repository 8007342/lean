import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.Curl

/-!
# Statement: spin can grow without end, and still nothing breaks

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics. The flow is of a kind credited to DiPerna and Majda (1987). Yudovich (2000,
https://doi.org/10.1063/1.1287066) is credited with the growth of its vorticity without end. For both see Bardos and
Titi (2010, https://doi.org/10.3934/dcdss.2010.3.185). Stated for this project, with the definitions of the Clay
statements. It is not the prize problem, which is about viscosity above 0.
-/

namespace ClayNavierStokes

/-- **Spin can grow without end, and still nothing breaks.** There is a flow in space without friction (viscosity 0) and
without outside force, which repeats with period 1 in every direction and is smooth for all times from 0 on. **At
every time `t ≥ 0` its spin is at least `4π²t` at some place, and nowhere more than `4π²(t + 1)`.**

The spin is the length of the *vorticity* `curl v`: twice the speed with which the fluid turns at that place. So as time
goes on, the greatest spin passes every bound. But at each single time it is finite, and the flow is smooth. It would be
a breakdown if something became infinite at a finite time. That does not happen here. The criterion of Beale, Kato and
Majda (`beale_kato_majda`) gives a condition that is enough: a flow goes on smoothly past a time if the integral of its
greatest spin up to that time is finite. Here that integral is finite up to every time.

How does the spin grow? Layers of fluid slide over each other and pull a pattern of up and down into thinner and thinner
stripes. The speed does not grow. In the plane this cannot happen: there the greatest spin never grows
(`plane_max_spin`).

This is one flow, and it has no friction. The prize problem asks about flows with friction, and about every smooth
start. This theorem does not answer it. It only shows that "the spin grows" does not mean "the flow breaks". -/
theorem spin_grows_smooth : ∃ (u₀ : Space 3 → Space 3) (v : Space 3 → ℝ → Space 3) (p : Space 3 → ℝ → ℝ),
    NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p ∧
      ∀ t ≥ 0, (∃ x, 4 * Real.pi ^ 2 * t ≤ ‖curl (v · t) x‖) ∧ ∀ x, ‖curl (v · t) x‖ ≤ 4 * Real.pi ^ 2 * (t + 1) := by
  sorry

end ClayNavierStokes
