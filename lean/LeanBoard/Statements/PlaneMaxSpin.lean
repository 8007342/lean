import LeanBoard.Defs.Vorticity

/-!
# Statement: in the plane, the greatest spin never grows

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics: the maximum principle for the vorticity equation in the plane. Known in Lean too, in other forms: Tau
Ceti (https://github.com/TauCetiProject/TauCeti) has the case without friction in the whole plane, and open-math-agents
uses such a bound inside a proof for viscosity 1. Here it is stated for flows that repeat, for every viscosity `ν ≥ 0`.
It is about the plane, so it is not the prize problem, which is about space.
-/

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
  sorry

end ClayNavierStokes
