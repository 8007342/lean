import LeanBoard.Defs.Mirror
import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.Mirror.Symmetry

/-!
# A mirror symmetry stays, and the mirror is a wall

The proof is by Antigravity (Google), in `LeanBoard/Mirror/Symmetry.lean`: the mirror picture of a solution is a
solution (`mirror_solution`), and two solutions with the same start are equal. The same plan is in the earlier Lean
proof `mirror_invariant` in https://github.com/chubbybrookloachh/navier-stokes-lean (24 November 2026), for dimension 3,
`ν > 0` and the mirror `x₃ = 0`. Claude (Anthropic) attacked the proof; the hostile tests are in
`LeanBoard/Mirror/Attack.lean`.
-/

open Set LeanBoard

namespace ClayNavierStokes

/-- The mirror of the statement is the mirror of the proof. -/
private lemma mirror_eq {n : ℕ} (k : Fin n) (x : Space n) : mirror k x = Mirror.mirror k x := by
  ext i
  rw [Mirror.mirror_apply]
  rfl

/-- **A mirror symmetry stays, and the mirror is a wall.** Take a smooth flow without outside force, which repeats with
period 1 in every direction, from the time 0 to the time `T`. Its viscosity (friction) `ν` may be any number from 0 on.
Choose one direction `k`. At the start, let the flow be its own mirror picture: at the mirror picture of a point, the
velocity is the mirror picture of the velocity at that point. **Then it is so at every time up to `T`. And nothing flows
through the planes `x_k = 0` and `x_k = 1/2`: there, the velocity has no part across the plane.**

So each of the two planes acts as a wall that lets the fluid slide along it, and does not brake it (`wall_lets_slide` in
`LeanBoard/Mirror/Attack.lean`). A fluid with friction sticks to a real wall; that is another condition. There are two
walls, though we asked for one mirror, because the flow repeats: a point with `x_k = 1/2` and its mirror picture, with
`x_k = -1/2`, have the same velocity.

Why does the symmetry stay? The mirror picture of the flow obeys the same equations and has the same start. But a start
has only one flow. So the flow and its mirror picture are the same.

The theorem speaks of the velocity on the walls. It does not speak of the paths of the drops, so "no drop ever crosses
the wall" is not claimed. The flow is given: it is not shown that one exists up to the time `T`. -/
theorem mirror_walls {n : ℕ} (k : Fin n) {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space n → Space n}
    {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} (hsol : PeriodicSolutionOn (Icc 0 T) nu u₀ v p)
    (hstart : ∀ x, u₀ (mirror k x) = mirror k (u₀ x)) :
    ∀ t ∈ Icc 0 T,
      (∀ x, v (mirror k x) t = mirror k (v x t)) ∧ ∀ x : Space n, x k = 0 ∨ x k = 1 / 2 → v x t k = 0 := by
  simp only [mirror_eq] at hstart ⊢
  have h := Mirror.mirror_symmetry_preserved k hnu hT hsol hstart
  exact fun t ht => ⟨h.1 t ht, h.2 t ht⟩

end ClayNavierStokes
