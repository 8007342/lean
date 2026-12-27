import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Statement: without friction, the film of a flow can run backwards

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics, and an old remark: the equations of Euler (1757) do not change if time and velocity change
their signs together. Stated for this project, with the definitions of the Clay statements and a set of times. This is
not the prize problem, which is about flows with friction in space.
-/

open Set

namespace ClayNavierStokes

/-- **Without friction, the film can run backwards.** Film a smooth flow without friction (viscosity `ν = 0`) and
without outside force, which repeats with period 1 in every direction, from the time 0 to the time `T`. Now run the film
backwards. At the time `t` you see the picture from the time `T - t`, and everything moves the other way. **What you see
is again a flow that obeys the same equations,** with the same pressure as in the picture. It starts with the last
picture of the film. The equations cannot tell in which direction the film runs.

With friction it is not so. A flow with friction comes to rest (`comes_to_rest`), and run backwards it would stir itself
up. Our test `reversed_shear_not_ns` in `LeanBoard/EulerReverse/Test.lean` has a flow whose film run
backwards breaks the equations. More is true: with friction, a film that obeys the equations in both directions shows a
flow in which nothing is stirred (`only_rest_reverses` in `LeanBoard/EulerReverse/Friction.lean`). Friction gives time
its direction.

This holds in every dimension, so in the plane and in space. The flow is given: it is not shown that one exists up to
the time `T`. -/
theorem film_backwards {n : ℕ} {T : ℝ} (hT : 0 < T) {u₀ : Space n → Space n}
    {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} (hsol : PeriodicSolutionOn (Icc 0 T) 0 u₀ v p) :
    PeriodicSolutionOn (Icc 0 T) 0 (fun x => -v x T) (fun x t => -v x (T - t)) (fun x t => p x (T - t)) := by
  sorry

end ClayNavierStokes
