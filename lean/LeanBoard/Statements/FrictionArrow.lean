import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Statement: friction gives time its direction

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics: it follows from the decay of the energy. Stated for this project, with the definitions of the Clay
statements and a set of times. It is not the prize problem: the flow is assumed.
-/

open Set

namespace ClayNavierStokes

/-- **Friction gives time its direction.** Film a smooth flow with friction (viscosity `ν > 0`) and without outside
force, which repeats with period 1 in every direction, from the time 0 to the time `T`. Run the film backwards: at the
time `t` you see the picture from the time `T - t`, and everything moves the other way. **If what you see obeys the
equations too, with the same friction and with any pressure `q` at all, then nothing was stirred in the first place:**
the whole fluid moves with one constant velocity `c`, at all times from 0 to `T`.

So the equations can tell in which direction a film of a stirred fluid runs. The reason is our theorem `comes_to_rest`:
friction uses up the stirring. Forwards, there is less of it at the end than at the start. If the film were right
backwards too, there would be less of it at the start than at the end. Both can be true only if there is none.

Without friction it is the other way round: there every film can run backwards (`film_backwards`). This theorem holds in
every dimension, so in the plane and in space. The flow is given: it is not shown that one exists up to the time `T`. -/
theorem friction_arrow {n : ℕ} {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Space n → Space n}
    {v : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ} (hsol : PeriodicSolutionOn (Icc 0 T) nu u₀ v p)
    (hback : PeriodicSolutionOn (Icc 0 T) nu (fun x => -v x T) (fun x t => -v x (T - t)) q) :
    ∃ c, ∀ t ∈ Icc 0 T, ∀ x, v x t = c := by
  sorry

end ClayNavierStokes
