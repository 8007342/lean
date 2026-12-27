import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.Curl
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Statement: the helicity of a periodic flow in space without friction does not change

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`. Known mathematics (Moreau 1961, Moffatt
1969). Stated for this project, with the definitions of the Clay statements in dimension 3, a set of times and
viscosity 0. This is not the prize problem, which is about viscosity above 0. It is a law for a smooth flow that is
given; it does not say how long a smooth flow lasts.
-/

open Set MeasureTheory

namespace ClayNavierStokes

/-- **The helicity does not change.** Let a smooth periodic solution in space be given for the times `0 ≤ t ≤ T`, with
viscosity 0 and without outside force. At each time, multiply the velocity and the spin at every point (the inner
product) and take the integral over one box. This number, the helicity, is the same at every time `t` as at the time 0.
It can be positive, negative or 0. The `0` after `Icc 0 T` is the viscosity. -/
theorem helicity_conserved {T : ℝ} (hT : 0 < T) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Icc 0 T) 0 u₀ v p) : ∀ t ∈ Icc 0 T,
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x t) (curl (v · t) x) =
      ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x 0) (curl (v · 0) x) := by
  sorry

end ClayNavierStokes
