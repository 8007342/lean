import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.Stability.ContinuousDep

/-!
# Nearby starts stay near, for a while

The proof is by Antigravity (Google), in `LeanBoard/Stability/ContinuousDep.lean`. Subtract the two equations. Pressure
does no work on the difference, the flow `v` only carries it along, and friction makes it smaller. One term is left, in
which the difference meets the slope of `w`, and it is at most `G` times the squared difference. Grönwall's inequality
does the rest. Claude (Anthropic) attacked the proof; the hostile tests are in `LeanBoard/Stability/Attack.lean`.
-/

open Set MeasureTheory LeanBoard

namespace ClayNavierStokes

/-- **Nearby starts stay near, for a while.** Take two flows with the same viscosity (friction) `ν ≥ 0`, without outside
force, which repeat with period 1 in every direction and are smooth from the time 0 to the time `T`. They start as `u₀`
and `w₀`. Measure how far apart they are by the integral over one box of the squared difference of their velocities. Let
`G` be a number that the slope of the flow `w` never exceeds: the size of its first derivative, at every place and time.
**Then at the time `t` this distance is at most `e^(2Gt)` times what it was at the start.**

So the start decides the flow, and a start that is known well enough gives the flow as well as we like, up to a chosen
time. That is why a weather forecast is possible for a while. The factor grows with time, and quickly for a steep flow.
That is why a forecast fades. It really happens: in our test `drift_shear_grows` (`LeanBoard/Stability/Test.lean`) a
change as small as you like grows to an ordinary size, only later if it is smaller.

If the two starts are equal, the distance stays 0 up to the time `T`: this is uniqueness. The bound `G` is needed for
one of the two flows only. The theorem holds in every dimension, with and without friction, and for a large distance
too. The two flows are given: it is not shown that they exist up to the time `T`. -/
theorem nearby_starts {n : ℕ} {nu T G : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ w₀ : Space n → Space n}
    {v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ}
    (hv : PeriodicSolutionOn (Icc 0 T) nu u₀ v p) (hw : PeriodicSolutionOn (Icc 0 T) nu w₀ w q)
    (hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G) :
    ∀ t ∈ Icc 0 T,
      ∫ x in {x : Space n | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖v x t - w x t‖ ^ 2 ≤
        Real.exp (2 * G * t) * ∫ x in {x : Space n | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x - w₀ x‖ ^ 2 :=
  Stability.continuous_dep_periodicOn hnu hT hv hw hG

end ClayNavierStokes
