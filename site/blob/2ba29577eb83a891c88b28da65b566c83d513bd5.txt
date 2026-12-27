import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.NS3D.Defs

/-!
# The definition of the board and the ones of the proof

The statements use one definition with a set of times, `PeriodicSolutionOn`. The proofs were written with one definition for
`0 ≤ t ≤ T` and one for `0 ≤ t < T`. Here they are the same, condition by condition.
-/

open Set ClayNavierStokes

namespace LeanBoard.NS3D

/-- The definition of the statement and the one used in the proof say the same for `0 ≤ t ≤ T`. -/
theorem periodicSolutionOn_Icc {nu T : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} :
    PeriodicSolutionOn (Icc 0 T) nu u₀ v p ↔ LocalNavierStokesPeriodic nu T u₀ v p :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- They say the same for `0 ≤ t < T`. -/
theorem periodicSolutionOn_Ico {nu T : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} :
    PeriodicSolutionOn (Ico 0 T) nu u₀ v p ↔ HalfOpenNavierStokesPeriodic nu T u₀ v p :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

end LeanBoard.NS3D
