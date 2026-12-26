import Mathlib
import LeanBoard.NS2D.GalerkinCancel

/-! L6: the Galerkin system has a solution for all time. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- **L6:** Global existence and uniqueness of the finite-dimensional Galerkin ODE on `[0, ∞)`
(via Picard–Lindelöf + energy bound `L5b`, preventing finite-time blowup). -/
theorem galerkin_global_ode (N : ℕ) {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2}
    (hu₀R : IsRealMode u₀) (hu₀D : IsDivFreeMode u₀) :
    ∃ u : ℝ → Mode2, IsGalerkinSol N nu u₀ u := by
  sorry

end LeanBoard.NS2D
