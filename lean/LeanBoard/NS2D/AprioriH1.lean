import Mathlib
import LeanBoard.NS2D.GalerkinCancel

/-! L7: energy and enstrophy bounds that do not depend on N. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- **L7:** Uniform-in-`N` energy (`H⁰`) and enstrophy (`H¹`, `L²_t H²_x`) bounds from `L5b` and `L5c`. -/
theorem galerkin_energy_enstrophy {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : MemH 1 u₀)
    {N : ℕ} {u : ℝ → Mode2} (hsol : IsGalerkinSol N nu u₀ u) (T : ℝ) (hT : 0 ≤ T) :
    (∀ t ∈ Icc 0 T, sobolevNormSq 1 (u t) ≤ sobolevNormSq 1 u₀) ∧
    (∫ t in Icc 0 T, sobolevNormSq 2 (u t)) ≤
      (1 + T) * sobolevNormSq 1 u₀ + sobolevNormSq 1 u₀ / (2 * nu) := by
  sorry

end LeanBoard.NS2D
