import Mathlib
import LeanBoard.NS2D.AprioriHm

/-! L10: bounds for the time derivatives.
Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- **L10:** Uniform-in-`N` bounds on arbitrary time derivatives `∂ₜ^j u_N` in `H^m` on `[0, T]`
(differentiating the Galerkin ODE inductively in `j`, using L3c and L9). -/
theorem galerkin_time_deriv_bound {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : RapidDecay u₀)
    (j m : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      ∀ t ∈ Icc 0 T,
        sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => u τ k i) (Ici 0) t) ≤ M := by
  sorry

end LeanBoard.NS2D
