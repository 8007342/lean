import Mathlib
import LeanBoard.NS2D.AprioriH2

/-! L9: every H^m bound that does not depend on N.
Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- **L9:** Uniform-in-`N` `L^∞_t H^m_x ∩ L²_t H^{m+1}_x` bound for every `m ≥ 2` by induction on `m`
(using L3c tame product, L8 base case, and linear Grönwall). -/
theorem galerkin_Hm_bound {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : RapidDecay u₀)
    (m : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq (m : ℝ) (u t) ≤ M) ∧
      (∫ t in Icc 0 T, sobolevNormSq ((m + 1 : ℕ) : ℝ) (u t)) ≤ M := by
  sorry

end LeanBoard.NS2D
