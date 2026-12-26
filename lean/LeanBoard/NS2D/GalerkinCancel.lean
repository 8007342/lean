import Mathlib
import LeanBoard.NS2D.Defs

/-! L5: the exact cancellations of the Galerkin system. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- **L5a:** `B_N` preserves reality and divergence-free conditions on `B_N`-supported real modes. -/
theorem galerkinNonlin_preserves (N : ℕ) {u w : Mode2}
    (huS : SupportedIn N u) (hwS : SupportedIn N w)
    (huR : IsRealMode u) (hwR : IsRealMode w) :
    SupportedIn N (galerkinNonlin N u w) ∧
    IsRealMode (galerkinNonlin N u w) ∧
    IsDivFreeMode (galerkinNonlin N u w) := by
  sorry

/-- **L5b:** Exact Galerkin energy cancellation: `Re ∑_{k ∈ B_N} ⟨B_N(u, w)(k), w(k)⟩ = 0`
whenever `u, w` are real, divergence-free, and supported in `B_N`. -/
theorem galerkin_energy_cancel (N : ℕ) {u w : Mode2}
    (huS : SupportedIn N u) (hwS : SupportedIn N w)
    (huR : IsRealMode u) (hwR : IsRealMode w)
    (huD : IsDivFreeMode u) (hwD : IsDivFreeMode w) :
    (∑ k ∈ freqBox N, vecInner (galerkinNonlin N u w k) (w k)).re = 0 := by
  sorry

/-- **L5c:** Exact 2D Galerkin enstrophy cancellation (zero vortex stretching in 2D):
`Re ∑_{k ∈ B_N} |k|² ⟨B_N(u, u)(k), u(k)⟩ = 0` for real divergence-free `u` supported in `B_N`. -/
theorem galerkin_enstrophy_cancel (N : ℕ) {u : Mode2}
    (huS : SupportedIn N u) (huR : IsRealMode u) (huD : IsDivFreeMode u) :
    (∑ k ∈ freqBox N, (freqNormSq k : ℂ) * vecInner (galerkinNonlin N u u k) (u k)).re = 0 := by
  sorry

/-- **L5d:** Exact `H²` top-order cancellation:
`Re ∑_{k ∈ B_N} ⟨B_N(u, Δ u)(k), (Δ u)(k)⟩ = 0` for real divergence-free `u` supported in `B_N`.
This is the exact cancellation that eliminates the `‖u‖_{H²}⁴` Riccati term in L8. -/
theorem galerkin_H2_top_cancel (N : ℕ) {u : Mode2}
    (huS : SupportedIn N u) (huR : IsRealMode u) (huD : IsDivFreeMode u) :
    (∑ k ∈ freqBox N, vecInner (galerkinNonlin N u (laplacianMode u) k) (laplacianMode u k)).re = 0 := by
  sorry

end LeanBoard.NS2D
