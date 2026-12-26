import Mathlib
import LeanBoard.NS2D.Defs

/-! L3: Fourier coefficients in Sobolev spaces of the torus. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- **L3a:** 2D lattice summability: `∑_{k ∈ ℤ²} (1 + |k|²)^{-2} < ∞` (gives `H²(𝕋²) ↪ L^∞(𝕋²)`). -/
theorem summable_sobolevWeight_neg_two :
    Summable fun k : Freq => sobolevWeight k ^ (-2 : ℝ) := by
  sorry

/-- **L3b:** `H²` embeds into `ℓ¹` Fourier coefficients (`∑_k |u(k)| ≤ C ‖u‖_{H²}`). -/
theorem l1_le_H2 {u : Mode2} (hu : MemH 2 u) :
    ∃ C : ℝ, 0 < C ∧ (∑' k : Freq, Real.sqrt (vecNormSq (u k))) ^ 2 ≤ C * sobolevNormSq 2 u := by
  sorry

/-- **L3c:** Tame Moser product estimate on `H^r(𝕋²)` for `r ≥ 2` (15-line Cauchy–Schwarz on Fourier modes):
`‖(u · ∇) w‖_{H^r}² ≤ C_r (‖u‖_{H²}² ‖w‖_{H^{r+1}}² + ‖u‖_{H^r}² ‖w‖_{H³}²)`. -/
theorem advectMode_tame_bound (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ u w : Mode2, MemH (r + 1 : ℝ) u → MemH (r + 1 : ℝ) w →
      MemH (r : ℝ) (advectMode u w) ∧
      sobolevNormSq (r : ℝ) (advectMode u w) ≤
        C * (sobolevNormSq 2 u * sobolevNormSq (r + 1 : ℝ) w +
             sobolevNormSq (r : ℝ) u * sobolevNormSq 3 w) := by
  sorry

end LeanBoard.NS2D
