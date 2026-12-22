import LeanBoard.Proofs.ZeroFreeRegion.DerivBound
import LeanBoard.Proofs.ZeroFreeRegion.LowerBound

namespace ZeroFreeRegion

/-- There is `c > 0` such that the Riemann zeta function has no zero `s` with `|Im s| ≥ 3` and
`Re s ≥ 1 - c / (log |Im s|) ^ 9`. -/
theorem zero_free_region : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 3 ≤ |s.im| → 1 - c / Real.log |s.im| ^ 9 ≤ s.re →
    riemannZeta s ≠ 0 := by
  sorry

end ZeroFreeRegion
