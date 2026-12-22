import LeanBoard.Proofs.ZeroFreeRegion.LogBound

namespace ZeroFreeRegion

/-- To the right of `Re s = 1`, zeta is not too small: the inequality `3 + 4 cos θ + cos 2θ ≥ 0` at work. -/
theorem lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| → 1 < s.re → s.re ≤ 2 →
    c * (s.re - 1) ^ 3 ≤ ‖riemannZeta s‖ ^ 4 * Real.log |s.im| := by
  sorry

end ZeroFreeRegion
