import LeanBoard.Proofs.ZeroFreeRegion.LogBound

namespace ZeroFreeRegion

/-- Close to the line `Re s = 1`, the derivative of zeta is at most a constant times `(log |Im s|) ^ 2`. -/
theorem norm_deriv_zeta_le_log_sq : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 3 ≤ |s.im| → 1 - 1 / (16 * Real.log |s.im|) ≤ s.re →
    s.re ≤ 2 → ‖deriv riemannZeta s‖ ≤ C * Real.log |s.im| ^ 2 := by
  sorry

end ZeroFreeRegion
