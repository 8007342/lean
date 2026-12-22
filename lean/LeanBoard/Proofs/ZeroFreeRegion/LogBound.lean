import LeanBoard.Proofs.ZetaZeros.Growth

namespace ZeroFreeRegion

/-- Close to the line `Re s = 1`, zeta is at most a constant times `log |Im s|`. -/
theorem norm_zeta_le_log : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ |s.im| → 1 - 1 / (4 * Real.log |s.im|) ≤ s.re → s.re ≤ 3 →
    ‖riemannZeta s‖ ≤ C * Real.log |s.im| := by
  sorry

end ZeroFreeRegion
