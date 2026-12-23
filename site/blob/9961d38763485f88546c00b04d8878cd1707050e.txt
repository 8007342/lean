import Mathlib

/-!
# Statement: the zero-free region of de la Vallée-Poussin

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
C.-J. de la Vallée-Poussin, 1899, with an unspecified constant. Stated for this project (problem 14 in
`openspec/changes/millennium-program/plan.md`).
-/

namespace ClassicalZeroFree

/-- There is `c > 0` such that the Riemann zeta function has no zero `s` with `|Im s| ≥ 3` and
`Re s ≥ 1 - c / log |Im s|`. -/
theorem classical_zero_free_region : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 3 ≤ |s.im| → 1 - c / Real.log |s.im| ≤ s.re →
    riemannZeta s ≠ 0 := by
  sorry

end ClassicalZeroFree
