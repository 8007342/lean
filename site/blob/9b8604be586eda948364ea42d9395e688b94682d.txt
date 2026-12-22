import Mathlib

/-!
# Statement: a zero-free region of the zeta function to the left of `Re s = 1`

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Classical, in a weak form: de la Vallée-Poussin's region has the first power of the logarithm, this one the ninth.
Stated for this project, on the way to problem 14 in `openspec/changes/millennium-program/plan.md`.
-/

namespace ZeroFreeRegion

/-- There is `c > 0` such that the Riemann zeta function has no zero `s` with `|Im s| ≥ 3` and
`Re s ≥ 1 - c / (log |Im s|) ^ 9`. -/
theorem zero_free_region : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 3 ≤ |s.im| → 1 - c / Real.log |s.im| ^ 9 ≤ s.re →
    riemannZeta s ≠ 0 := by
  sorry

end ZeroFreeRegion
