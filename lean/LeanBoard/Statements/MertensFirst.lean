import Mathlib

/-!
# Statement: Mertens' first theorem

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
F. Mertens, 1874, with an unspecified constant. Stated for this project (problem 11 in
`openspec/changes/millennium-program/plan.md`).
-/

namespace Mertens

/-- The sum of `log p / p` over the primes `p ≤ x` differs from `log x` by at most a constant, for all `x ≥ 1`. -/
theorem mertens_first : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p - Real.log x| ≤ C := by
  sorry

end Mertens
