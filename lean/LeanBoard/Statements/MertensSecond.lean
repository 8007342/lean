import Mathlib

/-!
# Statement: Mertens' second theorem

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
F. Mertens, 1874, with unspecified constants. Stated for this project, as the next step after `MertensFirst`.
-/

namespace Mertens

/-- There is a number `M` such that the sum of `1 / p` over the primes `p ≤ x` is `log (log x) + M`, up to an error
of at most `C / log x`, for all `x ≥ 2`. -/
theorem mertens_second : ∃ M C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, 1 / (p : ℝ) - Real.log (Real.log x) - M| ≤ C / Real.log x := by
  sorry

end Mertens
