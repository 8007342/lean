import Mathlib

/-!
# Statement: Mertens' third theorem

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
F. Mertens, 1874, with an unspecified constant (it is `exp (-γ)`, with Euler's constant `γ`). Stated for this project,
after problem 11 in `openspec/changes/millennium-program/plan.md`.
-/

open Filter Topology

namespace Mertens

/-- The product of `1 - 1 / p` over the primes `p ≤ x`, times `log x`, tends to a positive number as `x` grows. -/
theorem mertens_third : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun x : ℝ => Real.log x * ∏ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))) atTop (𝓝 c) := by
  sorry

end Mertens
