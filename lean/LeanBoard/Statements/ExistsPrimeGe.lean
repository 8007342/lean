import Mathlib

/-!
# Statement: a prime above every n

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Source: this repository (toolchain smoke test).
-/

namespace LeanBoard

/-- Euclid: above every natural number there is a prime. -/
theorem exists_prime_ge (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := by
  sorry

end LeanBoard
