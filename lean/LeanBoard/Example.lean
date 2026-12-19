import Mathlib

/-!
# Example

A tiny, fully proved theorem using Mathlib. It exists so the toolchain,
the Mathlib cache and the export script (`#print axioms`) have one
sorry-free declaration to check.
-/

namespace LeanBoard

/-- Euclid: above every natural number there is a prime. -/
theorem exists_prime_ge (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime :=
  Nat.exists_infinite_primes n

end LeanBoard
