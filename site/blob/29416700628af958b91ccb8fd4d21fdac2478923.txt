import Mathlib

/-!
# Example: a prime above every n

A tiny, fully proved theorem using Mathlib, so that the toolchain, the Mathlib cache and the
checker have one honest proof to accept. The statement it must match is in
`LeanBoard/Statements/ExistsPrimeGe.lean`.
-/

namespace LeanBoard

/-- Euclid: above every natural number there is a prime. -/
theorem exists_prime_ge (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime :=
  Nat.exists_infinite_primes n

end LeanBoard
