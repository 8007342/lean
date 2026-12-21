import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.PartialLcm

/-!
For `q ∈ P`, the exponent of `q` in `lcm(a₀, ..., a_n)` is `⌊log_q a_n⌋`.

Paper proof. Let `e = Nat.log q (a P n)`. Then `q ^ e ≤ a P n` and `q ^ e` is smooth, so it is some
`a P i`, with `i ≤ n` by monotonicity; hence `q ^ e ∣ lcm`. Conversely, if `q ^ (e + 1)` divided the
lcm, it would divide some `a P i` with `i ≤ n` (a prime power dividing a finite lcm divides one of
its members: induct over the finset, using the factorization of a binary lcm), so
`q ^ (e + 1) ≤ a P i ≤ a P n`, against the definition of `e`.

Mathlib: `Nat.pow_log_le_self`, `Nat.lt_pow_succ_log_self`, `Finset.dvd_lcm`, `Finset.lcm_insert`,
`Nat.factorization_lcm`, `Nat.Prime.pow_dvd_iff_le_factorization`, `Nat.Prime.dvd_of_dvd_pow`.
-/

namespace Erdos269

theorem factorization_partialLcm (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite)
    {q : ℕ} (hq : q ∈ P) (n : ℕ) :
    (partialLcm P (n + 1)).factorization q = Nat.log q (a P n) := by
  sorry

end Erdos269
