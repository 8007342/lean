import LeanBoard.Defs.Erdos889

/-!
# For `t ≥ 2`, `2 ^ (2 * t) - 1` has two different prime factors

Paper proof. `2 ^ (2 * t) - 1 = (2 ^ t + 1) * (2 ^ t - 1)`, and both factors exceed 1. Take a
prime `p ∣ 2 ^ t + 1` and a prime `q ∣ 2 ^ t - 1`. If `p = q`, then `p` divides the difference 2,
so `p = 2`, but `2 ^ t + 1` is odd.

The bound is sharp: `2 ^ 2 - 1 = 3`.

Confirmed names: `Nat.exists_prime_and_dvd`, `Nat.sq_sub_sq`, `Nat.dvd_sub`,
`Nat.prime_dvd_prime_iff_eq`.
-/

namespace Erdos889

theorem exists_two_primes_dvd_two_pow_even_sub_one {t : ℕ} (ht : 2 ≤ t) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ 2 ^ (2 * t) - 1 ∧ q ∣ 2 ^ (2 * t) - 1 := by
  sorry

end Erdos889
