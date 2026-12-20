import LeanBoard.Proofs.Erdos889V0Gt1.NeThreePow

/-!
# For `m ≥ 5`, `2 ^ m + 1` has a prime factor other than 2 and 3

Paper proof. If every prime factor of `2 ^ m + 1` were 3, then `2 ^ m + 1` would be a power of 3
(`Nat.eq_prime_pow_of_unique_prime_dvd`), against `two_pow_add_one_ne_three_pow`. So some prime
factor `q ≠ 3` exists, and `q ≠ 2` because `2 ^ m + 1` is odd.

No parity of `m` is needed. The bound is sharp: `2 ^ 3 + 1 = 9`.

Confirmed names: `Nat.eq_prime_pow_of_unique_prime_dvd`, `dvd_pow_self`.
-/

namespace Erdos889

theorem exists_prime_dvd_two_pow_add_one {m : ℕ} (hm : 5 ≤ m) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2 ^ m + 1 := by
  sorry

end Erdos889
