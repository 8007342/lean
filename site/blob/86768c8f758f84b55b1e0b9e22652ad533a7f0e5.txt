import LeanBoard.Defs.Erdos889

/-!
# An even number is a power of two or has two different prime factors

Paper proof. By `Nat.eq_two_pow_or_exists_odd_prime_and_dvd`, `x` is a power of two or has an odd
prime factor `q`. In the second case 2 and `q` are different primes dividing `x`.

`x = 0` is covered: every prime divides 0.

Confirmed names: `Nat.eq_two_pow_or_exists_odd_prime_and_dvd`, `Nat.prime_two`.
-/

namespace Erdos889

theorem eq_two_pow_or_two_primes_of_even {x : ℕ} (hx : 2 ∣ x) :
    (∃ a : ℕ, x = 2 ^ a) ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x ∧ q ∣ x := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd x with h | ⟨q, hq, hqx, ho⟩
  · exact Or.inl h
  · exact Or.inr ⟨2, q, Nat.prime_two, hq, by rintro rfl; exact absurd ho (by decide), hx, hqx⟩

end Erdos889
