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
  have h4 : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have h2 : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
  have hf : 2 ^ (2 * t) - 1 = (2 ^ t + 1) * (2 ^ t - 1) := by
    rw [← Nat.sq_sub_sq, ← pow_mul, mul_comm t 2, one_pow]
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := 2 ^ t + 1) (by omega)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := 2 ^ t - 1) (by omega)
  refine ⟨p, q, hp, hq, ?_, hf ▸ hpd.mul_right _, hf ▸ hqd.mul_left _⟩
  rintro rfl
  have h := Nat.dvd_sub hpd hqd
  have e : 2 ^ t + 1 - (2 ^ t - 1) = 2 := by omega
  rw [e, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] at h
  subst h
  omega

end Erdos889
