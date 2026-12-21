import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.PartialLcm
import LeanBoard.Proofs.Erdos269Infinite.FactorizationLcm

/-!
Two fixed primes `r ≠ s` of `P` make the lcm grow quadratically after `p = a_N`.

Paper proof. As in `tail_lcm_one`, `N = n + 1` with `a_n < p`. Let `m = a_{N+j} ≥ p` and
`D = L_{N+1+j} / L_N`, an integer. By `factorization_partialLcm` the exponent of `r` in `D` is
`I - i`, where `I = Nat.log r m` and `i = Nat.log r a_n ≤ I`; likewise `J - k` for `s`; and the
exponent of `p` in `D` is at least `1`. As `r, s, p` are distinct primes,
`r ^ (I - i) * s ^ (J - k) * p ∣ D`. Now `m < r ^ (I + 1) = r ^ (I - i) * r * r ^ i` and
`r ^ i ≤ a_n < p`, so `m ≤ r ^ (I - i) * r * p`; likewise `m ≤ s ^ (J - k) * s * p`. Multiply:
`m ^ 2 ≤ r ^ (I - i) * s ^ (J - k) * r * s * p ^ 2 ≤ D * (r * s * p)`. Multiply by `L_N`.

Mathlib: `Nat.lt_pow_succ_log_self`, `Nat.pow_log_le_self`, `Nat.log_mono_right`,
`Nat.factorization_div`, `Nat.Prime.pow_dvd_iff_le_factorization`, `Nat.coprime_primes`,
`Nat.Coprime.pow`, `Nat.Coprime.mul_dvd_of_dvd_of_dvd`, `Nat.le_of_dvd`.
-/

namespace Erdos269

theorem tail_lcm_two (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite)
    {r s p N : ℕ} (hr : r ∈ P) (hs : s ∈ P) (hp : p ∈ P) (hrs : r ≠ s) (hrp : r < p) (hsp : s < p)
    (hN : a P N = p) (j : ℕ) :
    partialLcm P N * a P (N + j) ^ 2 ≤ r * s * p * partialLcm P (N + 1 + j) := by
  sorry

end Erdos269
