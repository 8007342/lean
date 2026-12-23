import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.PartialLcm
import LeanBoard.Proofs.Erdos269Infinite.FactorizationLcm

/-!
When the prime `p = a_N` arrives, the lcm gains the factor `p`, and once a larger `p' ∈ P` has
arrived too, it has gained `p * p'`.

Paper proof. `N ≠ 0`, because `a_0 = 1` is not prime (`1` is smooth and is the least smooth number).
Write `N = n + 1`; then `a_n < p < p'`, so by `factorization_partialLcm` the exponents of `p` and `p'`
in `L_N` are `Nat.log _ (a_n) = 0`, i.e. neither prime divides `L_N`. But `L_N ∣ L_{N+1+j}`, and
`p = a_N` divides `L_{N+1+j}`; if `p' ≤ a_{N+j}` then `p'` is some `a_i` with `i ≤ N + j`, so it
divides too. Pairwise coprime divisors multiply.

Mathlib: `Nat.Coprime.mul_dvd_of_dvd_of_dvd`, `Nat.Prime.coprime_iff_not_dvd`, `Nat.coprime_primes`,
`Nat.Prime.dvd_iff_one_le_factorization`, `Nat.log_of_lt`, `Finset.dvd_lcm`.
-/

namespace Erdos269

theorem tail_lcm_one_s1_1 (P : Set ℕ) (h : ∀ p ∈ P, Nat.Prime p) (h_inf : P.Infinite) {p N : ℕ}
  (hp : p ∈ P) (hN : a P N = p) (j : ℕ) (hp2 : Nat.Prime p) (h12 : p = a P N) :
  a P N ∣ partialLcm P (N + (1 : ℕ) + j) := by
  unfold partialLcm
  apply Finset.dvd_lcm
  simp [Finset.mem_range, Nat.lt_add_right]

end Erdos269
