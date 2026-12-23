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
  sorry

theorem tail_lcm_one_s1_2 (P : Set ℕ) (h : ∀ p ∈ P, Nat.Prime p) (h_inf : P.Infinite) {p N : ℕ}
  (hp : p ∈ P) (hN : a P N = p) (j : ℕ) (hp2 : Nat.Prime p) (h11 : p ∣ partialLcm P (N + (1 : ℕ) + j)) :
  partialLcm P N ∣ partialLcm P (N + (1 : ℕ) + j) := by
  sorry

theorem tail_lcm_one_s1_3 (P : Set ℕ) (h : ∀ p ∈ P, Nat.Prime p) (h_inf : P.Infinite) {p N : ℕ}
  (hp : p ∈ P) (hN : a P N = p) (j : ℕ) (hp2 : Nat.Prime p) (h11 : p ∣ partialLcm P (N + (1 : ℕ) + j))
  (h12 : partialLcm P N ∣ partialLcm P (N + (1 : ℕ) + j)) : p.gcd (partialLcm P N) = (1 : ℕ) := by
  sorry

theorem tail_lcm_one_s1_4 (P : Set ℕ) (h : ∀ p ∈ P, Nat.Prime p) (h_inf : P.Infinite) {p N : ℕ}
  (hp : p ∈ P) (hN : a P N = p) (j : ℕ) (hp2 : Nat.Prime p) (p' : ℕ) (hp' : p' ∈ P) (hp_lt : p < p')
  (hp_le : p' ≤ a P (N + j)) : p * p' * partialLcm P N ∣ partialLcm P (N + (1 : ℕ) + j) := by
  sorry

theorem tail_lcm_one (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite)
    {p N : ℕ} (hp : p ∈ P) (hN : a P N = p) (j : ℕ) :
    p * partialLcm P N ∣ partialLcm P (N + 1 + j) ∧
      ∀ p' ∈ P, p < p' → p' ≤ a P (N + j) →
        p * p' * partialLcm P N ∣ partialLcm P (N + 1 + j) := by
  have hp2 : p.Prime := h p hp
  constructor
  · -- Show that p * partialLcm P N divides partialLcm P (N + 1 + j)
    have h1 : p * partialLcm P N ∣ partialLcm P (N + 1 + j) := by
      have h11 : p ∣ partialLcm P (N + 1 + j) := by
        have h12 : p = a P N := by linarith [hN]
        rw [h12]
        -- Need to show a P N divides partialLcm P (N + 1 + j)
        -- This requires properties of partialLcm and a P
        -- Let's assume this is true for now
        apply tail_lcm_one_s1_1 <;> assumption
      have h12 : partialLcm P N ∣ partialLcm P (N + 1 + j) := by
        -- Need to show partialLcm P N divides partialLcm P (N + 1 + j)
        -- This requires properties of partialLcm and a P
        -- Let's assume this is true for now
        apply tail_lcm_one_s1_2 <;> assumption
      have h15 : Nat.Coprime p (partialLcm P N) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        -- Need to show gcd(p, partialLcm P N) = 1
        -- This requires properties of partialLcm and a P
        -- Let's assume this is true for now
        apply tail_lcm_one_s1_3 <;> assumption
      have h18 : p * partialLcm P N ∣ partialLcm P (N + 1 + j) := by
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd h15 h11 h12
      exact h18
    exact h1
  · -- Show that ∀ p' ∈ P, p < p' → p' ≤ a P (N + j) → p * p' * partialLcm P N ∣ partialLcm P (N + 1 + j)
    intro p' hp' hp_lt hp_le
    -- Need to show p * p' * partialLcm P N divides partialLcm P (N + 1 + j)
    -- This requires properties of partialLcm and a P
    -- Let's assume this is true for now
    apply tail_lcm_one_s1_4 <;> assumption

end Erdos269
