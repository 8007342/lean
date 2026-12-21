import LeanBoard.Defs.Erdos269

/-!
Sieve by a finite set `F` of primes outside `P`: at most `x * ∏ (1 - 1/q) + ∏ q` smooth numbers
lie below `x`.

Paper proof. Let `Q = ∏ q ∈ F, q`, squarefree with prime factors exactly `F`. A smooth `m` is coprime
to `Q`, as a common prime factor would lie in both `P` and `F`. So the count is at most the number of
`m ∈ Ico 0 x` coprime to `Q`, at most `φ(Q) * (x / Q + 1)` by the library, which is at most
`x * φ(Q) / Q + Q`; and `φ(Q) / Q = ∏ (1 - 1/q)`.

Mathlib: `Nat.Ico_filter_coprime_le`, `Nat.totient_eq_mul_prod_factors` (over `ℚ`),
`Nat.primeFactors_prod`, `Nat.totient_le`, `Nat.cast_div_le`, `Nat.Coprime`, `Prime.exists_mem_finset_dvd`.
-/

namespace Erdos269

open scoped Classical in
theorem smooth_count_le (P : Set ℕ) (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime ∧ q ∉ P) (x : ℕ) :
    (((Finset.range x).filter (HasPrimeFactorsIn P)).card : ℝ) ≤
      x * ∏ q ∈ F, (1 - 1 / (q : ℝ)) + ∏ q ∈ F, (q : ℝ) := by
  sorry

end Erdos269
