import Mathlib

/-!
# Statement: no polynomial gives only primes

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics, not new. Stated for this project. `Finset.range (d + 1)` is the list `0, 1, …, d`.

Prior art: to be filled in from the search on `work/4193-xsrc`. We have not opened the two sources named below, Goldbach
1752 and Jones, Sato, Wada and Wiens, "Diophantine representation of the set of prime numbers", Amer. Math. Monthly 83
(1976).
-/

namespace PrimePolynomial

/-- **No polynomial gives only primes** (C. Goldbach, 1752). Take whole numbers `a 0`, `a 1`, …, `a d` and look at the
values `a 0 + a 1 · n + a 2 · n² + … + a d · n^d` for `n = 0, 1, 2, 3, …`. Suppose that `d` is at least 1 and `a d` is
not zero, so that the polynomial is not constant. **Then from every place `N` on there is a value that is a product of
two whole numbers, both larger than 1 in size.** Such a value is not a prime, and not minus a prime.

The best-known example is Euler's `n² + n + 41`. It gives primes for `n = 0, 1, …, 39`, forty in a row. At `n = 40` it
gives `41 · 41`. The constant polynomial `2` gives a prime every time, so "not constant" is needed. Our tests prove all
this (`LeanBoard/PrimePoly/Test.lean`).

This is about polynomials in one variable `n`. In several variables there are polynomials whose *positive* values are
exactly the primes, one of them in 26 variables (J. P. Jones, D. Sato, H. Wada and D. Wiens, 1976). That is no
contradiction: they have other values too, and those are not positive.

Why is it true? Let `v` be a value that is not zero, at the place `n`. Go on from `n` in steps of `v²`. Every value
there is `v` times a number that leaves the rest 1 when divided by `v`. Far out that number is large, so it brings a
new prime factor. Do this twice, and the value has two different prime factors. -/
theorem prime_polynomial {d : ℕ} (hd : 1 ≤ d) {a : ℕ → ℤ} (ha : a d ≠ 0) (N : ℕ) :
    ∃ n ≥ N, ∃ b c : ℤ, 1 < |b| ∧ 1 < |c| ∧ ∑ i ∈ Finset.range (d + 1), a i * (n : ℤ) ^ i = b * c := by
  sorry

end PrimePolynomial
