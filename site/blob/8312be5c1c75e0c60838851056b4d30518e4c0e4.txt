import Mathlib

/-!
# Statement: 30 is the last number of its kind, and Bonse's inequality

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics, not new. Stated for this project. The fact about 30 is by S. Schatunowsky, 1893, as King and
Pambuccian report (arXiv 2506.08256), and by P. Wolfskehl, 1901. The inequality is by H. Bonse, 1907. We could not open
these three papers. Both parts are in Lean before us, in https://github.com/facebookresearch/atlas-lean, folder
`library/MathlibExt/NumberTheory`: `BonseInequality.lean` (5 October 2026) and `Schatunowsky.lean` (22 November 2026).
Stronger for large numbers: https://github.com/thatnealpatel/proofs, `A139555GcdPrimePower.lean` (public by 21 October
2026). More in `research/lean/bars-polynomial-prior-art.md`.
-/

namespace Bonse

/-- **30 is the last number of its kind** (S. Schatunowsky, 1893). Take all whole numbers between 1 and 30 that have
no common factor with 30. They are 7, 11, 13, 17, 19, 23 and 29, and all of them are primes. **No number larger than
30 has this property.** For 60 it fails, because 49 has no common factor with 60 and is not a prime.
(`Nat.Coprime m n` says that `m` and `n` have no common factor but 1.)

The reason is **Bonse's inequality** (H. Bonse, 1907), the third part: for `n ≥ 4` the product of the first `n` primes
is larger than the square of the next prime. For `n = 4` this is `2 · 3 · 5 · 7 = 210`, larger than `11² = 121`. For
`n = 1, 2, 3` it is false: 2 and 9, 6 and 25, 30 and 49.

Lean counts the primes from 0: `Nat.nth Nat.Prime 0` is 2, `Nat.nth Nat.Prime 1` is 3, and so on. So the first `n`
primes have the numbers `0, …, n - 1`, and the next prime has the number `n`. `Finset.range n` is the list
`0, …, n - 1`.

How does 30 follow? Let `p` be the first prime that does not divide `n`. Then `p²` has no common factor with `n`, and
it is not a prime. So `n` is at most `p²`. But all primes before `p` divide `n`, so `n` is at least as large as their
product. From `p = 11` on, Bonse's inequality says that this cannot be. The primes 2, 3, 5, 7 are left, and they leave
nothing above 30. Our tests prove the examples (`LeanBoard/Bonse/Test.lean`), and that the positive numbers with this
property are 1, 2, 3, 4, 6, 8, 12, 18, 24, 30. The number 0 has it too, for an empty reason: no number lies between 1
and 0. -/
theorem bonse : (∀ m, 1 < m → m < 30 → Nat.Coprime m 30 → Nat.Prime m) ∧
    (∀ n, (∀ m, 1 < m → m < n → Nat.Coprime m n → Nat.Prime m) → n ≤ 30) ∧
    ∀ n, 4 ≤ n → Nat.nth Nat.Prime n ^ 2 < ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
  sorry

end Bonse
