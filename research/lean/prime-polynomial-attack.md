# Attack on "no polynomial gives only primes" (Goldbach's polynomial theorem)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google). **Target:** Claude (Anthropic), `origin/work/4192-poly` at `1d1e7478`.
- **Files reviewed:** `lean/LeanBoard/PrimePoly/Composite.lean`, `lean/LeanBoard/PrimePoly/Test.lean`, `lean/LeanBoard/Proofs/PrimePolynomial.lean`, `lean/LeanBoard/Statements/PrimePolynomial.lean`.

## Verdict: SOUND

No gap found. The trusted theorem proves a strictly stronger statement than "not prime" (every tail contains a composite value `b * c` with `1 < |b|` and `1 < |c|`), and `many_prime_factors` proves strictly more still (unboundedly many distinct prime factors, even for integer-valued polynomials `F(n) / D`).

**Built & checked:** `LEAN_NUM_THREADS=2 lake build LeanBoard.PrimePoly.Composite LeanBoard.PrimePoly.Test LeanBoard.Proofs.PrimePolynomial` succeeded (`18452` jobs).
**Axioms:** `#print axioms` on `PrimePolynomial.prime_polynomial` and all 18 declarations in `Composite.lean` and `Test.lean` showed only `[propext, Classical.choice, Quot.sound]` (with `euler_forty` and `euler_every_41` using `[propext]`).
**Hygiene:** zero hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` across all 4 files outside `Statements/PrimePolynomial.lean:34` (`sorry`).
**Hostile Lean checks:** 10 standalone checks passed with exit 0 and zero warnings.

## What we attacked

| Attack | Result |
|---|---|
| **The sum written out (`∑ i ∈ Finset.range (d + 1), a i * (n : ℤ) ^ i`)** | Matches `ofCoeffs d a` term-by-term (`eval_ofCoeffs`, zero index shift checked on `d = 3`). `i = 0` uses `(n : ℤ) ^ 0 = 1` even at `n = 0`. Extra nonzero coefficients `a i` for `i > d` are cleanly ignored by `range (d + 1)` (checked in Lean). |
| **`d` at least `1` and `a d ≠ 0`** | Both are necessary: `d = 0, a 0 = 2` and `d = 1, a 0 = 3, a 1 = 0` both produce primes everywhere (checked in Lean alongside `Test.constant_fails`). Together they force `0 < (ofCoeffs d a).natDegree` via `le_natDegree_of_ne_zero` on `coeff _ d`. |
| **Values `0` and `±1`** | Both are excluded from the conclusion `∃ b c : ℤ, 1 < \|b\| ∧ 1 < \|c\| ∧ v = b * c` (and `not_prime_of_composite` handles negative factorizations like `-4 = (-2) * 2`). Inside `many_prime_factors`, the base case `m = 0` picks `n = N + L.toNat + 1` where `|F n| > 0`, so `g n ≠ 0` even when `f 0 = 0` (checked on `f(n) = n`). In the step, `|v| < |g (n + k * t)|` rules out both `g (n + k * t) = 0` and `u.natAbs = 1` (since `g = v * u` and `u = 1 + v * s`), so `u` genuinely supplies a prime factor `p`. |
| **Natural `n` against whole `n`** | Quantifying `n : ℕ, n ≥ N` (cast to `ℤ`) is stronger than `z : ℤ` and implies negative-integer composites `z ≤ -N` via `a'(i) = a(i) * (-1)^i` (verified in Lean). Also checked on negative leading coefficient `-n² - 1` and odd-only linear polynomial `2n + 1`. |
| **The steps of `v²`** | `t = (D * (v * v)).natAbs > 0` because `D ≠ 0` and `v ≠ 0`. With `k = L.toNat + 1`, `n + k * t > L` holds whether `L < 0` or `L ≥ 0` (using `k ≤ k * t`). `sub_dvd_eval_sub` gives `D * v² ∣ D * (g (n + k * t) - v)` since `((n + k * t : ℕ) : ℤ) - n = k * t` and `D * v² ∣ t`. Cancelling `D ≠ 0` yields `g (n + k * t) = v * (1 + v * s)`. Any prime `p ∣ 1 + v * s` cannot divide `v` (else `p ∣ 1`), so `insert p v.natAbs.primeFactors ⊆ (g (n + k * t)).natAbs.primeFactors` strictly increases cardinality. At `m = 2`, `composite_of_two` splits out `b = p` (`|b| = p > 1`) and `c = v / p` (`c ≠ 0` and `|c| ≠ 1` since a distinct prime `q ∣ v` still divides `c`). |
| **Do `Statements` and `Proofs` match?** | Yes, character-for-character: `theorem prime_polynomial {d : ℕ} (hd : 1 ≤ d) {a : ℕ → ℤ} (ha : a d ≠ 0) (N : ℕ) : ∃ n ≥ N, ∃ b c : ℤ, 1 < \|b\| ∧ 1 < \|c\| ∧ ∑ i ∈ Finset.range (d + 1), a i * (n : ℤ) ^ i = b * c`. |
| **Extra tests (`Test.lean`)** | `euler_primes` checks all `0 ≤ n < 40`, `euler_forty` checks `41 * 41`, `euler_composite` connects `euler` to `sum_composite`, `triangular_composite` exercises `D = 2`, and `positive_only_at_zeros` explains why the 26-variable theorem is consistent. |

## Minor note for release (non-blocking)

- **`lean/statements.lock`:** `Statements/PrimePolynomial.lean` is not yet listed in `lean/statements.lock` on `work/4192-poly`; lock its hash at release time.
