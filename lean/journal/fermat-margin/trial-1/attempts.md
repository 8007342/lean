# Fermat's margin, trial 1: attempts

Each entry: target, idea, file, first line of `lua scripts/era_check.lua <module>`, and for a refusal where it broke.
Files are under `lean/LeanBoard/FermatEra/Trial/`. Compiles were checked with `scripts/warm_check.lua` (not counted);
only era_check runs are counted.

## 1. Target 1, rational form with Mathlib's ℚ (era_check 1)

Idea: for nonzero `x, y, z : ℚ` with `xⁿ + yⁿ = zⁿ`, multiply by `(den x · den y · den z)ⁿ`; the integers
`num x · den y · den z`, ... are a solution; the converse is the cast. File `RationalQ.lean` (compiles).
Result: `forbidden: 18 of 135 constants (50 allowed as plumbing, 0 from the library; 1 declarations of ours walked)`.
Refused: `Rat`, `Rat.num`, `Rat.den`, `Rat.mul_den_eq_num`, `Rat.den_ne_zero._simp_1`, `Rat.num_eq_zero._simp_1`,
`Int.cast`, `Int.cast_add._simp_1`, `Int.cast_inj._simp_1`, `Int.cast_mul`, `Int.cast_natCast`, `Int.cast_pow._simp_1`,
`Int.cast_zero`, `Int.natCast_eq_zero._simp_1`, `add_mul`, `mul_eq_zero._simp_1`, `mul_pow`, `or_self`.
Where it broke: not the mathematics; the list does not admit Mathlib's ℚ at all (the type `Rat` itself is refused), nor
the casts ℤ → ℚ, nor `mul_pow`/`add_mul` by name. A finding about the list, no known trap.

## 2. Target 1, fractions as pairs of whole numbers (era_check 2) — ACCEPTED

Idea: write the fraction as the period did, `a/b` with `b ≠ 0`, and the equation `(a/b)ⁿ + (c/d)ⁿ = (e/f)ⁿ` with the
denominators cleared, `aⁿdⁿfⁿ + cⁿbⁿfⁿ = eⁿbⁿdⁿ` (`FracSol`). Then `(adf, cbf, ebd)` is a whole solution, by `ring`
with a symbolic exponent; the converse takes denominators 1. File `Rational.lean`, theorem `frac_iff_int`.
Result: `ok: 85 constants, all allowed (16 of them plumbing, 0 from the library; 2 declarations of ours walked)`.
Missing against the target as stated: the bridge from Mathlib's `ℚ` to `FracSol` (needs the names of entry 1).

## 3. Target 2, reduction, first form (era_check 3)

Idea: `FLT m → FLT (m·k)` since `x^(mk) = (x^k)^m` (`ring`); every `n ≥ 3` has `4 ∣ n` or an odd prime factor, with a
prime in Euclid's sense (`EPrime`, own definition) and VII.31 reproved by the library's `descent`. A probe
`probe_nat_prime` used the library's `euclid_VII_31`. File `Reduce.lean`.
Result: `forbidden: 8 of 183 constants (29 allowed as plumbing, 2 from the library; 25 declarations of ours walked)`.
Refused: `Nat.Prime` (the probe: the library's own `euclid_VII_31` speaks of `Nat.Prime`, which the list does not admit,
so the library theorem cannot be used in a checked proof), and what `omega` left: `Int.lt_mul_ediv_self_add`,
`Int.mul_ediv_self_le`, `Int.natCast_ediv` (division `n / 2` on ℕ), `Int.natCast_mul`, `Int.natCast_nonneg`,
`Nat.emod_pos_of_not_dvd` (goal `4 ∣ n`), `Nat.lt_of_not_le`. Bookkeeping, not mathematics.

## 4. Target 2, division removed (era_check 4)

Idea: get the witnesses `n = 4q + 2` from `⟨n / 4, by omega⟩` instead of `n / 2` in goals; probe removed.
Result: `forbidden: 7 of 186 constants (28 allowed as plumbing, 1 from the library; 24 declarations of ours walked)`.
Still `Int.lt_mul_ediv_self_add`, `Int.mul_ediv_self_le`, `Int.natCast_add`, `Int.natCast_ediv`, `Int.natCast_mul`,
`Int.natCast_nonneg`, `Nat.lt_of_not_le`: `omega` on ℕ is refused as soon as it needs `x ≥ 0`, a sum, or a `≤` goal.

## 5. Probe of omega (era_check 5), file `Probe.lean` (first version)

Nine one-line omega lemmas. Result: `forbidden: 4 of 98 constants (12 allowed as plumbing, 0 from the library; 18 declarations of ours walked)`:
`Int.natCast_nonneg`, `Nat.lt_of_not_le` (ℕ, `d ≠ 0, d ≠ 1 ⊢ 2 ≤ d`), `Int.natCast_add`, `Int.natCast_mul` (ℕ, `n = 4q + 2`).

## 6. Probe of omega (era_check 6), file `Probe.lean` (second version)

Result: `forbidden: 5 of 111 constants (16 allowed as plumbing, 0 from the library; 20 declarations of ours walked)`.
Accepted: every ℤ probe (`a < b ⊢ a + 1 ≤ b`; `0 < a, a ≠ 1 ⊢ 2 ≤ a`; `a = 4q + 2`; `%`; witnesses `⟨a / 4, by omega⟩`),
and ℕ probes that need no sign (`d ≤ m, d ≠ m ⊢ d < m`; `3 ≤ n ⊢ 0 < n`; `m = 0, 0 < m ⊢ False`). Refused: ℕ `⊢ 2 ≤ d + 2`
(`Int.natCast_add`, `Int.natCast_nonneg`, `Nat.lt_of_not_le`) and ℕ `%` (`Int.lt_mul_ediv_self_add`, `Int.mul_ediv_self_le`).
Lesson: on ℕ use omega only for sign-free `<`/`=`/`False`; on ℤ omega is safe.

## 7. Target 2, ℕ bookkeeping by hand (era_check 7)

Idea: parity by counting up (`nat_parity`), `2a ≠ 2b + 1` by `Nat.noConfusion`, structural recursion and `rcases` on ℕ.
Result: `forbidden: 5 of 185 constants (30 allowed as plumbing, 1 from the library; 20 declarations of ours walked)`:
`Int.natCast_mul`, `Int.natCast_nonneg` (two omega calls), `Nat.casesAuxOn` (`rcases` on ℕ), `Nat.recAux` (`induction` on ℕ),
`PProd` (structural recursion). Fix: `induction … using Nat.rec`, `cases … using Nat.casesOn`.

## 8. Target 2 (era_check 8)

Result: `forbidden: 5 of 171 constants (29 allowed as plumbing, 1 from the library; 18 declarations of ours walked)`:
`Nat.ctorIdx`, `Nat.le`, `Nat.le.refl`, `Nat.le.step`, `noConfusion_of_Nat`, all from `¬ m < 0 := fun h => nomatch h`.

## 9. Target 2 (era_check 9) — ACCEPTED

Idea: `0 < k + 1 := of_decide_eq_true rfl` (`Nat.ble 1 (k+1)` reduces to `true` for a variable `k`), so `m ≠ 0 → 0 < m`
by cases. Theorems `flt_of_dvd` (`m ∣ n → FLT m → FLT n`), `exists_eprime_dvd` (VII.31 by descent),
`four_or_odd_prime`, `flt_of_four_and_odd_primes` (`FLT 4 → (∀ p, EPrime p → p odd → FLT p) → ∀ n ≥ 3, FLT n`).
Result: `ok: 162 constants, all allowed (26 of them plumbing, 1 from the library; 17 declarations of ours walked)`.

## 10. Target 3, the exponent 4 by descent (era_check 10)

Idea: Fermat's descent on `x⁴ + y⁴ = z²`, measured by `|z|` (`Int.natAbs`) through the library's `descent`. Remove the
common measure (`euclid_VII_2_reduce`, then `g² ∣ z` by `Int.pow_dvd_pow_iff`); one of `x, y` is odd; the library's
`right_triangle_from_two_numbers` twice (`(x², y², z)`, then `(x, n, m)`); `y² = 4m·rs` with `m`, `r`, `s` prime to one
another (own lemmas from the definition of `IsCoprime`, plus `IsCoprime.mul_right`, `.pow_left`, `.of_add_mul_left_right`);
`coprime_mul_eq_sq` three times gives `m = d²`, `r² = u⁴`, `s² = v⁴` (signs handled by squaring: `r = ±u²` gives
`r² = u⁴` either way, so no sign of `n` is ever needed); `u⁴ + v⁴ = d²`, `d² = m ≤ m² < m² + n² = z ≤ z²`.
File `Four.lean`. Result: `forbidden: 3 of 340 constants (99 allowed as plumbing, 6 from the library; 29 declarations of ours walked)`:
`Int.lt_mul_ediv_self_add`, `Int.mul_ediv_self_le` (an omega with `%` goal on a square), `LT.lt.le`.

## 11. Target 3 (era_check 11)

Idea: odd and even witnesses from `Int.odd_iff` / `Int.dvd_of_emod_eq_zero`; each parity contradiction as a small lemma
(`4p + 2 ≠ 4q`, ...) proved by omega on a clean context; `sq_odd` by `Odd.pow`.
Result: `forbidden: 1 of 332 constants (98 allowed as plumbing, 6 from the library; 24 declarations of ours walked)`:
`Odd._proof_1` (destructuring an `Odd` hypothesis exposes an auxiliary proof inside Mathlib's `Odd`).

## 12. Target 3 (era_check 12) — ACCEPTED

Idea: odd witness `⟨a / 2, by omega⟩` from `a % 2 = 1` in a lemma of its own (`odd_witness`), `Odd` kept only for `Odd.pow`.
Theorems `fourth_add_fourth_ne_sq` (`x⁴ + y⁴ ≠ z²`, nonzero) and `flt_four` (`x⁴ + y⁴ ≠ z⁴`, nonzero).
Result: `ok: 336 constants, all allowed (99 of them plumbing, 6 from the library; 26 declarations of ours walked)`.

## 13. Target 4, the odd primes (era_check 13)

Ideas tried, in the order of the period: (a) combine `flt_four` with the reduction, so only odd primes remain;
(b) primitive solutions (common measure removed, `g ∣ z` from `gⁿ ∣ zⁿ`); (c) the factorisation
`x^(2k+1) + y^(2k+1) = (x + y)·S_k` with `S_k` by recursion; (d) coprimality of the factors: `S_k ≡ (2k+1)y^(2k)`
mod `x + y`, so a common measure of `x + y` and `S_k` measures `(2k+1)y^(2k)`; (e) remainders: cubes mod 9 (first case
of 3) and fifth powers mod 11 (Sophie Germain's auxiliary prime 11 = 2·5 + 1). File `OddPrime.lean`, with `x % 3 ≠ 0`.
Result: `forbidden: 3 of 364 constants (107 allowed as plumbing, 6 from the library; 68 declarations of ours walked)`:
`Classical.propDecidable`, `Int.lt_mul_ediv_self_add`, `Int.mul_ediv_self_le` — omega on `a % 3`, `a % 11` with bounds.
Division with remainder by 3 or 11 is not on the list (only by 2: `Int.emod_two_eq_zero_or_one`).

## 14. Target 4 (era_check 14) — ACCEPTED (partial results, not the odd prime case)

Idea: "not measured by 3" written as the period wrote it, `3s + 1` or `3s + 2` (`NotMul3`), and `11s + r`, `0 < r < 11`
(`NotMul11`). Theorems: `flt_of_odd_primes`, `flt_of_primitive`, `odd_pow_add_factor`, `oddSum_mod`,
`common_dvd_factors`, `flt_three_case_one`, `flt_five_eleven`.
Result: `ok: 359 constants, all allowed (106 of them plumbing, 6 from the library; 65 declarations of ours walked)`.

Where the general argument breaks (no Lean file can be offered for these steps; each is the known wall):
- After (b)–(d), in the first case (`p ∤ z`), `x + y` and `S_k` are prime to one another and their product is `z^p`.
  To go on one needs "two numbers prime to one another whose product is a p-th power are p-th powers". The library
  has it only for squares (`coprime_mul_eq_sq`); for `p` it needs unique factorisation in ℤ (Euclid IX.14 is the
  nearest), not in the library. Even granted, it gives Barlow–Abel relations `x + y = c^p`, `z − y = a^p`, `z − x = b^p`
  and no smaller solution: the descent of the exponent 4 has no analogue, because `S_k` has no further factorisation
  over ℤ. To split `S_k` one must write it as `∏ (x + ζʲ y)` with `ζ` a p-th root of unity and argue that coprime
  factors whose product is a p-th power are p-th powers there: **Lamé 1847, the trap of non-unique factorisation**
  (fails from p = 23); Kummer's repair needs ideals and regular primes (not the period; 37, 59, 67 irregular).
- The remainders route (e) proves only special cases: for 3 the first case outright, for 5 only that 11 measures
  `xyz`. Pushing it to "p measures xyz" needs Sophie Germain's argument (the factor `x + y` a p-th power, then a
  contradiction mod 2p + 1), which needs the p-th-power lemma above; and no choice of moduli can do the whole theorem:
  **Schur 1916**, for every `p` the congruence `xᵖ + yᵖ ≡ zᵖ (mod q)` has solutions prime to `q` for all large `q`
  (**known trap: remainders alone**).

## 15. Target 2, re-check after wrapping a line over 120 characters (era_check 15) — ACCEPTED

`ok: 162 constants, all allowed (26 of them plumbing, 1 from the library; 17 declarations of ours walked)`.

## 16. Target 5, the exponent 3 as far as the books reach (era_check 16) — ACCEPTED (partial)

Idea: Euler's start. `x³ + y³ = (x + y)(x² − xy + y²)`; a common measure of the factors measures `3y²` (from entry 14
with `k = 1`); `4(x² − xy + y²) = (2x − y)² + 3y²`, the form `p² + 3q²`. File `Three.lean`.
Result: `ok: 148 constants, all allowed (44 of them plumbing, 0 from the library; 10 declarations of ours walked)`.
Where it stops: Euler needs "if `p² + 3q²` is a cube, with `p`, `q` prime to one another, then `p = a³ − 9ab²`,
`q = 3a²b − 3b³`", which he got by computing in `a + b√−3` as if factorisation there were unique (a gap later filled
for this ring, which happens to have it). The library has no numbers `a + b√−3`, no theory of the forms `p² + 3q²`, and
no cube version of `coprime_mul_eq_sq`. The second case (3 measures `z`) was not attempted.
