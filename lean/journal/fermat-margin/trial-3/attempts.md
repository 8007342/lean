# Fermat's margin, trial 3: attempts

Each entry: target, idea, file, what `lua scripts/era_check.lua <module>` printed, and where it broke. Files are under
`lean/LeanBoard/FermatEra/Trial3/`. Compiles with `scripts/warm_check.lua` are listed at the end.

## 1. Target 1, Euler's cube lemma from Fermat's two claims (era_check 1, 3) — REFUSED

Idea: descent on `s` in `p² + 3q² = s³`. A prime `ℓ ∣ s` is `6k + 1`: not 2 (`s` is odd), not 3 (`not_three`), not `6k + 5`,
by Fermat's little theorem on `X² − XY + Y²` with `X = p + q`, `Y = 2q` (`X³ ≡ −Y³`, so `X ≡ −Y`, so `3Y² ≡ 0`). Then
`fermat_1654_square_and_triple` gives `ℓ = c² + 3d²`, and `p² + 3q²` divides by `ℓ` three times with the same sign (`divide`,
`divide_again`), leaving a smaller exception. Files `Form.lean`, `Cube.lean` (first versions; both compiled).
Result: `Form`: `forbidden: 5 of 310 constants`; `Cube`: `forbidden: 6 of 401 constants`.
- `Int.mul_ediv_self_le`, `Int.lt_mul_ediv_self_add`: the hypothesis `q % 3 = 1` of `fermat_1654_square_and_triple`.
  For `q = 6k + 1` it needs a fact about the remainder `%` by 3, and the list has such facts only for 2. **Not repaired**: this is
  why the route was changed (entry 3).
- `Int.natCast_add`, `Int.natCast_mul`, `Int.natCast_nonneg`: `omega` on whole numbers of `ℕ` (known trap).
- `le_of_not_gt`: `linarith` proving a `≤` goal (new trap; `omega` or a `<` goal avoids it).

Not used: the lemma `Mathlib.Meta.NormNum.isInt_emod` states the missing remainder fact for variables, and the list would let it
through, because the whole prefix `Mathlib.Meta.NormNum.` is allowed for what `norm_num` leaves behind. Applying it by hand would
bring in a fact that the list refuses under its own name, so it was left alone and is reported.

## 2. Target 2, Sophie Germain (era_check 2) — REFUSED

Idea: trial 2's `germain_of_little`, with `fermat_1640_little` at `q = 2p + 1` and `q ∤ 1, 3, p, p ± 1` from `not_dvd_small` (a number
does not measure a smaller positive one, by `mul_nonneg`). File `SophieGermain.lean`.
Result: `forbidden: 6 of 340 constants`: the same bookkeeping as above (`omega` with `p / 2` in `ℕ`; `linarith` for `≤`).

## 3. Target 1 again, without either claim (era_check 4, 5, 7) — `Form` ACCEPTED, the other two REFUSED

Idea: skip the remainder modulo 3 by proving directly that **an odd prime measuring `p² + 3q²` is `c² + 3d²`**, by descent on the
prime. Remainders below `ℓ/2` (`euclid_VII_1_division`) give `x² + 3y² = ℓM`, `0 < M < ℓ`. If every odd prime measuring `M` has the
form, divide them out one by one, and divide by 4 when `M` is even, until `M = 1` and `ℓ` has the form. So an exception gives a
smaller one. New file `Primes.lean`; the little theorem and the claim of 1654 are gone from target 1.
Whole-number facts in `ℕ` (`half`, `factor_lt`, casts) are now proved by counting up, not by `omega`.
Result: `Form`: `ok: 334 constants, all allowed (108 of them plumbing, 4 from the library; 57 declarations of ours walked)`;
`Primes`: `forbidden: 1 of 345 constants`; `Cube`: `forbidden: 1 of 404 constants`; both `Int.natCast_mul`, from one `omega` in
`badPrime_step` that read an unrelated hypothesis.

## 4. Target 2 again (era_check 6) — ACCEPTED

Same idea, with `odd_of_eprime` in place of `p / 2`.
Result: `ok: 317 constants, all allowed (90 of them plumbing, 6 from the library; 38 declarations of ours walked)`.

## 5. Target 1 (era_check 8 to 11) — ACCEPTED

The `omega` moved to its own lemma (`int_lt_of_not_le`).
- `Form`: `ok: 334 constants, all allowed (108 of them plumbing, 4 from the library; 59 declarations of ours walked)`
- `Primes`: `ok: 341 constants, all allowed (106 of them plumbing, 7 from the library; 84 declarations of ours walked)`
- `SophieGermain`: `ok: 317 constants, all allowed (90 of them plumbing, 6 from the library; 38 declarations of ours walked)`
- `Cube`: `ok: 400 constants, all allowed (127 of them plumbing, 8 from the library; 140 declarations of ours walked)`

`#print axioms` (file outside the repository) for `eulerCube`, `flt_three`, `flt_of_three_dvd`, `odd_prime_divisor_form` and
`sophie_germain`: `[propext, Classical.choice, Quot.sound]` each.

## 6. Re-checks after wrapping comment lines over 120 characters (era_check 12 to 16) — ACCEPTED

All four modules, the same `ok` lines as in entry 5 (`Cube` twice, the last time after a change to its title).

## Target 3, the general odd prime (no file)

On paper only; see the report. Nothing was tried in Lean.

## Checks

16 era_check runs (5 refused), and 14 compiles with `warm_check` (one file each): 30 in all.
