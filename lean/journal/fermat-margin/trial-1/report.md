# Fermat's margin, trial 1: report of the agent

Agent: Claude (lean-prover), 2026-12-25. Era library and allowlist as they stood at the start; nothing outside
`lean/LeanBoard/FermatEra/Trial/` and this folder was edited. **16 era_check runs** of the 40 allowed, well under
the token budget; stopped after target 5 because what remains is the known wall, not more checks. Full record:
`attempts.md` (16 entries).

## What was proved (era_check accepted, no `sorry`)

| Target | Module | Main theorems | era_check |
|---|---|---|---|
| 1 | `Trial.Rational` | `frac_iff_int`: nonzero fractions `a/b, c/d, e/f` with `(a/b)ⁿ + (c/d)ⁿ = (e/f)ⁿ` (cleared: `FracSol`) exist iff nonzero whole `x, y, z` with `xⁿ + yⁿ = zⁿ` do, every `n` | `ok: 85 constants, all allowed (16 of them plumbing, 0 from the library; 2 declarations of ours walked)` |
| 2 | `Trial.Reduce` | `flt_of_dvd` (`m ∣ n`, `FLT m` ⟹ `FLT n`); `exists_eprime_dvd` (VII.31 by descent); `flt_of_four_and_odd_primes` | `ok: 162 constants, all allowed (26 of them plumbing, 1 from the library; 17 declarations of ours walked)` |
| 3 | `Trial.Four` | `fourth_add_fourth_ne_sq` (`x⁴ + y⁴ ≠ z²`, by Fermat's descent); `flt_four` (`x⁴ + y⁴ ≠ z⁴`) | `ok: 336 constants, all allowed (99 of them plumbing, 6 from the library; 26 declarations of ours walked)` |
| 4 (partial) | `Trial.OddPrime` | `flt_of_odd_primes` (with `flt_four`: odd primes suffice); `flt_of_primitive`; `odd_pow_add_factor`; `common_dvd_factors`; `flt_three_case_one`; `flt_five_eleven` | `ok: 359 constants, all allowed (106 of them plumbing, 6 from the library; 65 declarations of ours walked)` |
| 5 (partial) | `Trial.Three` | `cube_add_factor`, `common_dvd_cube_factors` (common measure ∣ `3y²`), `four_mul_second_factor` | `ok: 148 constants, all allowed (44 of them plumbing, 0 from the library; 10 declarations of ours walked)` |

Statements a reviewer should read: `FLT`, `EPrime` (Euclid VII def. 11, own), `FracSol`, `oddSum`, `oddCount`,
`NotMul3`, `NotMul11` — each written in whole numbers because the list admits nothing else (below).
`RationalQ.lean` (the ℚ form, refused on purpose) and `Probe.lean` (omega probes, two refused) stay as evidence.

## Where the odd-prime attempt broke

Every idea of the period was carried as far as the library allows: reduction to primitive solutions; the factorisation
`x^p + y^p = (x + y)·S`; the coprimality of the factors (a common measure measures `p·y^(p−1)`); remainders. It breaks at
the same place each time:

1. From `(x + y)·S = zᵖ` with coprime factors one needs "coprime factors of a p-th power are p-th powers". The
   library has it only for squares. Even with it, the Barlow–Abel relations give no smaller solution: `S` does not
   factor over ℤ, so the descent of the exponent 4 has no analogue. Factoring `S` as `∏(x + ζʲy)` is **Lamé's trap
   (1847)**: factorisation in ℤ[ζ] is not unique (from p = 23); Kummer's repair (ideals, regular primes) is not of the period.
2. Remainders prove only special cases: the first case for 3 (mod 9), and "11 measures xyz" for 5 (mod 11, **Sophie
   Germain's auxiliary prime**). Her full first-case theorem needs the p-th-power lemma of point 1. And remainders alone
   cannot finish: **Schur 1916**.
3. The exponent 3: Euler's step "a cube `p² + 3q²` has `p = a³ − 9ab²`, `q = 3a²b − 3b³`" needs `a + b√−3` (or the
   theory of the forms `p² + 3q²`); neither is in the library.

## What the library or the list lacked (findings)

- **ℚ is refused outright**: `Rat`, `Rat.num`, `Rat.den`, `Rat.mul_den_eq_num`, the casts `Int.cast*`, and `mul_pow`,
  `add_mul` by name. Target 1 was proved with fractions as pairs of whole numbers.
- **`Nat.Prime` is refused**, so the library's own `euclid_VII_31` (stated with `Nat.Prime`) cannot be used in a checked
  proof. Same for `Prime` in `euclid_VII_30`, which was not tried. VII.31 was reproved for `EPrime` by descent.
- **`omega` on ℕ** is refused once it needs `x ≥ 0`, a sum or a `≤` goal (`Int.natCast_nonneg`, `Int.natCast_add`,
  `Int.natCast_mul`, `Nat.lt_of_not_le`). **On ℤ**, remainders are refused once bounds are needed
  (`Int.mul_ediv_self_le`, `Int.lt_mul_ediv_self_add`), so there is no division with remainder except by 2.
  `induction`/`rcases` on ℕ (`Nat.recAux`, `Nat.casesAuxOn`), structural recursion (`PProd`), `nomatch` on `Nat.le`,
  `LT.lt.le` and `Odd._proof_1` are refused. Workarounds: `Nat.rec`/`Nat.casesOn` explicitly, `Nat.noConfusion`,
  `0 < k + 1 := of_decide_eq_true rfl`, witnesses `⟨a / 2, by omega⟩` in lemmas with a clean context.
- **Mathematics missing for the next step**: a p-th-power (at least cube) form of `coprime_mul_eq_sq`; unique
  factorisation (Euclid IX.14 in a usable form); division with remainder by any number; numbers `a + b√−3`.

## Checks used

16 era_check runs (5 accepted results counted above, plus 1 re-check; 2 were probes of `omega`), plus untimed
`warm_check` compiles. No `sorry`, no axioms beyond the checker's, no `native_decide`, lines up to 120.
