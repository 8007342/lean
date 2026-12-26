# Fermat's margin, trial 2: does the wall move?

Registered on 2026-12-25, before the trial agent started. The operator approved it after trial 1
(`../trial-1/report.md`).

## What changed since trial 1

Only the library, as trial 1's findings asked, each statement with its source and its fidelity checks
(`lean/LeanBoard/FermatEra/Fidelity/Books.lean`, 17 statements, no gaps):

- `EPrime` (Euclid VII, definition 11) and `ePrime_iff`; VII.30, VII.31 and IX.20 restated with it
  (`euclid_VII_30_e`, `euclid_VII_31_e`, `euclid_IX_20_e`), since the list refuses `Nat.Prime`.
- `euclid_VII_1_division`: division with remainder by any positive number (VII.1–2).
- `coprime_mul_eq_pow_odd`: coprime factors of an odd power are that power (from unique factorisation, Euclid
  IX.14; not a proposition of Euclid, used by Fermat and Euler).

The allowlist and the checker are unchanged. ℚ stays refused on purpose: trial 1 proved fractions-as-pairs
equivalent to whole numbers (`Trial.Rational`), which is how the period worked.

## The question

With the factor lemma that trial 1 lacked, how far does the odd-prime case go? The expectation, written now:
the wall stays where trial 1 met it. `(x + y)` and `S` coprime gives `x + y = aᵖ`, `S = bᵖ` (when p ∤ z),
but no smaller solution follows (no descent), and the next step is Lamé's ℤ[ζ].

## Targets, in order

1. **Sophie Germain's theorem** (about 1823, her letters to Gauss and Legendre; the first case): if p and 2p + 1
   are odd primes, then xᵖ + yᵖ = zᵖ has no solution with p dividing none of x, y, z. For p = 3 and p = 5 at least,
   in general if possible.
2. **Abel's relations** (Barlow 1810, Abel 1823): in the first case, from a solution, x + y = cᵖ, z − x = aᵖ,
   z − y = bᵖ.
3. **The exponent 3, complete**, if a period-available route exists; otherwise name exactly the missing step.
4. **The general odd prime**: carry the factorisation as far as it goes and record where it stops.

## Rules

As in trial 1 (`../trial-1/README.md`): one agent, era list and library as they stand at the start, own files
only (`lean/LeanBoard/FermatEra/Trial2/`, may import `Trial.*`), no other proofs of these results, nothing from
Mathlib's `NumberTheory/FLT/`, `PythagoreanTriples.lean` or `NumberTheory/Cyclotomic/`. Budget about 200,000
tokens or 40 checks. Every attempt in `attempts.md`; the report in `report.md`. A result counts only if
`era_check` prints `ok` and there is no `sorry`.
