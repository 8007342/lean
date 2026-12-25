# Fermat's margin, trial 1: the general case with the books of 1637

Registered on 2026-12-25, before the trial agent started. Plan: `plan/fermat-margin.md`, part 5. The operator gave the go.

## The question

How far does a proof of Fermat's Last Theorem get when it may use only what Fermat could read: the era library
(`lean/LeanBoard/FermatEra/Library/Books.lean`) and the era allowlist (`lean/FermatEra/allowlist.txt`), checked by
`lua scripts/era_check.lua`? **A proof is not expected.** No source in 380 years expects one; Schur's theorem (on this site,
`schur-fermat-mod-p`) shows that arguments with remainders alone cannot work. The value of the trial is the record: what was
proved, and exactly where each argument broke.

## Targets, in order

1. **Rational and integer are the same question** (the operator's idea, 2026-12-25). For every n: nonzero rational x, y, z with
   xⁿ + yⁿ = zⁿ exist if and only if nonzero integer ones do. This rules the rational route out as a way around the difficulty.
2. **Reductions:** for n ≥ 3, the theorem for n follows from the theorem for a divisor of n; so it is enough to prove it for 4
   and for every odd prime p.
3. **The exponent 4** in the form x⁴ + y⁴ ≠ z⁴, from the library (Fermat, Observation XLV).
4. **The odd prime case**, attempted: the general statement for every prime p ≥ 3.
5. If time is left: the exponent 3 (Euler 1770 used numbers a + b√−3, which are not in the library: say what is missing).

## Rules

- One agent (Claude, agent type `lean-prover`), the era library and allowlist as they stand at the start. The agent may add
  lemmas of its own in its own files; it may not edit the library, the allowlist, the checker or any statement.
- It may not read our other proofs of these results, nor Mathlib's `NumberTheory/FLT/` or `PythagoreanTriples.lean`.
- **Budget:** about 200,000 tokens, or 40 checks, whichever comes first; then it stops and reports.
- **Every attempt is recorded** in `attempts.md` here: the idea, the Lean file, the result of the check, and for every refusal
  where the argument broke and whether it is a known trap (Lamé 1847: factorisation that is not unique; Schur 1916: remainders
  alone; Kummer: regular primes; Sophie Germain: auxiliary primes).
- A result counts only if `era_check` prints `ok` and the file has no `sorry`. Nothing is called new without a prior-art search
  and a person's check.

## Files

- `attempts.md`: the record, written by the agent as it goes.
- `lean/LeanBoard/FermatEra/Trial/`: the Lean files of the trial.
- `report.md`: the agent's report at the end, then the review.
