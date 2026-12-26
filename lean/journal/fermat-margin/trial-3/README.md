# Fermat's margin, trial 3: the exponent 3, complete?

Registered on 2026-12-26, before the trial agent started. The operator approved it after trial 2
(`../trial-2/report.md`).

## What changed since trial 2

The library and the list, as trial 2's findings asked. Each new statement has its source and its fidelity checks
(`lean/LeanBoard/FermatEra/Fidelity/Books.lean`, 19 statements, no gaps):

- `fermat_1640_little`: Fermat's little theorem (to Frénicle, 18 October 1640).
- `fermat_1654_square_and_triple`: a prime `3n + 1` is `c² + 3d²` (to Pascal, 25 September 1654).
- The list now allows `mul_pos` and `mul_nonneg`.

Fermat **claimed** both statements in letters; no proof of his survives, and the first published ones are Euler's (1741, 1763).
So a success here shows what follows from claims that Fermat made, not from what the books of 1637 prove. It also says nothing
about whether Fermat had such a proof.

Left out on purpose, because they are for the trial to prove: which primes measure a number `a² + 3b²`, how such numbers divide by
one another, and Euler's cube lemma itself.

## The question

Does the exponent 3 close with nothing assumed? The expectation, written now: yes. Euler's cube lemma has a proof by
whole numbers alone from these two claims (Euler's own published argument had a gap there). For Germain, the side conditions should go,
which gives the first case for every prime `p` with `2p + 1` prime. The general odd prime stays where it was: Lamé's step.

## Targets, in order

1. **`EulerCube`** (`Trial2/Three.lean`), proved, and with it `Trial.FLT 3` with no hypothesis.
2. **Sophie Germain's first case for every odd prime `p` with `2p + 1` prime**, with no hypothesis left about `q`.
3. **The general odd prime**, only if budget is left: name exactly what the second case or a descent would need.

## Rules

As in trial 2 (`../trial-2/README.md`): one agent, the era list and library as they stand at the start, own files only
(`lean/LeanBoard/FermatEra/Trial3/`, may import `Trial.*` and `Trial2.*`), no other proofs of these results, nothing from Mathlib's
`NumberTheory/FLT/`, `PythagoreanTriples.lean` or `NumberTheory/Cyclotomic/`, and not `FermatEra/Support/` (the proof behind a
library statement). Budget about 200,000 tokens or 40 checks. Every attempt in `attempts.md`; the report in `report.md`. A result counts
only if `era_check` prints `ok` and there is no `sorry`.
