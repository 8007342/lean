# Fermat's margin: proving with the books Fermat had

Operator's idea, 2026-12-23: build a Lean library that holds only what Fermat could read around 1637, and let a Fermat agent try the
general case with that library alone. Research: `research/lean/fermat-last-theorem.md`.

## What this can and cannot show

- **It cannot make a short proof more likely to exist.** 380 years of attempts found none. Schur (1916) showed that arguments with
  remainders alone cannot work, and Lamé's proof of 1847 failed on factorisation that is not unique. The odds of a proof of the whole
  theorem are close to zero, and nothing here is called new without a prior-art search and a person's check.
- **It can make the experiment clean.** A proof that passes the checker uses only the period's mathematics, by construction. The likely
  outcome is an argument that looks right and that Lean refuses. Each refusal is recorded: where the argument broke, and whether it is
  one of the known traps.
- **It cannot restrict what the model knows.** The library limits what a proof may use, not what the model has read. So this measures
  what the engine can prove with 1640 tools, not how a person of 1640 would think.

## The parts

1. **Sources** (`research/lean/fermat-era-library.md`). Bachet's Latin Diophantus of 1621, the 1670 edition with Fermat's notes, Euclid's
   Elements (books VII to IX on numbers, X on Pythagorean triples), Viète, Bachet's *Problèmes plaisans*, and Fermat's letters. For each:
   where a public-domain scan is, and which statements it contains. Libraries asked of the host on 2026-12-23.
2. **The library** (`lean/LeanBoard/FermatEra/`). Each statement of those books that a proof may need, stated in Lean with its source
   (book, proposition, page), proved here or taken from Mathlib.
3. **The allowlist checker.** A proof passes if every Mathlib constant that it, or our lemmas beneath it, use directly is on the list.
   Tactics count too, since `simp` and `omega` leave their lemmas in the proof term. Search (`find_lemma.lua`) offers only listed names.
4. **Calibration.** The Fermat agent must first prove, with the library alone, what Fermat proved: the exponent 4 by descent. If it cannot,
   the library is too small, and we fix the library before going on.
5. **The trial.** The general case, with a fixed token budget, then smaller targets: n = 3 (Euler, 1770, used numbers of the form
   a + b√−3, which are not in the library), n = 5. Every attempt and every refusal is kept in `lean/journal/fermat-margin/`.
6. **The barrier** (beside the trial). Schur's theorem, proved here if it has no Lean proof elsewhere: for every n, xⁿ + yⁿ ≡ zⁿ has
   nonzero solutions modulo every large enough prime. It is the reason the margin was too narrow for arguments with remainders.

## Budget

At most three cloud agents at once. The trial of the general case: one agent, 200,000 tokens, then stop and report.

## State (2026-12-23 evening)

- **Barrier done:** `schur-fermat-mod-p`, kernel-checked and released.
- **Checker built:** `lua scripts/era_check.lua [--allow <list>] <module>`, about 4 s; `lua scripts/era_check.test.lua`, 9 tests.
  **Known limit:** the base list allows all of `Int.` and the internal lemmas of `omega`, `ring` and `norm_num`, because `omega`'s
  lemmas change from goal to goal. A proof may therefore use `Int.` lemmas directly. Narrow this once the era list exists: allow
  `Int.` only through those tactics, or list the `Int.` lemmas a 1637 reader had. Only direct uses are checked, not Mathlib's own proofs.
- **Next:** the era list (`research/lean/fermat-era-library.md`), the library, then the calibration on the exponent 4.
