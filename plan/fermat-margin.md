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
- **Plumbing and leaves (2026-12-23, late; after the host tray stopped, which took the proxy down).** The list may say
  `allow plumbing`: type classes, instances, class projections, recursors, `ite`, `HEq` and `cast` pass, and ℝ itself still does not. On
  the exponent-4 proof this cut 165 forbidden constants to 60, all of them lemmas. `leaf M.` trusts a library of ours by its statements
  and does not enter it.
- **Library begun:** `lean/LeanBoard/FermatEra/Library/Books.lean`, 10 statements (descent; Euclid VII.2, VII.27, VII.30, VII.31, IX.20,
  IX.21–34 in one line, X lemma before 29; the primitive right triangle from two numbers; coprime factors of a square). The ERA part of
  the allowlist adds even and odd, `IsCoprime` (Bézout: Bachet 1624) and about 20 rules of signs and order, by name. **No person has
  read the statements against their sources.**
- **Calibration, first half:** `Calibration/Four.lean` is our proof of x⁴ − y⁴ = z² translated by hand to the library. It passes
  (409 constants: 105 plumbing, 2 from the library), so the library is large enough for the exponent 4. The second half is not done:
  an agent that proves it with the library alone, without seeing our proof.
- **Narrowed (2026-12-24):** `prefix Int.` is gone; 28 `Int.` names are listed one by one, and `Int.sq_of_gcd_eq_one` and
  `Int.exists_gcd_one'` are left to the library (`coprime_mul_eq_sq`, the new `euclid_VII_2_measure`). The calibration still passes.
- **Was open:** `prefix Int.` was still allowed. The proof uses 28 `Int.` lemmas directly. All are bookkeeping of signs and absolute
  values except `Int.sq_of_gcd_eq_one` and `Int.exists_gcd_one'`, which the library now states. Narrow it to a named list. The
  search (`find_lemma.lua`) does not yet offer only listed names.
- **Sources done** (`research/lean/fermat-era-library.md`). Two library statements are not propositions of the period as such (coprime
  factors of a square; the converse of Euclid X lemma 1); the operator accepts unproved or later claims if they are marked, as CentiLEAN does.
- **Fidelity, by Lean** (`LeanBoard/FermatEra/Fidelity/Books.lean`, `lua scripts/fidelity.lua`): each library statement is shown
  non-vacuous, each hypothesis needed by a counterexample, and its book's example derived; 30 checks, 0.5 s warm. An equivalence with a
  Mathlib twin says nothing about a proved statement, so there is none; twins matter for the unproved targets.
- **Fidelity, by judges** (`scripts/judge.lua`, `lean/FermatEra/judge/results.md`): 39 statements with known answers. Local model judges
  (Qwen4-35B-A3B, CriticLean 8B and 14B) catch 22 to 24 of 24 mistakes but flag 4 to 7 of 15 faithful statements; all four together, or a
  Lean refutation, catch 23 and flag 2. A blind cloud judge (Claude Sonnet) was perfect, on mistakes Claude wrote. The operator chose:
  no models of our own; try every existing judge.
- **The second judge set** (2026-12-26, 40 items written by Codex, `lua scripts/judge.lua run --set codex`): the two judges that use only Lean are done.
  Refutation caught 5 of 20 wrong statements, "trivially true" none, and neither raised a false alarm; most items were not computable. An
  abstention counts as "passed", so 20 of 20 passed says little. The model results are in the next item. It has 10 sources with 4 variants each.
- **A local model on the second set** (2026-12-26, Qwen4-35B-A3B, `JUDGE_THINK=0`): reading the Lean statement directly it caught 20 of 20
  unfaithful items and passed 20 of 20 faithful ones, in 544 s. Translating back first (`back`) it caught 18 (missed cx-26, cx-31) and passed
  18 (false alarms cx-17, cx-19), in 608 s. Limits: 10 sources with 4 variants each are not 40 independent items; it was one run; and on the
  first set the same model, also without thinking, reading directly caught 23 of 24 but passed only 11 of 15, so the second set may be easier. Do not add the two sets together.
  Proposal: the direct judge as a second reader that can raise a flag, never as the one that accepts a statement. A person and Lean's checks do that.
  To do: `lua scripts/fermat_status.lua` and the page build, after the Sperner entry is committed.
- **Fermat's observations** (`research/lean/fermat-observations.md`): all 48, with pages, 7 Mathlib twins, 8 ranked candidates for the board.
- **Calibration, second half: passed (2026-12-24).** A slim agent (lean-prover, about 72k tokens, 20 tool calls, 8 minutes)
  that was not allowed to read our proofs wrote `Calibration/Blind.lean` (216 lines) from the statement, the library and the
  allowlist alone; era check: 344 constants, all allowed, 5 from the library; standard axioms. Nothing was missing from the
  library. Lessons for the list: `nlinarith` leaves `mul_nonneg_of_nonpos_of_nonpos` and `Function.swap`; `linarith` on `≤`
  goals leaves `le_of_not_gt`; `linear_combination` on `(2a+1)^4` leaves `Nat.pow`.
- **Trial 1 (2026-12-25, operator's go; pre-registered in `lean/journal/fermat-margin/trial-1/README.md`):** one slim agent,
  about 161k tokens, 16 checks. Proved with the era list: fractions ⇔ whole numbers for every n (the operator's idea; it is the
  same question, so no way around), the reduction to 4 and the odd primes, the exponent 4 (x⁴ + y⁴ ≠ z⁴), and for the odd
  primes the factorisation, the common measure of the factors, the first case for 3 (mod 9) and "11 measures xyz" for 5
  (Sophie Germain). Broke where expected: no p-th-power form of `coprime_mul_eq_sq`, and past it Lamé's trap; remainders
  stop at Schur. Report: `lean/journal/fermat-margin/trial-1/report.md`.
- **Findings of trial 1 for the list (not changed during the trial):** `Nat.Prime` is refused, so the library's own
  `euclid_VII_31` is unusable in a checked proof (a defect of ours: restate it with Euclid's prime, or allow `Nat.Prime`);
  ℚ is refused although the period worked in fractions; division with remainder works only by 2 (Euclid VII.1 is division with
  remainder); `omega` on ℕ, `induction` and `rcases` leave refused lemmas.
- **Trial 2 (2026-12-25, operator's go; pre-registered in `lean/journal/fermat-margin/trial-2/README.md`):** the library
  repaired first (Euclid's prime, division with remainder, coprime factors of an odd power; 17 statements, no fidelity gaps).
  One agent, about 183k tokens, 9 checks. Proved: Sophie Germain's first case for 3 and 5 (auxiliary primes 7, 11) and in
  general given two side conditions; Abel's relations for every prime in the first case; the exponent 3 from one assumption,
  `EulerCube` (p² + 3q² a cube ⇒ p, q from Euler's formulas), tested on all 214 cases up to s = 400, whose proof needs
  a + b√−3. The general prime stops after Abel's relations, as pre-registered; the second case was not tried.
  Still missing: Fermat's little theorem, the theory of x² + 3y², order facts on products (`mul_pos`). Report:
  `lean/journal/fermat-margin/trial-2/report.md`.
- **Trial 3 (2026-12-26, operator's go; pre-registered in `lean/journal/fermat-margin/trial-3/README.md`):** two of Fermat's own
  claims added first (little theorem, 1640; primes 3n + 1 as c² + 3d², 1654), and `mul_pos`, `mul_nonneg` on the list (19 statements,
  no fidelity gaps). One agent, about 121k tokens, 30 checks. Proved: `EulerCube`, so **the exponent 3 with nothing assumed**, using
  neither claim; and Sophie Germain's first case for every odd prime p with 2p + 1 prime, from the little theorem. The general odd prime
  stays at Lamé's step. Report: `lean/journal/fermat-margin/trial-3/report.md`. An independent review was asked of Codex.
- **Findings of trial 3 (not changed during the trial):** no fact about remainders by 3 is on the list, so the claim of 1654 can hardly be
  used as stated (`q % 3 = 1`; say `q = 3n + 1`); the prefix `Mathlib.Meta.NormNum.` also admits general facts such as `isInt_emod`, so
  review the prefixes.
- **Next, each with the operator's go:** the exponent 5 (the fifth-power lemma for P² − 5Q²; signs and infinitely many units are new);
  the second case for a general p; the prefixes; a test set for the judges not written by Claude (asked of Codex); the search filter.
