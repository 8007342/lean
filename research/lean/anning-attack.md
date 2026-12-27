# Adversarial Audit: `erdos_ulam_problem.variants.anning_erdos` (Row T)

- **Date:** 2026-12-27
- **Auditor:** Antigravity (`macuahuitl/lean-5`)
- **Target:** `origin/work/4169-anni` (`0ce92bd4`), four files: `lean/LeanBoard/Statements/AnningErdos.lean`, `lean/LeanBoard/Proofs/AnningErdos.lean`, `lean/LeanBoard/Anning/Bound.lean`, `lean/LeanBoard/Anning/Test.lean`.
- **Verdict:** **SOUND** — no logical, algebraic, cardinality, edge-case, or hypothesis-leak flaw found. One minor non-blocking citation note is listed below.

## Build, Axioms & Hygiene Checks

- `LEAN_NUM_THREADS=2 lake build LeanBoard.Anning.Bound LeanBoard.Anning.Test LeanBoard.Statements.AnningErdos LeanBoard.Proofs.AnningErdos`: **succeeded (18454 jobs)**.
- `#print axioms` on all 11 declarations (`ErdosUlamProblem.erdos_ulam_problem.variants.anning_erdos`, `LeanBoard.Anning.{on_a_line,card_le,few_points,card_fibre_le,quadratic}`, `LeanBoard.Anning.Test.{whole_line,triangle,pt_on_circle,rational_circle,as_many_as_you_like}`): **only `[propext, Classical.choice, Quot.sound]`**.
- Grepped `0ce92bd4` for `sorry`, `axiom`, `native_decide`, `admit`, `unsafe`, `implemented_by` across all four files: **clean (0 hits)** outside the expected `sorry` on `Statements/AnningErdos.lean:38`.

## Attack Vectors Checked

1. **Statement parity vs `google-deepmind/formal-conjectures`:**
   - Checked word for word against `google-deepmind/formal-conjectures` commit `43e3765f4d82ffb28063d87c8baa201f2f010031`, `FormalConjectures/Wikipedia/ErdosUlamProblem.lean:81-87`:
     - Exact name `erdos_ulam_problem.variants.anning_erdos`, exact namespace `ErdosUlamProblem` (matches upstream file), exact type signature `(S : Set (EuclideanSpace ℝ (Fin 2))) (hinf : S.Infinite) (hd : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = (n : ℝ)) : ∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)}`.
   - `Statements/AnningErdos.lean` and `Proofs/AnningErdos.lean` have identical signatures and docstrings.
   - *Non-blocking note:* `Statements/AnningErdos.lean:9` cites commit `e95b32268476da9890c46b093634bdd19b2454d2`; our shallow clone checked `43e3765f4d82ffb28063d87c8baa201f2f010031` and confirmed exact signature match there (`e95b3226` itself was not fetched).

2. **The bound `2 (2a + 1) (2b + 1)` — does it count `A`, `B`, `C` too?**
   - **Yes.** In `card_le`, `hd` applies to every `P ∈ S`, including `A`, `B`, and `C`:
     - `A` maps to `(-dist A B, -dist A C)`,
     - `B` maps to `(dist A B, dist A B - dist B C)`,
     - `C` maps to `(dist A C - dist B C, dist A C)`.
   - All three lie in `Icc (-(a : ℤ)) a ×ˢ Icc (-(b : ℤ)) b` by `abs_dist_sub_le` and are therefore included in `S.encard ≤ (2 * (2 * a + 1) * (2 * b + 1) : ℕ)`.
   - For the 3–4–5 triangle (`a = 3, b = 4`), `2 * 7 * 9 = 126` is a valid (non-sharp) upper bound, verified in the `example` in `Anning/Test.lean`.
   - In `card_le`'s docstring (`Bound.lean:170`), writing `2 (2 |AB| + 1) (2 |AC| + 1)` is valid because under `hd`, `dist A B` and `dist A C` are nonnegative integers so they can be passed as `a, b : ℕ`.

3. **Quadratic non-degeneracy (`v = 0` and `r = 0`) and fiber bound (`card_fibre_le`):**
   - `quadratic` proves `¬ (a = 0 ∧ b = 0 ∧ c = 0)` using only `a = 0` and `c = 0`:
     - `c = 0` forces `β = 0` and `γ = 0` (since `D = cross A B C ≠ 0`), hence `k² = |B|²` and `m² = |C|²`;
     - `a = 0` then forces `(k m - B · C)² = 0`, hence `D² = |B|²|C|² - (B · C)² = 0`, contradicting `D ≠ 0`.
   - This rules out the degenerate case `v = 0` cleanly; `r = 0` (`P = A`) is also handled without division.
   - `card_fibre_le` shows `dist · A` is injective on each fiber `(k, m)` (given equal `dist · A`, `dist · B`, `dist · C`, subtracting `dist_sq` gives a homogeneous linear system with determinant `cross A B C ≠ 0`). Thus every pair `(k, m)` holds at most `2` points of the entire plane `E`.

4. **Unit circle test (`rational_circle`) and `as_many_as_you_like`:**
   - `pt n = !₂[co n ^ 2 - si n ^ 2, 2 * co n * si n]` with `co n = (m² - 1)/(m² + 1)`, `si n = 2m/(m² + 1)`, `m = n + 2` satisfies `dist (pt n) 0 = 1` (`pt_on_circle`).
   - Spot-checked `i = 0 (m = 2), j = 1 (m = 3)`: `pt 0 = (-7/25, 24/25)`, `pt 1 = (7/25, 24/25)`, `dist = 14/25`; formula `dist_pt_eq` gives `|4 * (2*8 - 3*3)| / (5*10) = 28/50 = 14/25`.
   - `pt_injective` establishes infinitude of `Set.range pt`, `first_three` proves `pt 0, pt 1, pt 2` are not collinear (`cross ≠ 0` under any nonzero scaling `D`).
   - `as_many_as_you_like N` scales `pt 0, …, pt (N + 2)` by `M²` with `M = ∏_{n < N+3} ((n+2)² + 1) > 0`, giving a `Finset` of cardinality `N + 3` with pairwise integer distances and not on one line.

5. **No hidden use of `S` being discrete (or closed, bounded, countable):**
   - `few_points` establishes `S.Finite` purely from the uniform finite-subset bound `∀ s : Finset E, (s : Set E) ⊆ S → s.card ≤ 2 * (2 * a + 1) * (2 * b + 1)` via `Set.Infinite.exists_subset_card_eq`.
   - No topology, discreteness, compactness, closedness, countability, or `dist ≥ 1` lemma is invoked anywhere in `Bound.lean` or `Proofs/AnningErdos.lean`.
