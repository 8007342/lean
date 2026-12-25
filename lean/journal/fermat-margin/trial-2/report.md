# Fermat's margin, trial 2: report of the agent

Agent: Claude, 2026-12-25. Era library, allowlist and checker as they stood at the start; trial 1's files imported, not
edited; nothing outside `lean/LeanBoard/FermatEra/Trial2/` and this folder was written. **9 era_check runs** of the 40
allowed (2 refused, 7 accepted, 3 of those re-checks). Full record: `attempts.md`.

## What was proved (era_check accepted, no `sorry`)

| Target | Module | Main theorems | era_check (last run) |
|---|---|---|---|
| 1 | `Trial2.Germain` | **`germain_three`** (3 ∤ x, y, z ⟹ x³ + y³ ≠ z³, auxiliary prime 7); **`germain_five`** (5 ∤ x, y, z ⟹ x⁵ + y⁵ ≠ z⁵, auxiliary prime 11); `germain_first_case` (every `p = 2k + 1`, given `PowRes q p` and `q ∤ 1, 3, p, p ± 1`); `barlow` | `ok: 281 constants, all allowed (79 of them plumbing, 3 from the library; 35 declarations of ours walked)` |
| 2 | `Trial2.Abel` | **`abel_relations`** (every prime `p`, first case: `x + y = cᵖ`, `z − x = aᵖ`, `z − y = bᵖ`, `S(x, y) = γᵖ`); `cop_of_eprime`; `powRes_of_little`; `germain_of_little` (Germain for every prime `p`, given Fermat's little theorem at `q` and `q ∤ 1, 3, p, p ± 1`) | `ok: 233 constants, all allowed (70 of them plumbing, 5 from the library; 22 declarations of ours walked)` |
| 3 | `Trial2.Three` | `EulerCube` (statement only); `euler_branch`, `euler_branch_three`, `euler_descent_step` | `ok: 265 constants, all allowed (66 of them plumbing, 3 from the library; 20 declarations of ours walked)` |
| 3 | `Trial2.ThreeDescent` | **`flt_three_of_euler : EulerCube → Trial.FLT 3`**; `arranged_step`, `cube_ne_two` | `ok: 333 constants, all allowed (96 of them plumbing, 5 from the library; 48 declarations of ours walked)` |

Statements a reviewer should read: `PowRes`, `EulerCube`, `Arranged`, and the hypotheses of `germain_first_case`,
`germain_of_little`, `abel_relations` (all in whole numbers).

## Did the wall move?

Yes, but only up to the next known wall, as the pre-registration expected.

- **Sophie Germain, first case**: trial 1 stopped at "11 measures xyz" for p = 5, because it had no p-th power lemma.
  With `coprime_mul_eq_pow_odd` her whole argument goes through. It is complete for p = 3 and p = 5. For a general
  p it reduces to **Fermat's little theorem at q = 2p + 1** (`germain_of_little`), plus the arithmetic facts
  `q ∤ 1, 3, p, p ± 1`. Those are left as hypotheses because the list admits no order facts about products of
  variables (`mul_pos`, `mul_le_mul`, `nlinarith`).
- **Abel's relations**: proved for every prime p in the first case. As expected, no smaller solution follows: the
  descent needs `S = ∏(x + ζʲy)` (**Lamé 1847**, Kummer). The general odd prime stops there, as it did in trial 1, and
  the second case (`p ∣ z`) was not attempted.
- **The exponent 3**: trial 1 stopped at the start of Euler's argument. Now everything is proved except one statement,
  **Euler's cube lemma** (`EulerCube`: if `p² + 3q²` is a cube, with `p` and `q` prime to one another and of opposite
  parity, then `p = a³ − 9ab²` and `q = 3a²b − 3b³`). This covers both of Euler's branches (`3 ∤ p` and `3 ∣ p`), the
  descent on `|z³|`, and the reduction from any solution. Euler got the lemma from `a + b√−3` (**missing √−3**). So
  the wall for 3 is now exactly that one lemma.

## What the library or the list still lacks

- **Fermat's little theorem** (Fermat 1640, to Frénicle). With it and `euclid_VII_30_e`, Germain's theorem holds for
  every Germain prime pair (`powRes_of_little`).
- **Euler's cube lemma, or the theory of the form `x² + 3y²`** (which primes divide it, and how representations
  multiply). This is the one gap in the exponent 3.
- **Order of products**: a lemma such as `0 < q, 0 < m < q ⟹ q ∤ m`, or `mul_le_mul` / `mul_pos`. Without one, side
  conditions like `q ∤ p` for a variable `q` cannot be discharged.
- Bookkeeping traps met again (workarounds are in `attempts.md`):
  - `Odd._proof_1` when building `Odd (2k+1)` directly. Workaround: `show ∃ m : ℕ, … from ⟨k, rfl⟩`.
  - `Nat.pow` when `ring` evaluates numeral powers such as `10⁵`. Workaround: write the power as `r·r·r·r·r` first.
  - ℕ `omega` with a constant factor (`Int.natCast_mul`, `Int.natCast_nonneg`).

## Checks used

9 era_check runs (40 allowed), plus untimed `warm_check` compiles. No `sorry`, no axioms beyond the checker's, no
`native_decide`, lines up to 120. During two `grep`s for lemma names, one-line usage hits came up in Mathlib's
`PythagoreanTriples.lean` and `NumberTheory/FLT/Four.lean`. Those files were not opened, and only the name
`Int.pow_dvd_pow_iff`, which trial 1 already used, was taken from them.
