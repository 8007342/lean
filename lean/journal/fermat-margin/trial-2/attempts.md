# Fermat's margin, trial 2: attempts

Each entry: target, idea, file, first line of `lua scripts/era_check.lua <module>`, and for a refusal where it broke.
Files are under `lean/LeanBoard/FermatEra/Trial2/`. Compiles were checked with `scripts/warm_check.lua` (not counted);
only era_check runs are counted.

Note on reading: two `grep` calls for lemma names (`Int.pow_dvd_pow_iff`, `IsCoprime.*`) printed one-line usage hits that
happened to lie in Mathlib's `PythagoreanTriples.lean` and `NumberTheory/FLT/Four.lean` (a `rw [← Int.pow_dvd_pow_iff ...]`
line each). Those files were not opened; nothing from them was used beyond the name, which trial 1 already used.

## 1. Target 1, Sophie Germain's theorem, first case (era_check 1)

Idea: her argument in whole numbers. Primitive solution, written `xᵖ + yᵖ + wᵖ = 0`; Barlow's factor step
(`barlow`: `(y + w)·S(y, w) = (−x)ᵖ`, the factors prime to one another, so both are p-th powers by the library's new
`coprime_mul_eq_pow_odd`); then modulo `q = 2p + 1`: p-th powers are `0, ±1` (`PowRes q p`, a hypothesis in the general
theorem, proved by remainders via `euclid_VII_1_division` for 7 and 11), so `q` measures `x` (say), then `A`, and
`αᵖ = S ≡ p (mod q)`, impossible. File `Germain.lean`.
Result: `forbidden: 2 of 287 constants (79 allowed as plumbing, 3 from the library; 35 declarations of ours walked)`:
`Odd._proof_1` (in `barlow`, from `⟨k, rfl⟩ : Odd (2k+1)`, the same trap as trial 1's entry 11) and `Nat.pow` (in
`powRes_eleven`: `ring` evaluated numeral powers like `10⁵` by `Nat.pow`; `6³` in the table for 7 was fine).
Bookkeeping, not mathematics; no known trap.

## 2. Target 1 (era_check 2) — ACCEPTED

Idea: `Odd (2k+1)` given as `show ∃ m : ℕ, 2k+1 = 2m+1 from ⟨k, rfl⟩` (the ℕ literal 2, no `Odd._proof_1`); the fifth
powers kept as `r·r·r·r·r` before the remainder is substituted. Theorems: `germain_first_case` (general `p = 2k + 1`
given `PowRes q p` and `q ∤ 1, 3, p, p ± 1`, and "not measured by p ⟹ prime to p"), `barlow`, `germain_core`,
`powRes_seven`, `powRes_eleven`, `cop_three`, `cop_five`, **`germain_three`**, **`germain_five`**.
Result: `ok: 281 constants, all allowed (79 of them plumbing, 3 from the library; 35 declarations of ours walked)`.

## 3. Target 2, Abel's relations; target 1 in general (era_check 3) — ACCEPTED

Idea: a number not measured by Euclid's prime `p` is prime to `p` (`cop_of_eprime`): `euclid_VII_2_measure` gives the
greatest common measure `g` with `p = P'·g`; `Int.natAbs_natCast`, `Int.natAbs_mul` turn that into `g ∣ p` in ℕ, so
`g = 1` or `g = p` (VII def. 11). `oddCount k = ↑(2k + 1)` by counting up (each step `rfl`). Then `barlow` three times
gives **Abel's relations** `x + y = cᵖ`, `z − x = aᵖ`, `z − y = bᵖ`, `S(x, y) = γᵖ` for every prime `p = 2k + 1` in the
first case (`abel_relations`). Also `powRes_of_little` (Fermat's little theorem at `q` plus VII.30 on
`(aᵖ − 1)(aᵖ + 1)` gives `PowRes q p`) and `germain_of_little` (Germain's first case for every prime `p`, given
Fermat's little theorem at the auxiliary prime `q` and `q ∤ 1, 3, p, p ± 1`). File `Abel.lean`.
Result: `ok: 233 constants, all allowed (70 of them plumbing, 5 from the library; 22 declarations of ours walked)`.
What it does not give: no smaller solution (no descent from Abel's relations; the next step is Lamé's ℤ[ζ], **Lamé
1847**), and Germain's general theorem still rests on Fermat's little theorem (1640, not in the library) and on the
side conditions `q ∤ 1, 3, p, p ± 1`, left as hypotheses because comparing `q·c` with a number below `q` needs order
facts about products that the list does not admit (no `mul_pos`, `mul_le_mul`, `nlinarith`).

## 4. Target 3, the exponent 3 by Euler's route (era_check 4) — ACCEPTED (conditional)

Idea: Euler 1770. `x = p + q`, `y = p − q`, `x³ + y³ = 2p(p² + 3q²)`. **Euler's cube lemma** stated as a hypothesis
`EulerCube` (`p² + 3q² = s³`, `p ⊥ q`, opposite parity ⟹ `p = a³ − 9ab²`, `q = 3a²b − 3b³`). From it, both branches:
`3 ∤ p` gives `2a, a − 3b, a + 3b` cubes (`euler_branch`); `3 ∣ p = 3r` gives `2b, a − b, a + b` cubes
(`euler_branch_three`, with `3 ∣ W` from `W³ = 18r…` by `cop_three`); all coprimality from the definition of
`IsCoprime` and `coprime_mul_eq_pow_odd`. `euler_descent_step` assembles them. File `Three.lean`.
Result: `ok: 262 constants, all allowed (66 of them plumbing, 3 from the library; 20 declarations of ours walked)`.
Where it stops: `EulerCube` itself. Euler obtained it from `p + q√−3 = (a + b√−3)³` assuming unique factorisation
there (**missing √−3**, the known trap); the honest repair is the theory of the form `x² + 3y²` (which primes divide it,
how representations compose), not in the library.

## 5. Target 3, closing the descent from `EulerCube` (era_check 5)

Idea: the new solution from Euler's step already has its even member on the right (`u³ = 2a` or `2b`), so the measure
`|z³|` works: `z³ = (x + y)(x² − xy + y²)`, the second factor `> 1` (else `x = y = ±1` and `z³ = ±2`, no cube is `±2`),
and `|u³| ≤ |u³v³t³| ≤ |x + y| < |z³|`, all in ℕ with `Int.natAbs_mul`, `Nat.le_mul_of_pos_right`,
`Int.natAbs_lt_iff_sq_lt`, `Int.le_self_sq`. The library's `descent` on `Arranged`; the start uses trial 1's
`flt_of_primitive` and a parity split (one of `x, y, −z` is even). File `ThreeDescent.lean`.
Result: `forbidden: 2 of 334 constants (96 allowed as plumbing, 5 from the library; 48 declarations of ours walked)`:
`Int.natCast_mul`, `Int.natCast_nonneg` in `nat_chain_nine` (ℕ `omega` with `X = 9 * W`): trial 1's ℕ-omega trap.

## 6. Target 3 (era_check 6) — ACCEPTED (conditional on `EulerCube`)

Idea: `W ≤ W * 9` by `Nat.le_mul_of_pos_right`, and an omega chain without constants. Before this run `Three.lean` was
extended so the branches also return `IsCoprime v³ t³` and `v³, t³` odd (needed for the next arranged solution).
Theorem **`flt_three_of_euler : EulerCube → Trial.FLT 3`**, with `arranged_step`, `no_arranged`, `cube_ne_two`,
`second_factor_gt_one`.
Result: `ok: 333 constants, all allowed (96 of them plumbing, 5 from the library; 48 declarations of ours walked)`.

## 7. Target 3, re-check of the extended `Three.lean` (era_check 7) — ACCEPTED

`ok: 265 constants, all allowed (66 of them plumbing, 3 from the library; 20 declarations of ours walked)`.

## 8–9. Re-checks after wrapping two lines over 120 characters (era_check 8, 9) — ACCEPTED

`Three`: `ok: 265 constants, all allowed (66 of them plumbing, 3 from the library; 20 declarations of ours walked)`.
`ThreeDescent`: `ok: 333 constants, all allowed (96 of them plumbing, 5 from the library; 48 declarations of ours walked)`.

## Target 4, the general odd prime (no new file)

The factorisation goes exactly as far as `abel_relations` (entry 3): in the first case, for every prime `p`, the
Barlow–Abel relations and `S(x, y) = γᵖ`. Germain's contradiction modulo `2p + 1` (`germain_of_little`) needs Fermat's
little theorem at `2p + 1`, and it works only for `p` with such an auxiliary prime (her and Legendre's extension to
`4p + 1, 8p + 1, …` was not attempted; **Sophie Germain's auxiliary primes**: her method needs one for each `p` and
proves only the first case, never the second). The second case (`p ∣ z`) was not attempted. No smaller solution follows from
Abel's relations: the descent needs `S(x, y) = ∏(x + ζʲy)` in ℤ[ζ], **Lamé 1847**, and Kummer's ideals.
