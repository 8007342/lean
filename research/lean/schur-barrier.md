# Schur's theorem: the barrier for Fermat by congruences

Plan: `plan/fermat-margin.md`, part 6. Searched 2026-12-23, and again on 2026-12-27.

## The theorem

I. Schur, "Über die Kongruenz xᵐ + yᵐ ≡ zᵐ (mod p)", Jahresbericht der DMV 25 (1916), 114–117.

- **Colouring form.** For every k there is S(k) such that every colouring of 1, …, S(k) with k colours has a
  monochromatic x + y = z.
- **Congruence form.** For every n ≥ 1 there is N such that for every prime p > N the congruence xⁿ + yⁿ ≡ zⁿ (mod p)
  has a solution with p ∤ xyz. So no argument that only looks at remainders modulo primes can prove Fermat's Last Theorem.

## Prior art (what was read)

| Where | Commit | What it has |
|---|---|---|
| Mathlib (local, `lean/.lake/packages/mathlib`) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (v4.37.1) | No Schur theorem, no Schur number, no multi-colour Ramsey for triangles. Nearby: `Hindman.lean` (Hindman's theorem, for colourings of a whole infinite semigroup; implies the infinite form of Schur, not the finite one), `HalesJewett.lean` (`Combinatorics.exists_mono_homothetic_copy`, van der Waerden type). `scripts/find_lemma.lua`: "Mathlib seems to lack this". |
| github.com/mysticflounder/schur-538 | `14666b32e8bf875ec7f49af844b12f3b3ae9e78a` | **Colouring form for every k**: `lean-upper-bound/ClassicalSchur/Ramsey.lean` (`TriangleRamsey`, `ramseyBound`, `triangleRamsey_ramseyBound`) and `SchurBound.lean` (`not_coveredBySumFree_Icc_of_triangleRamsey`); plus S(6) ≥ 538 and S(5) ≤ 321. CC BY 4.0. No congruence form. |
| github.com/mysticflounder/schur-numbers-research | `52e9dc07eb705b1f3073e33f887b95ddcbfe29e4` | Schur colourings, specific bounds; uses `ZMod 157` for a periodic colouring, not Fermat's congruence. |
| github.com/mysticflounder/modular-schur | `7c91cf3c5ca9b50354a74344dce71a28c9fefa01` | Modular Schur numbers (sum-free partitions of residues of ZMod m). Not Fermat's congruence. |
| github.com/Hephaestus-Zero/schur-thresholds | `dcb8bfa2441a11fe86b580bc014aa97b798436e2` | Two-colour weak Schur thresholds. Not the general theorem. |
| github.com/xiao-qiu-qiu/interval-schur-lean | `820da2c25b75a00c8fc3890da5beda9e741d333a` | Interval Schur number I(4) = 41. Not the general theorem. |
| api.github.com repository search (`schur language:Lean`, `schur theorem lean4`, `schur number lean`, `fermat schur`) | 2026-12-23 | The repositories above, plus unrelated Schur's lemma / Schur complement / Schur polynomial projects. Code search needs a sign-in and was not available. |

Found: the colouring form in Lean (schur-538). Not found: the congruence form in Lean, anywhere searched. So it is stated
and proved here.

**Added on 27 December 2026.** We searched atlas-lean and formal-papers, by content. The congruence form is not stated there. The colouring form is in both.
formal-papers also counts the pairs with `xᵉ + yᵉ = a` in a finite field (`FieldTheory/Finite/PowerWaring.lean`, line 536, public since 4 December 2026).
For large primes the congruence form follows from that count in a few steps, on paper. The steps are in `research/lean/atlas-paperlib-check.md`.

## The classical proof

1. **Ramsey for triangles, many colours (pigeonhole).** R(0) = 2, R(k+1) = (k+1)(R(k) − 1) + 2. Colour the pairs of at
   least R(k+1) points with k+1 colours. The least point x₀ is joined to the others, at least (k+1)(R(k) − 1) + 1 of them,
   so one colour a joins it to a set F of at least R(k) points. If a pair y < z of F has colour a, then x₀, y, z is
   monochromatic; otherwise F's pairs use k colours, and induction gives a triangle.
2. **Schur, colouring form.** Colour the pair i < j of 0, …, N by the colour of j − i. A monochromatic triangle i < j < l
   gives x = j − i, y = l − j, z = l − i = x + y of one colour.
3. **Schur, congruence form.** (ZMod p)ˣ is cyclic with a generator g. Colour the residue d = gᵉ by e mod n: at most n
   colours, one per coset of the n-th powers, since gᵉ = g^(e mod n) · (g^(e div n))ⁿ. Apply 2 to 0, …, p − 1 with
   p > R(n): the differences lie in 1, …, p − 1 and are nonzero mod p. A monochromatic x + y = z gives
   g^r uⁿ + g^r vⁿ = g^r wⁿ with units u, v, w; cancel g^r.

## Here

- Statement (trusted): `lean/LeanBoard/Statements/SchurFermat.lean`, `SchurFermat.exists_nonzero_fermat_mod_prime`:
  `∀ n ≥ 1, ∃ N, ∀ p prime, N < p → ∃ x y z : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n`.
- Proof: `lean/LeanBoard/Proofs/SchurFermat.lean` with `SchurFermat/Ramsey.lean` (step 1, written here in the same shape as
  schur-538's `TriangleRamsey`, own proof) and `SchurFermat/Cosets.lean` (step 3, discrete logarithm by
  `IsCyclic.exists_monoid_generator`). N = R(n). Checked on the warm Lean (`warm_check`, run `schur`): ok, no sorry.
- Sanity checks (by `decide`, not kept): for n = 3 there is no nonzero solution mod 7 or mod 13, and there is one mod 19,
  so the bound N does real work; without x ≠ 0 the statement is trivially true (x = 0, y = z = 1).
- What it leaves out: the explicit bound (Schur's N ≈ e·n!), and prime powers.
