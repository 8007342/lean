# Prior art: formal proofs of our problems elsewhere

A later search, which corrects this one for Erdős 835 and others: `research/lean/prior-art-2026-12-27.md`.

Status: search of 23 December 2026, by an AI model (Claude). "Read" means that the statement was read in its source at the
commit named in section 3. **Nothing was built or replayed here**, so "proved elsewhere" means: the theorem is in the source and we found
no `sorry` in its file. Links and notes for each problem are in `lean/problems.json` (`elsewhere.links`).

## 1. Result

1. Of our 23 entries, 10 have a stronger result proved in Lean elsewhere, 10 have the same result or its main case, 2 are partly proved, and 1 has no other proof that we found.
2. The nine entries marked "Not searched yet" all have a Lean proof elsewhere. Five of them are proved there in a stronger form.
3. **Erdős 889 was marked "none" and is now "exists".** The same statement has a Lean proof in `synsis/CanonLeanBridge`.
4. Only **Erdős 269 (infinitely many primes)** has no other proof that we found.
5. A Lean proof of the Riemann hypothesis has been public since 20 November 2026. Two `known` texts said that nobody had found a
   zero-free region of fixed width. They now say what was released, who checked it and what is missing.

## 2. Table

`formal` is the label in `lean/problems.json`. When a result elsewhere covers the main case but not all of ours, we chose the label that
claims less for us and said so in the text.

| Problem | What we prove | Best formal proof elsewhere | How it compares | `formal` |
|---|---|---|---|---|
| example-exists-prime-ge | A prime above every number | Mathlib, `Nat.exists_infinite_primes` | Same | exists |
| erdos-1084-easy-upper-d2 | f₂(n) < 3n | PALOMAR-2026-12-13-000011, linked by Formal Conjectures; page not opened | Stronger: 3n − c√n | stronger |
| erdos-889-v0-gt-1 | v₀(n) > 1 with eight exceptions | CanonLeanBridge, `erdos_889.variants.v0_gt_1` | Same statement and definitions | exists (was none) |
| erdos-269-infinite | The sum is irrational for infinitely many primes | None found | | none |
| mathlib-sperner | The number of cells with all colours is odd, for a simplex with any corners | `Solpin-manai/sperner-lean`, standard simplex; see `plan/sperner.md` | Ours follows from it by a change of coordinates | exists |
| erdos-835 | χ(J(2k,k)) > k + 1 for k = 3 to 8 | `stokes/erdos835-palomar`, k + 1 composite | Covers 3, 5, 7, 8, not 4 and 6 | part |
| ns-square-blowup | u′ = u² blows up at 1/a | BlowupZoo, `PowerODE.blowup` | More general: u^p, p > 1 | exists |
| ns-scaling | Scaling law, every dimension, no force | BlowupZoo, `dilate_residual`, `kineticEnergy_dilate` | Dimension 3 only, but with a force | exists (was unknown) |
| ns-energy-cancellation | ∫⟨(u·∇)v, v⟩ = 0 | PDEAtlas, `integral_inner_advection_eq_zero` | Same conditions, more general values | exists (was unknown) |
| ns-ladyzhenskaya | Planar inequality, some constant | Tau Ceti, `integral_norm_pow_four_le_of_finrank_eq_two` | Constant 1; also weak derivatives | stronger (was unknown) |
| ns-clay-definitions | Five tests of the definitions | Formal Conjectures, `const_solution` | Second test, part of the first | part |
| ns-periodic-uniqueness | Every dimension, viscosity ≥ 0 | NavierStokesAndEuler, `classical_uniqueness_on_Icc` | Dimension 3, viscosity > 0 | exists |
| ns-sobolev-six | L² gradient to L⁶ in space | Mathlib, `SobolevInequality` | General case | stronger |
| mertens-first | log x + O(1) | Tau Ceti; PrimeNumberTheoremAnd; Mathlib PR 41394; Isabelle; HOL Light; Metamath | Explicit constants | stronger (was unknown) |
| loomis-whitney | Dimension 3, for functions | BlowupZoo, `tripleSliceBound`; HOL Light | Same after squaring | exists (was unknown) |
| polya-vinogradov | Primitive characters, some constant | Tau Ceti; grh-lean; Isabelle | Explicit; every non-principal character | stronger (was exists) |
| mertens-second | Some M, error O(1/log x) | As for the first theorem, without HOL Light and Metamath | M identified, explicit error | stronger (was unknown) |
| smooth-extension | Smooth extension past an endpoint | NavierStokesAndEuler, `extension_contDiff` | Bounded derivatives instead of limits; more variables | exists |
| zeta-zeros-near-height | Distinct zeros, Re s ≥ 1/2 | Tau Ceti; IEANTN, `zeta_local_zero_count` | Whole strip, with multiplicity | stronger (was unknown) |
| liouville-space | Smooth bounded harmonic functions | Tau Ceti, `apply_eq_apply_of_bounded`; PDEAtlas | Two derivatives; values in a normed space | stronger (was part) |
| zeta-zero-free-region | Ninth power of the logarithm | Tau Ceti; strongpnt; YinkaiYu; Isabelle | First power | stronger |
| mertens-third | Some positive limit | Tau Ceti; PrimeNumberTheoremAnd; Mathlib PR 41394; Isabelle | Limit identified (Lean), with a rate | stronger (was unknown) |
| zeta-classical-zero-free | First power of the logarithm | The same as for the ninth power | Same up to the constant | exists (was unknown) |

Not proofs, though they look like it: the closed pull requests 2504, 2548, 2565, 2712, 2804, 3073, 3089, 3234 and 3320 of Formal
Conjectures (March 2026) mark Erdős 269, 835, 889 and 1084 as "formally solved". We read all nine changes: they only change a label, and link no proof. `e-271828/riemann-von-mangoldt-formalized` defines the
number of zeros by the formula that it then proves, so it does not count zeros.

## 3. Where we searched

**Read in full source, by text search** (shallow clones, commit in brackets):
Mathlib master (`788cec4431`, 23 December 2026) and v4.37.1; Tau Ceti (`5bfb6b7ff5`); PrimeNumberTheoremAnd (`c428111924`, and `471f10c816` before its Mertens file moved);
IEANTN (`c5279c5613`); strongpnt (`2f5835c322`); YinkaiYu's zero-free region (`fd17e0b622`); Formal Conjectures (`e95b322684`); Carleson (`e91a52f1c5`);
BlowupZoo (`1345df2c00`); PDEAtlas (`3109340137`); NavierStokesAndEuler (`f9e8bc5b38`); the Riemann hypothesis repositories (`cd18123470`, `72fead102f`, `dfb571ff83`);
CanonLeanBridge (`be79cefda7`); Lean 3 mathlib (`65a1391a01`); the Archive of Formal Proofs mirror (`3ef660024a`); HOL Light (`a2a2741e6c`) and its Navier–Stokes
project (`413c156727`); Metamath `set.mm` (`8780e96268`); MathComp Analysis (`ad5cd75386`) and mathcomp-extra (`21d2e1c763`).

**Searched by title only:** GitHub repositories, issues and pull requests, and the open web.

**Not searched or not reachable:**
- GitHub code search needs a login that we did not have. A proof in a small repository with an unhelpful name can be missing here.
- Mizar and Reservoir were not searched. For Rocq we searched only the two projects above.
- `erdosproblems.com` answers but refuses automated reading. We used its public database (`teorth/erdosproblems`) instead.
- `palomar-registry.org`, `projecteuclid.org`, `eudml.org`, `dlmf.nist.gov`, `encyclopediaofmath.org`, `mathworld.wolfram.com`, `terrytao.wordpress.com` and
  `aeb.win.tue.nl` could not be opened. That is why several references are to Wikipedia. A person should replace them with the papers.
  (On 26 December 2026 `aeb.win.tue.nl` opened, and we read its page on Johnson graphs.)

## 4. How to repeat it

1. Clone each repository with `git clone --depth 1`, and note the commit.
2. Search the sources for the name of the theorem, for the names of its people, and for the shape of its statement. Quote file patterns: an unquoted `*.lean`
   can make the shell stop with no matches, which looks like an empty result.
3. Read the statement and its definitions. Compare the hypotheses, the constant, the dimension, and which objects are counted.
4. Search the file for `sorry`, `axiom` and `native_decide`, and check that the theorem is not in a "challenge" file, where gaps are intended.
5. For Formal Conjectures, also read open and closed pull requests: a proof can exist before the source links it, and a label can exist without a proof.
6. Write the date in `elsewhere.searched`, pin each link to a commit, and say in its note what was read.

## 5. What a specialist would question in our statements

Nothing here is false. Each point is a place where the page says more, or less, than the Lean statement.

**The text or formula leaves out something that matters**
1. `polya-vinogradov`: the statement is for primitive characters. `plain` ("A Dirichlet character") and `latex` do not say so. For the trivial character the claim is false.
2. `zeta-zeros-near-height`: `plain` says "there are at most about log T zeros" near height T. We count distinct zeros with real part at least 1/2 only. `latex` and `notes` are right. The usual theorem counts the whole strip with multiplicity.
3. `erdos-269-infinite`: the Lean sum starts one step early. Its first term is the empty least common multiple, so 1 is added to the sum in `latex`. Whether the total is irrational does not change. The definition is upstream's.
4. `ns-scaling`: `latex` shows the velocity but not the pressure, `ℓ² p(ℓ²t, ℓx)`, and does not say ℓ > 0. In `plain`, "In space it has less" needs ℓ > 1. If the energy is infinite, both sides are 0 in Lean and the law says nothing.
5. `ns-energy-cancellation`, `ns-ladyzhenskaya`, `ns-sobolev-six`: `latex` leaves out compact support and one continuous derivative. In the first, only v has compact support. The size of Du is the operator norm; many books use the sum of squares, which changes only the constant.
6. `liouville-space`: the function is smooth and real. `latex` does not say so. Two derivatives are enough, and a bound on one side is enough.
7. `loomis-whitney`: dimension 3 only. `known` speaks of every dimension, and `plain` of a body, which is the special case of functions that are 0 or 1.
8. `ns-clay-definitions`: `latex` shows the equation, not the five tests.

**The constant is only said to exist**
9. `mertens-first`, `mertens-second`, `mertens-third`, `polya-vinogradov`, `zeta-zeros-near-height`, both zero-free regions, `ns-ladyzhenskaya`, `ns-sobolev-six`. The notes say so.
10. `mertens-second`: M is not identified, though the statement forces its value. `known` gives 0.2615, which we do not prove.
11. `mertens-third`: the limit is not identified as e^(−γ), and there is no rate. For a specialist, the value of the constant is the main part of the theorem.

**Definitions**
12. `ns-periodic-uniqueness`: a solution must have a periodic pressure, as in Clay's correction. Without that, uniqueness is false. We say nothing about the pressure being unique.
13. `ns-scaling`: the momentum equation is asked for t > 0 only, and follows at t = 0 by continuity.
14. `erdos-889-v0-gt-1`: k = 0 is allowed, so n itself counts. `plain` can be read as numbers after n only.
15. `mathlib-sperner` (stated and proved here on 2026-12-26): it counts all faces with all colours; that these have n + 1 vertices is proved, but not said in the statement.
