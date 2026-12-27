# Prior art: formal proofs of our problems elsewhere

**Corrected twice.** First by `research/lean/prior-art-2026-12-27.md`. Then by Antigravity, an AI agent of another make, which tried to refute that
table and did: `research/lean/prior-art-attack.md`. Every theorem here that had "none found" for the whole statement has an earlier Lean proof.
Before you write "none found" on a page, follow section 0.

## 0. Rule: before a page says "none found"

1. **Search by the upstream name.** Take the name of the statement in its source, such as `erdos_269.variants.infinite`, and look for it in the
   file names and the text of each collection below. Then search for the shape of the statement.
2. **Always these:** Mathlib with its Archive and `docs/1000.yaml`; `lefttosolve2/open-math-agents` (its files are named after the statements of
   Formal Conjectures); `google-deepmind/formal-conjectures` and `ChironTheCentaur/formal-conjectures-proofs`; `cslib-community/cslib-frontier`;
   **`facebookresearch/atlas-lean`** (`library/MathlibExt`, `library/CSLibExt`; older commits have these folders at the top);
   `google-deepmind/formal-papers` (PaperLib); `rjwalters/lean-genius`; Compfiles; Tau Ceti; the Palomar registry. Outside Lean: the Isabelle Archive of Formal Proofs, HOL Light, Metamath,
   and what can be reached of Rocq and Mizar. **If a project has moved, search the new place too.** Its README or its last commits say so.
3. **Let a second AI, of another make, try to refute it.** Give it the statement and the sentence "none found", not our reasons. Its report is kept in
   `research/lean/`, with what it rejected and where it could not look.
4. **Read each find in the source** before it goes on a page: the statement, its conditions, its date, and any `sorry`.
5. **Until 1 to 4 are done, the page says "not searched yet".** After that it says "we found none", with the date and the places we could not search.
   Never "first".
6. **When we were wrong, the page says so**, says what was missed, and names who found it.

**Why.** On 23 and 27 December 2026 we wrote that Erdős 269 (infinitely many primes) had no other Lean proof. It had one since 27 November, under
the upstream name, in a public collection that we had not opened. How to list that collection without all its files: clone it with
`--filter=blob:none --no-checkout`, then `git ls-tree -r --name-only HEAD`.

On 27 December we wrote "none found" for "NP is closed under union", in a research file. It was in `cslib-frontier` since 9 November at the latest. We had
searched `complexitylib`, the place that this project had left. No page had said it yet: `research/lean/np-closure-prior-art.md`.

On 27 December we also found `facebookresearch/atlas-lean`, with 74,815 Lean files. It had four of our theorems before us: Anning and Erdős, Bonse's
inequality, the numbers like 30, and the prime polynomials. One page had said "we found no Lean proof". To read its text, fetch only one folder: clone as
above, then `git sparse-checkout set --no-cone '/library/'` and `git checkout HEAD`.

Status: search of 23 December 2026, by an AI model (Claude). "Read" means that the statement was read in its source at the
commit named in section 3. **Nothing was built or replayed here**, so "proved elsewhere" means: the theorem is in the source and we found
no `sorry` in its file. Links and notes for each problem are in `lean/problems.json` (`elsewhere.links`).

## 1. Result

These are the results of 23 December. Items 1 and 4 were wrong.

1. Of our 23 entries, 10 have a stronger result proved in Lean elsewhere, 10 have the same result or its main case, 2 are partly proved, and 1 has no other proof that we found.
2. The nine entries marked "Not searched yet" all have a Lean proof elsewhere. Five of them are proved there in a stronger form.
3. **Erdős 889 was marked "none" and is now "exists".** The same statement has a Lean proof in `synsis/CanonLeanBridge`.
4. ~~Only Erdős 269 (infinitely many primes) has no other proof that we found.~~ It has one, of 27 November 2026, by ysanatomic in open-math-agents.
5. A Lean proof of the Riemann hypothesis has been public since 20 November 2026. Two `known` texts said that nobody had found a
   zero-free region of fixed width. They now say what was released, who checked it and what is missing. Such a region was in fact public in
   Lean since 12 October 2026: `AxiomMath/DedekindZetaZeroFree`.

## 2. Table

The table is that of 23 December, with the rows changed that Antigravity’s report of 27 December corrected.
`formal` is the label in `lean/problems.json`. When a result elsewhere covers the main case but not all of ours, we chose the label that
claims less for us and said so in the text.

| Problem | What we prove | Best formal proof elsewhere | How it compares | `formal` |
|---|---|---|---|---|
| example-exists-prime-ge | A prime above every number | Mathlib, `Nat.exists_infinite_primes` | Same | exists |
| erdos-1084-easy-upper-d2 | f₂(n) < 3n | open-math-agents (26 and 27 Nov 2026); ChironTheCentaur/formal-conjectures-proofs (30 Nov, 5 Dec 2026) | The same statement, and 3n − c√n | stronger |
| erdos-889-v0-gt-1 | v₀(n) > 1 with eight exceptions | open-math-agents (26 Nov 2026); CanonLeanBridge, `erdos_889.variants.v0_gt_1` | Same statement and definitions | exists (was none) |
| erdos-269-infinite | The sum is irrational for infinitely many primes | open-math-agents, by ysanatomic (27 Nov 2026) | Same statement | exists (was none) |
| mathlib-sperner | The number of cells with all colours is odd, for a simplex with any corners | `Solpin-manai/sperner-lean`, standard simplex; see `plan/sperner.md` | Ours follows from it by a change of coordinates | exists |
| erdos-835 | χ(J(2k,k)) > k + 1 for k = 3 to 8 | `ibrahimmian36/veles` (1 Oct 2026); open-math-agents (27 Nov 2026) | Same statement | exists (was part) |
| ns-square-blowup | u′ = u² blows up at 1/a | BlowupZoo, `PowerODE.blowup` | More general: u^p, p > 1 | exists |
| ns-scaling | Scaling law, every dimension, no force | BlowupZoo, `dilate_residual`, `kineticEnergy_dilate` | Dimension 3 only, but with a force | exists (was unknown) |
| ns-energy-cancellation | ∫⟨(u·∇)v, v⟩ = 0 | PDEAtlas, `integral_inner_advection_eq_zero` | Same conditions, more general values | exists (was unknown) |
| ns-ladyzhenskaya | Planar inequality, some constant | Tau Ceti, `integral_norm_pow_four_le_of_finrank_eq_two` | Constant 1; also weak derivatives | stronger (was unknown) |
| ns-clay-definitions | Five tests of the definitions | Formal Conjectures, `const_solution` | Second test, part of the first | part |
| ns-periodic-uniqueness | Every dimension, viscosity ≥ 0 | NavierStokesAndEuler, `classical_uniqueness_on_Icc` | Dimension 3, viscosity > 0 | exists |
| ns-sobolev-six | L² gradient to L⁶ in space | Mathlib, `SobolevInequality` | General case | stronger |
| mertens-first | log x + O(1) | Tau Ceti; PrimeNumberTheoremAnd; Mathlib PR 41394; Isabelle; HOL Light; Metamath (`rplogsum`) | Explicit constants | stronger (was unknown) |
| loomis-whitney | Dimension 3, for functions | BlowupZoo, `tripleSliceBound`; HOL Light | Same after squaring | exists (was unknown) |
| polya-vinogradov | Primitive characters, some constant | Tau Ceti; grh-lean; Isabelle; HOL Light | Explicit; every non-principal character | stronger (was exists) |
| mertens-second | Some M, error O(1/log x) | As for the first theorem, without Metamath; HOL Light `MERTENS_RECIP` | M identified (not in HOL Light), explicit error | stronger (was unknown) |
| smooth-extension | Smooth extension past an endpoint | NavierStokesAndEuler, `extension_contDiff` | Bounded derivatives instead of limits; more variables | exists |
| zeta-zeros-near-height | Distinct zeros, Re s ≥ 1/2 | Tau Ceti; IEANTN, `zeta_local_zero_count` | Whole strip, with multiplicity | stronger (was unknown) |
| liouville-space | Smooth bounded harmonic functions | Tau Ceti, `apply_eq_apply_of_bounded`; PDEAtlas | Two derivatives; values in a normed space | stronger (was part) |
| zeta-zero-free-region | Ninth power of the logarithm | Tau Ceti; strongpnt; YinkaiYu; Isabelle; HOL Light `ZF_ZETA_LINE` (ninth power) | First power | stronger |
| mertens-third | Some positive limit | Tau Ceti; PrimeNumberTheoremAnd; Mathlib PR 41394; Isabelle; HOL Light `MERTENS_PRODUCT_LOG` (a bound for the logarithm, constant not named) | Limit identified (Lean), with a rate | stronger (was unknown) |
| zeta-classical-zero-free | First power of the logarithm | AxiomMath/DedekindZetaZeroFree (Oct 2026); Tau Ceti, strongpnt and others | No zeros with real part above 31/32; the others the same up to the constant | stronger (was exists) |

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
- Reservoir was not searched. For the other proof systems see section 3a.
- `erdosproblems.com` answers but refuses automated reading. We used its public database (`teorth/erdosproblems`) instead.
- `palomar-registry.org`, `projecteuclid.org`, `eudml.org`, `dlmf.nist.gov`, `encyclopediaofmath.org`, `mathworld.wolfram.com`, `terrytao.wordpress.com` and
  `aeb.win.tue.nl` could not be opened. That is why several references are to Wikipedia. A person should replace them with the papers.
  (On 26 December 2026 `aeb.win.tue.nl` opened, and we read its page on Johnson graphs.)

## 3a. Other proof systems

Since 27 December 2026 the search covers Isabelle, Rocq, HOL Light, Metamath and Mizar for all 34 theorems. Antigravity made it:
`research/lean/prior-art-other-provers.md`. We read each find that is on a page in its source again: the statement, the commit, no gap in that file, and not
inside a comment. Nothing was run. The label `formal` is about Lean only, so these finds do not change it.

**What we changed in that report's reading:**

| Entry | Find | Why it is less, or not on the page |
|---|---|---|
| mathlib-sperner | Mizar SIMPLEX1:46 and 47 | Any corners, but only repeated barycentric subdivision, so not every triangulation. "Part", not "yes" |
| smooth-extension | HOL Light `SMOOTH_EXTENSION_PAST_HYPERPLANE` | The function must be 0 outside a bounded part of space. Values in ℝᴺ only. "Part", not "yes" |
| ns-periodic-uniqueness | HOL Light `NS_PERIODIC_UNIQUENESS` | Three dimensions and ν > 0 only, up to a fixed time |
| mertens-third | HOL Light `MERTENS_PRODUCT_LOG` | Our limit follows from it in a short step, done on paper only |
| ns-energy-cancellation | HOL Light `NSE_FLUX_INTEGRAL_ZERO`, `NSPU_FLUX_INTEGRAL_ZERO` | Left out. They say that the integral of one derivative of the whole energy flux is 0. The term (u·∇)v is not isolated |
| schur-fermat-mod-p | Isabelle `schur_number_4` | Left out. Four colours only, so neither the colouring theorem nor the statement modulo a prime |

**Gaps:** the copy of the Mizar library that was read ends in 2012, so later articles can be missing. For Rocq, only four projects were read. For Isabelle, the
Archive of Formal Proofs was read, and the main library mostly through its index. HOL4, ACL2, PVS, Agda and Idris were not searched.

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
