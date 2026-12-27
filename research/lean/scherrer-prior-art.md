# Only squares fit on the integer grid: who had it before us

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. No theorem on polygons with corners on a grid there.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

- **Date:** 27 December 2026. **By:** a subagent of Claude, before any page was written. No second AI has checked this search yet.
- **Searched for:** row U of `research/lean/flow-candidates.md` (branch `work/4180-idea`). A regular polygon with all corners on the integer grid of the plane is a square.
- **In Lean: none found.** Also none found in Isabelle, HOL Light or Metamath, and in what we could reach of Mizar and Rocq. The section "Where we searched" names the limits.
- **The hard part is in Mathlib.** `niven` and `niven_sin` give the theorem in a few lines. See "A shorter proof".
- **The theorem has two sources.** Lucas ruled out the triangle and the hexagon in 1878. Scherrer ruled out the pentagon and all polygons with seven or more sides in 1946, on every plane lattice.
- We read the text of the files. We built none of the projects.

## The mathematics

| Who | What | Did we open it? |
|---|---|---|
| Édouard Lucas, "Théorème sur la géométrie des quinconces", Bull. Soc. Math. France 6 (1878), 9–10, [Numdam](https://www.numdam.org/article/BSMF_1878__6__9_1.pdf) | the centres of squares of a chessboard are never the corners of an equilateral triangle or a regular hexagon | **yes**, both pages |
| W. Scherrer, "Die Einlagerung eines regulären Vielecks in ein Gitter", Elemente der Mathematik 1 (1946), 97–98, [EuDML record](https://eudml.org/doc/140442) | on any plane lattice, only 3, 4 or 6 sides can occur | **no**: the host of the scan broke off the connection. Known from the next row |
| Dvornicich, Veneziano and Zannier, "Classification of rational angles in plane lattices", [arXiv 2005.13598](https://arxiv.org/abs/2005.13598) | retells Scherrer's proof in an appendix, and cites Lucas for the triangle | **yes**, the TeX source |
| I. J. Schoenberg, "Regular simplices and quadratic forms", J. London Math. Soc. 12 (1937), 48–55 | in which dimensions a regular simplex can have rational corners | **no**: the host broke off. Known from the next rows |
| Swanepoel, [arXiv 2611.14845](https://arxiv.org/abs/2611.14845) | states Schoenberg's theorem; Hadwiger had the even case independently, also in 1937 | **yes**, the TeX source |
| [arXiv 2304.02299](https://arxiv.org/abs/2304.02299) (file `Yamamoto.tex`) | "only the square exists for n=2", with Scherrer and O'Loughlin as its sources; triangle, square and hexagon for n ≥ 3, with Schoenberg | **yes**, the TeX source |
| Klamkin and Chrestenson, problem 5014, Amer. Math. Monthly 70 (1963), 447 | regular polygons in lattices, as [MathWorld](https://mathworld.wolfram.com/LatticePolygon.html) cites it | **no**; Crossref confirms the record |
| O'Loughlin, "The scarcity of regular polygons on the integer lattice", Math. Magazine 75 (2002), 47–51 | the theorem on the integer grid, by its title | **no**; Crossref confirms the record |
| J. D. Hamkins, [a blog post](https://jdh.hamkins.org/no-regular-polygons-in-the-integer-lattice/) | turning each side by 90 degrees gives a smaller polygon | **no**: the host broke off; known from a search result |

**What Lucas does.** Reflect the corner `A` of the triangle in the middle of the side `BC`. The new point `D` is again a centre of a square, and `AD² = 3·AB²`. Both are sums of two squares, and that is impossible.
Lucas read this on 7 November 1877. The last remark says that in space triangles, hexagons and regular tetrahedra are easy to find. So the test in `ℤ³` of our proposal has a source too.

**What Scherrer does** (as retold in arXiv 2005.13598). Take the sides of the polygon as arrows. Their differences are the corners of a new regular polygon on the same lattice.
With more than six sides the new polygon is smaller. Repeat this, and the lengths fall below every bound. A lattice does not allow that. Five sides need a small change.

**Who should be named.** For the grid `ℤ²` name both: Lucas for 3 and 6, Scherrer for the rest. "Scherrer's theorem" alone would say too little and too much. Scherrer's lattices include those with triangles and hexagons.

**Do not name Schoenberg for the plane.** MathWorld and arXiv 2304.02299 cite the 1937 paper for polygons. Swanepoel describes it as a theorem on simplices. We could not open the paper, so we cannot say whether it also treats polygons.

**The crystallographic restriction** is the neighbour. A turn that maps a plane lattice to itself has order 1, 2, 3, 4 or 6. Together with the step from corners to sides it gives Scherrer's result. It does not rule out 3 and 6 on the square grid.

**Niven's theorem is the other way.** Take an angle that is a rational part of `π`. If its cosine is rational, then the cosine is 0, ±1/2 or ±1. It is Corollary 3.12 in Niven's book of 1956. Wikipedia says that Lehmer (Amer. Math. Monthly 40, 1933, 165) and Olmsted (the same journal 52, 1945, 507–508) had it before. We opened none of the three.

## Lean and elsewhere

| Where | What it is | Why it is not row U |
|---|---|---|
| Mathlib v4.37.1, `Mathlib/NumberTheory/Niven.lean` | `niven`, `niven_sin`, `niven_angle_eq`, `irrational_cos_rat_mul_pi` | the tool, not the theorem. No regular polygon on a grid |
| Mathlib `docs/1000.yaml` (`4d61596`) | Niven's theorem has a declaration. "Crystallographic restriction theorem" (Q3527223) has only a title. No entry for Scherrer | a list of titles |
| `JD-Jones-ASES/crystallographic-restriction-lean` (`fc03fa9`) | `GL(N, ℤ)` has an element of order `m` exactly when `ψ(m) ≤ N`; `finiteOrders_two` gives 1, 2, 3, 4, 6 | whole-number matrices. No polygon; 3 and 6 remain |
| `acprk/symmetry-graded-lean`, `Crystallographic.lean`, `orderOf_mem` | the same for 2 × 2 matrices | the same |
| open-math-agents (`8e24f7a`), `mo-254252`, statement and proof | the same for 2 × 2 matrices of determinant 1 | the same |
| open-math-agents, `mo-81495` | orders 2, 3, 4, 6 for products of two reflections with whole-number entries | the same |
| `rjwalters/lean-genius` (`cdf4f0f6`), `NthRootIrrationalOQ01OQ01Cos.lean` and `…CosRational.lean` | `cos(2π/n)` is rational exactly for `n` = 1, 2, 3, 4, 6 | no grid. But it is one half of our short proof |
| `rjwalters/lean-genius`, `NivenTheoremOQ01OQ03.lean`, `sin_two_pi_div_rational_iff` | `sin(2π/n)` is rational exactly for `n` = 1, 2, 4, 12 | no grid. **It is the other half:** the two lists share only 1, 2 and 4 |
| `khaledm115/oeis-A401850` (`f5fb1e5`) | counts equilateral triangles in `ℤ³` with their centre at 0 | in space they exist |
| `KokunoYumeto/lean-theorems-1`, `metavert-io/lean-lattice-sightlines`, `dtq1997/regular-polygons-in-four`, `yxchen-leo/record-lattice-triangles` | names with "lattice" or "regular polygon" | other statements |
| Mizar, article `NIVEN` (Korniłowicz and Naumowicz, received 15 December 2016), [text](https://mizar.uwb.edu.pl/version/current/html/niven.html) | Niven's theorem for cosine and sine | the tool |
| Isabelle AFP, `Morley_Theorem`, `Napoleon`; HOL Light `100/morley.ml`; Metamath, Morley's theorem | equilateral triangles in the plane | no grid |
| HOL Light, `100/pick.ml` | Pick's theorem on polygons with whole-number corners | areas |

None of the theorem itself found in Tau Ceti, formal-conjectures, formal-conjectures-proofs, Compfiles, lean-genius or open-math-agents.

## A shorter proof

The proposal has three cases, two of them by descent. Mathlib allows one case only. Let `e` and `f` be two neighbouring sides, as arrows with whole-number entries, and let `t` be the turn between them.

1. `e·f = |e|² cos t` and `e×f = |e|² sin t`. The three numbers `|e|²`, `e·f` and `e×f` are whole. So `cos t` and `sin t` are both rational.
2. `t = ±2π/n`. By `niven` and `niven_sin`, both numbers are among 0, ±1/2 and ±1.
3. Their squares add up to 1. So one of them is 0. With `n ≥ 3` this leaves `n = 4`.

We checked steps 2 and 3 in Lean with our Mathlib: `3 ≤ n`, `cos(2π/n)` rational and `sin(2π/n)` rational give `n = 4`. It takes about 20 lines and only the three standard axioms. Step 1 is not checked.

The descent is still the better picture for a page. A page may show it, but then it must say which proof the Lean file contains.

## Advice for the page

- Name Lucas (1878) and Scherrer (1946) near the top. Say that we could not open Scherrer's two pages.
- Say "none found in Lean on 27 December 2026", with a link to this file. Do not say more.
- Say that Mathlib has Niven's theorem, if the proof uses it.
- The triangle and the hexagon in `ℤ³` are a good test, and Lucas noted them.
- The statement in the proposal runs once around a circle, so it leaves out star polygons. The short proof covers them with little change, because their turn is also a rational part of `π`. If we do not prove it, the page should not hint at it.

## Where we searched

- **Text of whole projects:** Mathlib v4.37.1 with its Archive and Counterexamples; Tau Ceti `0866f4c`; formal-conjectures `43e3765`; formal-conjectures-proofs `3ebbe22`; Compfiles `4c1009c`; lean-genius `cdf4f0f6`; the Isabelle AFP of 26 December 2026; Metamath `set.mm`; HOL Light `c5a0d88`.
- **open-math-agents, commit `8e24f7a`:** all 236,713 files. We looked for words (Scherrer, Niven, equilateral, regular polygon, lattice polygon, crystallographic restriction) and for the shape "`2π/n` next to whole-number points". We then searched the bodies of the hits for a line that joins a regular polygon with a grid. The lines found concern other statements.
- **GitHub, repository names and descriptions only:** regular polygon, lattice polygon, integer lattice, equilateral, Scherrer, crystallographic, Niven; also the public copies of Palomar (`PalomarArchive`).
- **The web:** arXiv by title and abstract, Crossref, and four general searches.

**Limits.**

- GitHub code search needs an account, so a file with an unhelpful repository name can escape us.
- For Mizar we saw the list of articles and `NIVEN`, not the text of the library. For Rocq we searched names on GitHub only.
- These hosts broke off the connection: the Göttingen archive (Scherrer), Wiley (Schoenberg), the Hamkins blog and the Oberlin notes on Gaussian integers. We did not try to go around that.
- We could not read the Palomar registry itself.
