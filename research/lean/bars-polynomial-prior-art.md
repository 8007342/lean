# Bars on a board, polynomials and primes, Bonse and 30: who had them before us

- **Date:** 27 December 2026. **By:** a subagent of Claude. No second AI has checked this search yet.
- **Corrected later on the same day.** Rows 2 and 3 were wrong or not complete. `facebookresearch/atlas-lean` has all of them in Lean: Bonse's inequality (`BonseInequality.lean`, 5 October 2026), the numbers like 30 (`Schatunowsky.lean`, 22 November), Bonse with the cube (`BonseCube.lean`, 10 December) and the prime polynomials (`PolynomialPrimeDivisors.lean`, 10 December). We had not searched that project. For bars we found nothing there.
- **Corrected again on the same day: row 1 was wrong.** `google-deepmind/formal-papers` has the hard half of the theorem on bars, for all boards: `PaperLib/Combinatorics/BoardTiling/RectTiling.lean`, line 786, public since 4 December 2026. We had not searched that project. See `research/lean/atlas-paperlib-check.md`. The rows below are as they were written first.
- **Searched for:** three known theorems, before their pages are finished.
  1. **Bars** (row X of `research/lean/flow-candidates.md`, branch `work/4188-idea`). An `a × b` board can be tiled by `1 × k` bars exactly if `k` divides `a` or `b`.
  2. **Prime polynomials** (`prime-polynomial`, branch `work/4192-poly`). No polynomial with whole coefficients that is not constant gives only primes.
  3. **Bonse and 30** (`bonse`, branch `work/4197-bons`). The inequality of Bonse, and 30 as the last number of its kind.
- We read the text of the files. We built none of the other projects.

| Theorem | In Lean before us? | Elsewhere |
|---|---|---|
| Bars | **the hard half, for every board:** formal-papers (December 2026). The easy half follows on paper. ~~None found of the full theorem~~ | none found |
| Prime polynomials | **a part:** SPCL (August 2026) has it for a class of functions with positive terms only. ~~None found for all polynomials~~ The whole theorem: atlas-lean (December 2026) | none found |
| Bonse's inequality | **a stronger inequality is there:** `thatnealpatel/proofs` (public since 21 October 2026 at the latest) | none found |
| 30 is the last | **a stronger statement for `n > 60` is there**, in the same file. The numbers 31 to 60 are a finite check | none found |

So a page on Bonse must not say "none found in Lean". It should name that file.

## 1. Bars

| Who | What | Did we open it? |
|---|---|---|
| N. G. de Bruijn, "Filling boxes with bricks", Amer. Math. Monthly 76 (1969), 37–40, [DOI](https://doi.org/10.2307/2316785) | bricks in boxes of any dimension. A "harmonic" brick fills a box only if the box is a multiple of the brick. The bar `1 × k` is harmonic | **no**: the hosts broke off. The DOI confirms the record. Content known from the next rows |
| D. A. Klarner, "Packing a rectangle with congruent N-ominoes", J. Combin. Theory 7 (1969), 107–115, [DOI](https://doi.org/10.1016/S0021-9800(69)80044-X) | which rectangles can be tiled by `a × b` rectangles | **no**; Crossref confirms the record |
| F. Ardila and R. Stanley, "Tilings", [arXiv math/0501170](https://arxiv.org/abs/math/0501170) | states the theorem of de Bruijn and Klarner for `a × b` tiles, and says that both used roots of unity | **yes**, the TeX source |
| [Wikipedia, "De Bruijn's theorem"](https://en.wikipedia.org/wiki/De_Bruijn%27s_theorem) | the three results of the 1969 paper | **yes** |
| S. Wagon, "Fourteen proofs of a result about tiling a rectangle", Amer. Math. Monthly 94 (1987), 601–617 | a variant: each tile has at least one whole side | **no**; Crossref confirms the record |
| [arXiv 2608.24260](https://arxiv.org/abs/2608.24260) (August 2026) | uses roots of unity for sets of rectangles, after Wagon | **yes**, the TeX source. A paper proof |

**Who should be named.** De Bruijn and Klarner, both 1969. The bar is the simplest case of both. Ardila and Stanley give the general rule for an `m × n` board and `a × b` tiles:

1. `ab` divides `mn`;
2. `m` and `n` are both sums of `a`s and `b`s;
3. `a` divides `m` or `n`, and `b` divides `m` or `n`.

For `a = 1` the third point is the whole theorem. Our proof weights the cells by powers of a root of unity, so it is the known proof and not a new one.

### Lean and elsewhere

| Where | What it is | Why it is not the theorem |
|---|---|---|
| open-math-agents, `arxiv-2206.04437`, statement and proof | counts the tilings of an `m × n` board by `1 × k` bars. Only for `m = k` and `k < m < 2k`. The paper is by Aggarwal and Ram | **the nearest one.** For `k < m < 2k` the formula is a series in `X^k`. So there is no tiling unless `k` divides `n`. Other heights are not covered, and the divisibility is not stated |
| Mathlib v4.37.1, `Mathlib/Combinatorics/Tiling/Tile.lean` | the language of tiles | no theorem on rectangles |
| Mathlib `docs/1000.yaml` | "de Bruijn's theorem" (Q5244285) has only a title | a list of titles |
| `rjwalters/lean-genius` (`cdf4f0f6`), `DissectionOfCubesOQ03.lean` | `aligned_divisibility_implies_tiling` for boxes in space | `CanTileWithBrick` is *defined* as "each side is a multiple". So it says nothing about tilings |
| `RayjunWang/Tiling` (`346c8c6`) | tilings of the whole grid `ℤ^d` by boxes, which depend continuously on a symmetry breaking | the infinite grid, not a board |
| open-math-agents, `mo-350931` | three-cell pieces on a rectangle: whether the number of L-pieces is even | another invariant |
| open-math-agents, `oeis-a363381` (a step) | a tile that spans an odd square is a straight bar | another question |
| Compfiles, `Imo2004P3.lean` | rectangles tiled by hooks | another tile |
| Isabelle AFP, `FunWithTilings` | dominoes, the board without two corners, L-pieces | `k = 2` only, and no rule for all boards |
| Tau Ceti (`0866f4c`), `Combinatorics/Tiling/Lozenge` | lozenges | another tile |
| `mathdiscoveries/polyomino-odd-order` (`4fc01b8`), `mathdiscoveries/free-2-3-6-machines` (`fb6d344`), `Lshiqi67/domino-tilings-a232622` (`011aa32`) | names with "tiling" or "polyomino" | other statements |

## 2. No polynomial gives only primes

| Who | What | Did we open it? |
|---|---|---|
| Christian Goldbach, 1752 | the theorem, as the next rows say | **no**: we found no copy of the letter that we could open |
| T. M. Apostol, *Introduction to Analytic Number Theory* | "in 1752 Goldbach proved" it, for all `x` and for all large `x` | **no**, only an extract in a search result |
| Borovik and Gardiner, *The Essence of Mathematics*, [section 4.3](https://math.libretexts.org/Bookshelves/Applied_Mathematics/The_Essence_of_Mathematics_Through_Elementary_Problems_(Borovik_and_Gardiner)/04%3A_Algebra/4.03%3A_Factors_roots_polynomials_and_surds) | "Goldbach showed in 1752" | **no**, only an extract in a search result |
| [MathWorld, "Prime-Generating Polynomial"](https://mathworld.wolfram.com/Prime-GeneratingPolynomial.html) | "Goldbach showed" it, without a year; it cites Nagell and Hardy–Wright | **yes** |
| Hardy and Wright, Theorem 21 | the theorem, for all `n` and for all large `n` | **no**, only copies of the wording |
| [Wikipedia, "Formula for primes"](https://en.wikipedia.org/wiki/Formula_for_primes) | the short proof, without a name | **yes** |
| J. P. Jones, D. Sato, H. Wada, D. Wiens, "Diophantine representation of the set of prime numbers", Amer. Math. Monthly 83 (1976), 449–464, [DOI](https://doi.org/10.2307/2318339) | a polynomial in 26 variables whose positive values are exactly the primes | **no**. The DOI confirms names, title, year and pages. Wikipedia confirms the 26 variables |
| K. Pąk and C. Kaliszyk, [arXiv 2204.12311](https://arxiv.org/abs/2204.12311) (2022) | a polynomial of this kind in 10 variables, proved in Mizar | **yes**, the TeX source |

**The two names in our statement.**

- **Jones, Sato, Wada and Wiens, 1976: correct**, with 26 variables.
- **Goldbach, 1752: supported by later books only.** Write "Goldbach, 1752, as later books report", and say that we did not open the letter.
- Do not link the letter of 18 November 1752 as the source. The pages that we saw quote it for another guess: every odd number is `2a² + p`. We could not check whether it also has our theorem.

### Lean and elsewhere

| Where | What it is | Why it is not our statement |
|---|---|---|
| `rndmx/SPCL` (`491f08d`, 9 August 2026), `SPCL.lean`, `prop_2_2_i` | **the nearest one.** A function is built from `n` and positive constants by `+`, `·` and powers. If it agrees with a whole-coefficient polynomial and is not constant, then **some** value is not a prime | its class has no minus sign, so `n² - n + 41` is not directly covered. It gives one bad value. Ours gives one beyond every `N`, for all polynomials |
| the paper to it, [arXiv 2608.08643](https://arxiv.org/abs/2608.08643) | whether functions such as `2^(2^n) + 1` can give only primes | it treats the polynomials as an easy case |
| Mathlib v4.37.1 | `Polynomial.sub_dvd_eval_sub` | the tool |
| open-math-agents, `OeisA117531` | rows of `k² - k + p` with a composite entry | one family |
| lean-genius, `Erdos455OQ04.lean` | Euler's polynomial and its 40 primes | one polynomial |
| formal-conjectures; open-math-agents, `Bunyakovsky`, `Schinzel`, `Dickson` | when a polynomial gives infinitely many primes | the opposite question |
| `wgabrielong/NT_lean` (`c4fd8c1`, 2021) | Hardy and Wright in Lean | it stops in chapter 1, before Theorem 21 |
| Mizar, the work above | several variables; the 26-variable polynomial is only defined there | several variables |

## 3. Bonse's inequality and the number 30

| Who | What | Did we open it? |
|---|---|---|
| S. Schatunowsky, 1893 | 30 is the largest number of this kind | **no**: we found no copy. Known from the next rows |
| P. Wolfskehl, "Ueber eine Aufgabe der elementaren Arithmetik", Math. Annalen 54 (1901), 503–504, [DOI](https://doi.org/10.1007/BF01454264) | the full list 1, 2, 3, 4, 6, 8, 12, 18, 24, 30, by Chebyshev's theorem | **no**; Crossref confirms the record |
| H. Bonse, "Über eine bekannte Eigenschaft der Zahl 30 und ihre Verallgemeinerung", Archiv der Math. und Physik (3) 12 (1907), 292–295 | the title says: "on a *known* property of the number 30" | **no**. Record from Wikipedia and OEIS |
| L. E. Dickson, *History of the Theory of Numbers*, vol. I, p. 132 | names Schatunowsky, Wolfskehl and Bonse | **no**: the host broke off. We saw extracts in a search result |
| H. King and V. Pambuccian, [arXiv 2506.08256](https://arxiv.org/abs/2506.08256) (2025) | "Schatunowsky's 1893 theorem, that 30 is the largest number all of whose totatives are primes"; it cites Dickson, p. 132 | **yes**, the whole paper |
| [OEIS A048597](https://oeis.org/A048597) | the ten numbers. After Ribenboim: Schatunowsky and Wolfskehl "independently" | **yes** |
| [Wikipedia, "Bonse's inequality"](https://en.wikipedia.org/wiki/Bonse%27s_inequality) | the inequality for `n ≥ 4`; it cites Bonse 1907 and Uspensky–Heaslet 1939, p. 87 | **yes** |
| Y. Kaneko and H. Nakai, "A generalization of Schatunowsky's theorem", Amer. Math. Monthly 132 (2025), 443–447 | a wider form | **no**; Crossref confirms the record |
| V. Pambuccian, "Schatunowsky's theorem, Bonse's inequality, and Chebyshev's theorem in weak fragments of Peano arithmetic", Math. Logic Quarterly 61 (2015), 230–235 | how the three are connected | **no**; Crossref confirms the record |

**Who should be named.** For the fact about 30: **Schatunowsky, 1893**, and Wolfskehl, 1901, independently. For the inequality: Bonse, 1907. Bonse's own title calls the fact about 30 "known". So the page must not give 30 to Bonse.

The statement file says "30 is the last number of its kind" without a name. We advise one line there: "S. Schatunowsky, 1893, as King and Pambuccian report".

### Lean and elsewhere

| Where | What it is | How it compares with ours |
|---|---|---|
| `thatnealpatel/proofs`, `Proofs/NumberComplexity/A139555GcdPrimePower.lean`, `cube_le_primorial` | `(m + 1)³ ≤ primorial m` for `m ≥ 12` | **stronger than Bonse from 13 on.** Take `m + 1` as the next prime `p`. Then `p³` is at most the product of all smaller primes. Only `n = 4` (210 and 121) is left |
| the same file, `conjecture` | for `n > 60`, some number up to `n` with no common factor with `n` is neither 1 nor a prime power | **stronger than ours for `n > 60`.** The numbers 31 to 60 are a finite check |
| open-math-agents, `Erdos455.erdos_455.variants.liminf`, `pSq` | `3m² ≤ primorial m` for `m ≥ 20` | a step in another proof. It is of Bonse's kind, and also stronger for large `m` |
| lean-genius, `infinitude-primes-oq-06/meta.json` | asks "can the Bonse route be formalized?" | a question, no proof |
| HOL Light `Sieve/bernoulli_primorial.ml`, Metamath `set.mm`, Isabelle AFP | products of primes, and numbers with no common factor | no inequality of Bonse and no 30 found |

`thatnealpatel/proofs` is under the MIT licence. We read commit `523bc69` of 1 December 2026. The file has no `sorry`. It entered the main part of the project on 21 October 2026, says the commit message. The aim is a guess by Zumkeller at OEIS A139555. The file names neither Schatunowsky nor the number 30, and calls its inequality "Bonse-type". The two consequences in the table are ours, on paper. We did not check them in Lean.

What our file has and that one has not: the inequality as Bonse wrote it, the number 30, and the pigeonhole proof without Bertrand's postulate.

## Advice for the pages

- **Bars:** "N. G. de Bruijn and D. A. Klarner, 1969". Name formal-papers as the earlier Lean proof of the hard half. ~~Say "none found in Lean"~~
- **Prime polynomials:** name SPCL as an earlier Lean proof of a part. Keep Goldbach with "as later books report".
- **Bonse:** name Schatunowsky and Wolfskehl for 30. Name `thatnealpatel/proofs` for the stronger inequality in Lean.
- Say on each page which of the old papers we did not open.

## Where we searched

- **Text of whole projects:** Mathlib v4.37.1 with its Archive and `docs/100.yaml` and `docs/1000.yaml`; Tau Ceti `0866f4c`; formal-conjectures `43e3765`; formal-conjectures-proofs `3ebbe22`; Compfiles `4c1009c`; lean-genius `cdf4f0f6`; cslib `2fd7d77`; cslib-frontier `24e9daa7`; the Isabelle AFP of 26 December 2026; Metamath `set.mm`; HOL Light `c5a0d88`; `the-omega-institute/trureturing` `5e2d061`; `thatnealpatel/proofs` `523bc69`.
- **open-math-agents:** a word search over the text of the files. The run for Bonse and 30 read all 237,447 files. The run for bars and polynomials broke off near the end, inside the folder `statements`. All proofs came before that point.
- **Freek Wiedijk's list of 100 theorems** has none of the three. The longer list has de Bruijn's theorem, without a Lean entry.
- **GitHub:** names and descriptions of repositories only.
- **The web:** arXiv, Crossref, OEIS, Wikipedia, MathWorld, and general searches for each theorem.

**Limits.**

- GitHub code search needs an account, so a file in a repository with an unhelpful name can escape us.
- For Rocq and Mizar we searched the web and GitHub names, not the text of the libraries. We could not read the Palomar registry itself.
- We searched by words. In open-math-agents we opened the likely hits, not all of them. A few files did not load.
- These hosts broke off the connection: archive.org for downloads, the Euler Archive, ProofWiki, the publisher of the Monthly, ScienceDirect and TU Eindhoven. We did not try to go around that.
