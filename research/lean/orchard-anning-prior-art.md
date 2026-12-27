# Hidden squares, whole-number distances and NP under union: who had it before us

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. No hidden square there, and no bound like ours on whole-number distances.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

- **Date:** 27 December 2026. **By:** a subagent of Claude, before any page was written. No second AI has checked this search yet.
- **Searched for:** rows R, S and T of `research/lean/flow-candidates.md` (branch `work/4166-cand`).
- **Row T, Anning and Erdős, in Lean: found.** `zblore/fc-anning-erdos` proves the same statement, by the same idea as our plan.
- **Row T, an earlier one, found later on the same day.** `facebookresearch/atlas-lean`, `library/MathlibExt/Geometry/Euclidean/ErdosAnning.lean`, `erdos_anning`, dated 5 October 2026. We had not searched that project. On row R it has only the share of the visible points, `6 / π²`.
- **Row R, hidden squares, in Lean: none found.** The mathematics is a textbook theorem.
- **Row S, NP closed under union, in Lean: found. Corrected later on the same day.** The first version of this file said "none found", and that was wrong. See `np-closure-prior-art.md`.
- We read the text of the files. We built none of them.

## Row T in Lean: whole-number distances

**The find.** [`zblore/fc-anning-erdos`](https://github.com/zblore/fc-anning-erdos), commit `5b3e4ae`, 7 November 2026, Apache 2.0.

| | |
|---|---|
| Statement | `ErdosUlamProblem.erdos_ulam_problem.variants.anning_erdos` in `AnningErdos/FormalTarget.lean`. It is the statement of formal-conjectures, and so the statement of row T |
| Proof | `AnningErdos/Basic.lean`, 229 lines; the main steps are `inner_eq_of_dist_sub`, `eq_zero_of_inner_eq_zero` and `finite_of_dist_sub` |
| `sorry` | only in `Challenge.lean`, which holds the statement, and in `audit/Control.lean`, which tests the check |
| Who | the GitHub account `zblore`; the commits carry the name Zayn. The README says that Claude Code drafted the Lean, and that the author checked every line |
| Lean | v4.35.0-rc3 |

**It is the proof behind `PALOMAR-2026-11-09-000002`.** Its author opened [pull request 7861](https://github.com/google-deepmind/formal-conjectures/pull/7861) in formal-conjectures on 9 November 2026. It was merged on 23 November.
The text says that the link points at "the Palomar entry for zblore/fc-anning-erdos", and the change adds that number. There is also a public copy, `PalomarArchive/zblore--fc-anning-erdos--c5a5e76ece97`, with the same commit.
We did not read the entry itself: the page loads, but its data host broke off every connection.

**The idea is also ours.** Take `r = |PA|`. Two fixed differences of distances make `P − A = x₀ + r·v`. Then `r² = ‖x₀ + r·v‖²` is a quadratic equation in `r`. Our proof (`lean/LeanBoard/Anning/Bound.lean`, branch `work/4169-anni`) uses this idea too. Our files say that their author could not read the earlier one.
So a page must name this proof near its top, and must not call the quadratic step new.

**Other finds near it.**

| Where | What it is | Why it is not row T |
|---|---|---|
| `rjwalters/lean-genius` (`cdf4f0f6`), `Erdos100OQ01WIP01.lean`, `int_dist_card_le` and `anning_erdos_finiteness`, since 4 May 2026 | points not on one line, with all distances whole and at most `d`, are at most `2d² + 2` | the distances have a bound before we start. An infinite set of this kind has no such bound, so the theorem does not follow |
| `CreizyLabs/bounty_solves`, `BountySolves/ErdosAnning.lean` (read at `515012cd`, 29 September 2026; deleted on 3 October) | claims the theorem in its comments | **the last theorem, `erdos_anning_collinearity_criterion`, concludes `True`**. The others are small facts about differences |
| `jrobert1430-cyber/erdos-ulam-non-split-rigidity` (`07ad62b`) | claims a wider theorem on paper | no Lean file |
| `markprizmic1-source/erdos212-ulam-lean` (`e511490`) | a conditional answer to the Erdős–Ulam problem | rational distances and dense sets, under a hypothesis |
| `OurGoldbachProofs/erdos-p953`, `Javilop/erdos-130-integer-distance-graphs` | other problems on whole-number distances | other statements; we read only the READMEs |
| open-math-agents, `arxiv-2606.26311` (statement and proof) | **for every `n`, a set of at least `n` points with whole-number distances, not on one line** | the other direction. But our test `as_many_as_you_like` says no more than this, so it is not new in Lean |

None of the theorem itself found in Mathlib, Tau Ceti, formal-conjectures-proofs or open-math-agents. Mathlib lists the theorem in `docs/1000.yaml` by its title only.
None found in the Isabelle Archive of Formal Proofs.

## Row T in mathematics

| Who | What | Did we open it? |
|---|---|---|
| Anning and Erdős, "Integral distances", Bull. Amer. Math. Soc. 51 (1945), 598–600 | the theorem | **no**; cited from later papers |
| Erdős, "Integral distances", the same volume, 996 | the short proof with hyperbolas | **no**; the next row reproduces it "in its entirety" |
| Greenfeld, Iliopoulou and Peluse, "On integer distance sets", [arXiv 2401.10821](https://arxiv.org/abs/2401.10821) | the short proof; and the results below | yes, version 3 |
| Solymosi, "Note on integral distances", Discrete Comput. Geom. 30 (2003), 337–342 | `n` points not on one line have a diameter of at least the order of `n` | **no**; as cited by the row above |
| Eppstein, "Non-Euclidean Erdős–Anning Theorems", [arXiv 2401.06328](https://arxiv.org/abs/2401.06328) | the theorem for other distances | yes |

**The short proof.** Take three points of the set that are not on one line. For any other point `x`, the difference of its distances to two of them is a whole number.
That number is at most the distance between the two. So `x` lies on one of finitely many hyperbolas, and again for the second pair. Two such hyperbolas meet in at most four points.

**What came later**, all from Greenfeld, Iliopoulou and Peluse:

- Take such a set in the square `[−N, N]²`. Either it has at most `(log N)^O(1)` points, or one line or circle holds all but `O((log log N)²)` of them.
- `n` points that are not on one line have a diameter of at least `n^Ω(log log n)`. Sets with a diameter of at most `n^O(log log n)` were known.

**A trap for the page.** Page numbers differ between sources. One web search showed 548–560 and 966 in Solymosi's own list of references. The papers we opened and Wikipedia have 598–600 and 996.

## Row R in mathematics: hidden squares

| Who | What | Did we open it? |
|---|---|---|
| Herzog and Stewart, "Patterns of visible and nonvisible lattice points", Amer. Math. Monthly 78 (1971), 487–496 | which patterns occur; hidden 2×2 and 3×3 squares from a table of primes and the Chinese remainder theorem | **no**; the record at Crossref, and the two papers below |
| Apostol, *Introduction to Analytic Number Theory*, Springer 1976, Theorem 5.29, page 119 | **row R itself:** hidden squares of every size | **no**; as cited by the next row |
| Goins, Harris, Kubik and Mbirika, "Lattice point visibility on generalized lines of sight", [arXiv 1710.04554](https://arxiv.org/abs/1710.04554) | cites both for this; proves hidden rectangles of every size, also for curved lines of sight | yes |
| Schumer, College Math. Journal 21 (1990), 37–40 | a hidden 3×3 square, very far away | **no**; as cited by the next row |
| Goodrich, Mbirika and Nielsen, "New methods to find patches of invisible integer lattice points", [arXiv 1805.03186](https://arxiv.org/abs/1805.03186) | the known method in detail, and closer hidden squares | yes |

**Who was first is not settled by this search.** Later papers count the subject from Herzog and Stewart in 1971. We have not seen that their paper states the theorem for every `k`.
A page can say: "in Apostol's textbook of 1976; Herzog and Stewart studied such patterns in 1971".

**Numbers for the page.** We computed two of them with a short program, by distance of the nearest corner: the closest 2×2 square starts at `(14, 20)`, the closest 3×3 at `(1274, 1308)`. The paper of 2018 gives the same 3×3.
Its closest known 4×4 starts at `(134043, 184785885)`. OEIS A325607 has a closer one, `(7247643, 10199370)`.
MathWorld states more than row R: every finite pattern of points can be moved so that all its points are hidden.

## Row R in Lean and elsewhere

**None found on 27 December 2026.** We searched by name: orchard, visible, invisible, hidden. We also searched by shape: `gcd (a + i) (b + j) > 1` for all `i` and `j`.

| Near it | What it is | Why it is not row R |
|---|---|---|
| `dwrensha/compfiles` (`4c1009c`), `Usa2014P6.lean`, `usa2014_p6` | **if** a square of side `n + 1` is hidden, then it is far away: `(c·n)^n < min(a, b)` | the other direction; it does not show that such a square exists |
| formal-conjectures, `ErdosProblems/1212.lean`, and `crabsatellite/erdos-1212-visible-lattice-path` (`58ccc0e`) | a path to infinity through visible points | about visible points |
| `ephraimduncan/erdos-1212` (`25af2c5`) | walks near the diagonal are trapped | a wall across a walk, not a hidden square |
| open-math-agents, `arxiv-1909.01306` | counts the visible points in some parallelograms | a count, no square |
| `abelobsenz/polynomial-visibility-lean` (`6f83b9e`) | almost all points are visible along multiples of a polynomial | a density |
| open-math-agents, `arxiv-1805.03186` | **if** a square is hidden, the Chinese remainder theorem on its table of common divisors finds it again | it starts from a hidden square and does not show that one exists. This is the closest find |
| Mathlib, `Analysis/Convex/Visible.lean` | seeing a point past a convex set | no whole numbers |
| open-math-agents, `wp-orchard-planting-problem` and Pólya's orchard | lines through three points; trees with thick trunks | other orchards |

`usa2014_p6` would make a good second sentence on the page: hidden squares exist at every size, and a large one must be far away. Its author line reads "Kimi K3".

## Row S in Lean: NP closed under union

**Correction, 27 December 2026.** `union_mem_NP` is in `cslib-community/cslib-frontier`, since 9 November 2026 at the latest. The project `complexitylib` below has moved there, and we had searched only the old place.
`PierreSenellart/descriptive-complexity` has it too, in logic. The new search is in `np-closure-prior-art.md`. The table below is the old one: what it says of each project still holds.

| Project | What we read | Union? |
|---|---|---|
| open-math-agents (`c0dcfb3`) | all 462 files on complexity classes, with their bodies; and the whole project by text | **no** |
| `ogiekako/conn-lean` (`a13ca98`) | all 82 files; NP-hardness of a problem on polygons | no |
| pnp-lean: `FibonacciAi` (`b75efe5`), `NotBrianZach` (`30a5f9e`), `Larim133612` (`c58b054`), `raoain` (`8b9ea22`), `eaden0438-coder/pnp_lean` (`c19e8dd`), `348612007/pnp-lean-ci` (`cdc8682`) | six projects have this name, so we searched them all | no |
| `SamuelSchlesinger/complexitylib` (`1d31cd7`) | its files on P and NP | **`P_union` and `P_inter` for P**; for NP only closure under reductions, `mem_NP_preimage` |
| `solresol/lean-np-hardness` (`8c84bfb`), `khanukov/p-np2` (`88f8c84`), `Liyang1145/complexity-lean` (`e2030b2`), cslib (`2fd7d77`), LeanMillenniumPrizeProblems (`603053d`), lean-genius, Tau Ceti | text search | no |
| Isabelle, `Cook_Levin` in the Archive of Formal Proofs; Rocq, `uds-psl/coq-library-complexity` (`14b5f41`) and `cook-levin` (`e24a92a`) | the files on NP | no |

"Searched" means: we looked for the names, for `∪`, `⊔`, `∨` and `||` near NP, and for theorems with two hypotheses "is in NP". We did not read every proof line by line.

**What open-math-agents does have** (Apache 2.0):

- `isPolyTime_or`, `isPolyTime_ite` and `isPolyTime_pair`, for example in `proofs/ComplexityTheory.NP_ne_coNP.R13.H3.lean`. With them the union is a short step.
- `isRawPolyLang_or` in `P_ne_NP.R6.H2.R1.H2.R1.H1`: P is closed under union, for plain strings of bits as input. This is close to our P.
- `np_of_reduces` in `NP_ne_coNP.R4.H3`: NP is closed under reductions.
- `exists_mem_NP` in the reduction `NP_ne_coNP.R13`: NP is closed under one more short hint, if a hypothesis `H2` holds.

**A trap.** `proofs/mo-133832.lean` uses the name `NP_disjoint_union`. It is not a proof: it is a field of a structure `ComplexityModel`, so it is assumed there.

In the files with `isPolyTime_or`, the machines read pairs as one string of bits. Ours, in `lean/LeanBoard/Defs/PNP.lean`, marks the two parts of the input. So their lemmas do not fit without a translation.

**An idea for our proof.** The tag on the hint is not needed. Take `p = pA + pB`, and accept `(x, w)` in either of two cases:

- `w` is at most `pA |x|` long and `R_A` accepts, or
- `w` is at most `pB |x|` long and `R_B` accepts.

The price is that the machine runs both checkers, so it must keep a copy of its input. The prover can choose which is shorter.

## Advice

1. **Row R first.** None found in Lean, and the picture is strong. The page says that the theorem is in Apostol's textbook.
2. **Row T as a second proof of a known statement.** The page credits `zblore/fc-anning-erdos` near its top. We add a bound that can be counted: `card_le`, at most `2(2a + 1)(2b + 1)` points. We found no such bound with these numbers in Lean.
3. ~~Row S is free as far as we saw.~~ **Row S has earlier Lean proofs.** The page names them near its top, and says that this is an exercise for students of the subject.

## Where we searched

- **Cloned and searched, 27 December 2026:** Mathlib v4.37.1 with its Archive and Counterexamples, and the projects named above.
- **Also:** Tau Ceti (`0866f4ca4`), formal-conjectures (`43e3765`) and `ChironTheCentaur/formal-conjectures-proofs` (`3ebbe22`).
- **open-math-agents (`c0dcfb3`):** all 233,434 text files, 9.5 billion characters. We looked for the words of rows R, S and T. We looked for the shape of row R only in files that use the Chinese remainder theorem.
- **Isabelle:** the whole Archive of Formal Proofs of 26 December 2026, 1084 entries, by text.
- **Metamath:** `set.mm`, by text. **Mizar:** only the list of article names.
- **GitHub:** projects, issues and pull requests by name; the names of the 1828 copies in `PalomarArchive`.
- **Not searched:** the code of all GitHub, which needs an account; the Palomar entries themselves; HOL Light; the texts of Mizar.
- **Little searched:** Rocq, only the two projects above and one search on the web.

## What we could not open

- `data.palomar-registry.org`.
- The two papers of 1945: ams.org, renyi.hu, Project Euclid.
- Solymosi 2003: Springer, and the author's own page.
- Herzog and Stewart 1971 (JSTOR); Schumer 1990; Apostol's book.
- Laishram and Luca, "Rectangles of nonvisible lattice points", J. Integer Seq. 18 (2015).
